/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Net
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Part
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Merge
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Lomuto

/-!
# ProofLib V5 Verification of `core::slice::sort::unstable::quicksort::quicksort<(u32, u32)>`

Top-level Tier-0 `MidProg` self-recursive verification of Rust 1.98.1's `quicksort<(u32, u32)>`
(`quicksortU32U32CanonAtom`, 1,706 instructions, `frameSize = 592`), assembling:
- `QuicksortU32U32Part.smallSortHalves_ok` (blocks 1..68),
- `QuicksortU32U32Merge.bidirectionalMergeLoop_ok` (blocks 113..122 → 123),
- `QuicksortU32U32Merge.choosePivotBuf_ok` (blocks 72..80 → 81/82),
- `QuicksortU32U32Merge.ancCheckBuf_ok` (blocks 82..84, 92 → 85/93),
- `QuicksortU32U32Lomuto.partitionEqBuf_ok` (blocks 85..91, 106..111 → 70),
- `QuicksortU32U32Lomuto.partitionNormalPreCallBuf_ok` (blocks 93..104 → 105),
- the `heapsort` tail-call (block 112), recursive left call (block 105 → 127 → 70),
  and outer entry/tail-loop dispatch (blocks 0, 69..71, 123, 124),
- the sharded L1/L2 atom-bridge lowering cert (`quicksortU32U32_lowerSoundWith`), and
- placement-generic retagging (`ruststd_quicksort_u32_u32_fnSpecAt`,
  `ruststd_quicksort_u32_u32_abi_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Sort.QuicksortU32U32
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp

/-! ## 1. Pure List, BitVec, & Separation-Logic Helpers -/

private theorem pairwise_append_of_le {xs ys : List U32Pair}
    (hx : List.Pairwise u32PairLe xs) (hy : List.Pairwise u32PairLe ys)
    (hxy : ∀ a ∈ xs, ∀ b ∈ ys, u32PairLe a b) :
    List.Pairwise u32PairLe (xs ++ ys) :=
  List.pairwise_append.mpr ⟨hx, hy, hxy⟩

private theorem decodeU32PairSlice_take_drop_eq {bs : List (BitVec 8)} {len k : Nat}
    (hbs : bs.length = 8 * len) (hk : k ≤ len) :
    decodeU32PairSlice bs =
      decodeU32PairSlice (bs.take (8 * k)) ++ decodeU32PairSlice (bs.drop (8 * k)) := by
  have h1 : (bs.take (8 * k)).length = 8 * k := by simp [hbs]; omega
  conv => lhs; rw [← List.take_append_drop (8 * k) bs]
  exact decodeU32PairSlice_append _ _ (by omega)

private theorem decodeU32PairSlice_singleton {bs : List (BitVec 8)} (hbs : bs.length = 8) :
    decodeU32PairSlice bs = [decodeU32PairAt bs 0] := by
  apply List.ext_getElem
  · simp [decodeU32PairSlice_length_div, hbs]
  · intro i hi1 _
    have hi0 : i = 0 := by simp [decodeU32PairSlice_length_div, hbs] at hi1; omega
    subst hi0
    exact decodeU32PairSlice_getElem_at bs 0 (by omega)

private theorem bv32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem bv_not_add_sub1 {len numLt : Nat} (hlen : len < 2 ^ 64) (hlt : numLt < len) :
    BitVec.ofNat 64 len + ~~~BitVec.ofNat 64 numLt = BitVec.ofNat 64 (len - (numLt + 1)) := by
  have h1 : ∀ a b : BitVec 64, a + ~~~b = a - b - 1#64 := fun a b => by bv_solve
  rw [h1, bv_sub_ofNat_eq (by omega) hlen,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    bv_sub_ofNat_eq (by omega) (by omega),
    show len - numLt - 1 = len - (numLt + 1) by omega]

private theorem word64OfBytesLE_drop_take8 (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word64OfBytesLE ((bs.drop off).take 8) 0 = Arm64.word64OfBytesLE bs off := by
  dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  simp [List.getD_eq_getElem?_getD, Nat.add_assoc]

private theorem sepExists_elim_l {α : Sort _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem va_bound_lt_pow64 {addr : BitVec 64} {n : Nat}
    (hva : addr.toNat + n ≤ USER_VA_LIMIT) : addr.toNat + n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hva (by decide)

private theorem regLoc_gprs_1 :
    RegLoc.gprs 1 = [.x ⟨0, by decide⟩] := rfl
private theorem regLoc_gprs_2 :
    RegLoc.gprs 2 = [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩] := rfl
private theorem regLoc_gprs_3 :
    RegLoc.gprs 3 = [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .x ⟨2, by decide⟩] := rfl
private theorem regLoc_gprs_4 :
    RegLoc.gprs 4 = [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .x ⟨2, by decide⟩, .x ⟨3, by decide⟩] := rfl
private theorem regLoc_gprs_5 :
    RegLoc.gprs 5 = [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .x ⟨2, by decide⟩, .x ⟨3, by decide⟩, .x ⟨4, by decide⟩] := rfl

private theorem entails_ptsTo_va_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {F Q : SepProp} (hne : bs ≠ [])
    (h : addr.toNat + bs.length ≤ USER_VA_LIMIT → (ptsTo addr dq bs ∗ F) ⊢ Q) :
    (ptsTo addr dq bs ∗ F) ⊢ Q := by
  have h1 : ptsTo addr dq bs ⊢ (⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo addr dq bs) := by
    rw [← pers_and_eq_sepConj]; exact sepAnd_intro (ptsTo_va_bound hne) (.refl _)
  exact Entails.trans (sepConj_mono h1 (.refl _))
    (Entails.trans (by sep_perm) (entails_pure_left h))

private theorem interpBufMem_two (a0 a1 : BitVec 64) (b0 b1 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [BufCell.init a0 .full b0, BufCell.init a1 .full b1] =
      ptsTo a0 .full b0 ∗ ptsTo a1 .full b1 ∗ emp := rfl

private theorem reclaim_ab0 {ab : AllocaId → BitVec 64} {scr : List (BitVec 8)} {R : SepProp}
    (hab0 : (ab 0).toNat + 496 ≤ 2 ^ 64) (hscr : scr.length = 496) :
    (ptsTo (ab 0) .full scr ∗ R) ⊢
      |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ R) := by
  have h1 : ptsTo (ab 0) .full scr ⊢ |==> ptsToUninit (ab 0) 496 := by
    rw [← hscr]; exact ptsTo_uninit_of_full (ab 0) scr
  refine Entails.trans (sepConj_mono h1 (.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  change (ptsToUninit (ab 0) 496 ∗ R) ⊢
    ((⌜(ab 0).toNat + 496 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 496 ∗ emp) ∗ R)
  refine sepConj_mono ?_ (.refl _)
  rw [sepConj_emp]
  exact pure_sepConj_intro_left hab0 (.refl _)

private theorem ptsTo_split_three {vBase : BitVec 64} {bs : List (BitVec 8)} {len numLt : Nat}
    (hbs : bs.length = 8 * len) (h8len : 8 * len < 2 ^ 64) (hlt : numLt < len) :
    ptsTo vBase .full bs =
      ptsTo vBase .full (bs.take (8 * numLt)) ∗
      ptsTo (vBase + BitVec.ofNat 64 (8 * numLt)) .full ((bs.drop (8 * numLt)).take 8) ∗
      ptsTo (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) .full (bs.drop (8 * (numLt + 1))) := by
  have h1 : bs = bs.take (8 * numLt) ++ ((bs.drop (8 * numLt)).take 8 ++ bs.drop (8 * (numLt + 1))) := by
    rw [show 8 * (numLt + 1) = 8 * numLt + 8 by omega, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  have hL : (bs.take (8 * numLt)).length = 8 * numLt := by simp [hbs]; omega
  have hM : ((bs.drop (8 * numLt)).take 8).length = 8 := by simp [hbs]; omega
  have hR : (bs.drop (8 * (numLt + 1))).length = 8 * (len - (numLt + 1)) := by simp [hbs]; omega
  conv => lhs; rw [h1]
  rw [ptsTo_append (by rw [hL, List.length_append, hM, hR]; omega), hL,
    ptsTo_append (by rw [hM, hR]; omega), hM, bv_add_ofNat,
    show 8 * numLt + 8 = 8 * (numLt + 1) by omega]

private theorem ptsTo_merge_three {vBase : BitVec 64} {bsL bsPiv bsR : List (BitVec 8)}
    {len numLt : Nat}
    (hL : bsL.length = 8 * numLt) (hM : bsPiv.length = 8) (hR : bsR.length = 8 * (len - (numLt + 1)))
    (h8len : 8 * len < 2 ^ 64) (hlt : numLt < len) :
    ptsTo vBase .full bsL ∗
      ptsTo (vBase + BitVec.ofNat 64 (8 * numLt)) .full bsPiv ∗
      ptsTo (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) .full bsR =
    ptsTo vBase .full (bsL ++ bsPiv ++ bsR) := by
  rw [← show vBase + BitVec.ofNat 64 (8 * numLt) + BitVec.ofNat 64 bsPiv.length =
      vBase + BitVec.ofNat 64 (8 * (numLt + 1)) by
        rw [hM, bv_add_ofNat, show 8 * numLt + 8 = 8 * (numLt + 1) by omega],
    ← ptsTo_append (by rw [hM, hR]; omega),
    ← show vBase + BitVec.ofNat 64 bsL.length = vBase + BitVec.ofNat 64 (8 * numLt) by rw [hL],
    ← ptsTo_append (by rw [hL, List.length_append, hM, hR]; omega), List.append_assoc]

private theorem ptsTo_split_two {vBase : BitVec 64} {bs : List (BitVec 8)} {len k : Nat}
    (hbs : bs.length = 8 * len) (h8len : 8 * len < 2 ^ 64) (hk : k ≤ len) :
    ptsTo vBase .full bs =
      ptsTo vBase .full (bs.take (8 * k)) ∗
      ptsTo (vBase + BitVec.ofNat 64 (8 * k)) .full (bs.drop (8 * k)) := by
  have hL : (bs.take (8 * k)).length = 8 * k := by simp [hbs]; omega
  have hR : (bs.drop (8 * k)).length = 8 * (len - k) := by simp [hbs]; omega
  conv => lhs; rw [← List.take_append_drop (8 * k) bs]
  rw [ptsTo_append (by rw [hL, hR]; omega), hL]

private theorem ptsTo_merge_two {vBase : BitVec 64} {bsL bsR : List (BitVec 8)} {len k : Nat}
    (hL : bsL.length = 8 * k) (hR : bsR.length = 8 * (len - k))
    (h8len : 8 * len < 2 ^ 64) (hk : k ≤ len) :
    ptsTo vBase .full bsL ∗ ptsTo (vBase + BitVec.ofNat 64 (8 * k)) .full bsR =
    ptsTo vBase .full (bsL ++ bsR) := by
  rw [← show vBase + BitVec.ofNat 64 bsL.length = vBase + BitVec.ofNat 64 (8 * k) by rw [hL],
    ← ptsTo_append (by rw [hL, hR]; omega)]

private theorem ancPivotU32U32Res_to_split (anc : PairAncPivot) (bs : List (BitVec 8))
    (x2 : BitVec 64) :
    ancPivotU32U32Res anc bs x2 ⊢ ⌜x2 = ancPtrU32 anc ∧ ancValidU32 anc bs⌝ ∗ ancOwnU32 anc := by
  cases anc with
  | none =>
    simp only [ancPivotU32U32Res, ancPtrU32, ancValidU32, ancOwnU32, sepConj_emp]
    exact pure_elim fun h => pure_intro ⟨h, trivial⟩
  | some p =>
    rcases p with ⟨ap, dq, abs⟩
    simp only [ancPivotU32U32Res, ancPtrU32, ancValidU32, ancOwnU32]
    refine entails_pure_left fun ⟨hx2, hne, hlen, hle⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx2, hne, hlen, hle⟩ (.refl _)

private theorem ancPivotU32U32Res_of_split (anc : PairAncPivot) (bs : List (BitVec 8))
    (x2 : BitVec 64) (hx2 : x2 = ancPtrU32 anc) (hvalid : ancValidU32 anc bs) :
    ancOwnU32 anc ⊢ ancPivotU32U32Res anc bs x2 := by
  cases anc with
  | none =>
    simp only [ancPivotU32U32Res, ancPtrU32, ancOwnU32] at hx2 ⊢
    exact pure_intro hx2
  | some p =>
    rcases p with ⟨ap, dq, abs⟩
    simp only [ancPivotU32U32Res, ancPtrU32, ancValidU32, ancOwnU32] at hx2 hvalid ⊢
    exact pure_sepConj_intro_left ⟨hx2, hvalid.1, hvalid.2.1, hvalid.2.2⟩ (.refl _)

/-! ## 2. Callee V4 Specifications -/

private structure MedArg (maxLen : Nat) where
  base : BitVec 64
  bs : List (BitVec 8)
  sliceLen : Nat
  lo : Nat
  hi : Nat
  ia : Nat
  ib : Nat
  ic : Nat
  n : Nat
  hn : n ≤ maxLen / 8

private structure QsRecArg (maxLen limit : Nat) where
  ptr : BitVec 64
  len : Nat
  anc : PairAncPivot
  lim' : Nat
  isLess : BitVec 64
  bs : List (BitVec 8)
  hlenLe : len ≤ maxLen
  hlt : lim' < limit

private structure HeapArg where
  ptr : BitVec 64
  len : Nat
  bs : List (BitVec 8)

private def medV4Spec (maxLen : Nat) (a : MedArg maxLen) : V4CallSpec SepProp :=
  mkV4GprSpec 1 4 1
    (fun xs =>
      ⌜xs = [a.base + BitVec.ofNat 64 (8 * a.ia), a.base + BitVec.ofNat 64 (8 * a.ib),
             a.base + BitVec.ofNat 64 (8 * a.ic), BitVec.ofNat 64 a.n] ∧
        a.bs.length = 8 * a.sliceLen ∧ 8 * a.sliceLen < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧
        a.lo ≤ a.ia ∧ a.ia < a.hi ∧ a.ia + a.n ≤ a.hi ∧
        a.lo ≤ a.ib ∧ a.ib < a.hi ∧ a.ib + a.n ≤ a.hi ∧
        a.lo ≤ a.ic ∧ a.ic < a.hi ∧ a.ic + a.n ≤ a.hi ∧
        a.hi ≤ a.sliceLen⌝ ∗
      ptsTo a.base .full a.bs)
    (fun _ rs =>
      ∃ₛ idx : Nat,
        ⌜a.lo ≤ idx ∧ idx < a.hi ∧ rs = [a.base + BitVec.ofNat 64 (8 * idx)]⌝ ∗
        ptsTo a.base .full a.bs)

private def qsV4Spec (maxLen limit : Nat) (a : QsRecArg maxLen limit) : V4CallSpec SepProp :=
  mkV4GprSpec 0 5 1
    (fun xs =>
      ⌜xs = [a.ptr, BitVec.ofNat 64 a.len, ancPtrU32 a.anc, BitVec.ofNat 64 a.lim', a.isLess] ∧
        a.bs.length = 8 * a.len ∧ 8 * a.len < 2 ^ 64 ∧ a.lim' < 2 ^ 32 ∧
        ancValidU32 a.anc a.bs⌝ ∗
      ptsTo a.ptr .full a.bs ∗ ancOwnU32 a.anc)
    (fun xs _ =>
      match xs with
      | [ptr, _, _, _, _] =>
        (∃ₛ bs', ⌜bs'.length = 8 * a.len ∧
            List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice a.bs) ∧
            List.Pairwise u32PairLe (decodeU32PairSlice bs')⌝ ∗
          ptsTo ptr .full bs') ∗ ancOwnU32 a.anc
      | _ => ⌜False⌝)

private def heapV4Spec (a : HeapArg) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs =>
      ⌜xs = [a.ptr, BitVec.ofNat 64 a.len] ∧ a.bs.length = 8 * a.len ∧ 8 * a.len < 2 ^ 64⌝ ∗
      ptsTo a.ptr .full a.bs)
    (fun xs _ =>
      match xs with
      | [ptr, _] =>
        ∃ₛ bs', ⌜bs'.length = 8 * a.len ∧
          List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice a.bs) ∧
          List.Pairwise u32PairLe (decodeU32PairSlice bs')⌝ ∗
        ptsTo ptr .full bs'
      | _ => ⌜False⌝)

private def memcpyV4Spec (p : List (BitVec 8) × List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs =>
      match xs with
      | [dst, src, n] =>
        ⌜p.1.length = n.toNat ∧ p.2.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo dst .full p.1 ∗ ptsTo src .full p.2
      | _ => ⌜False⌝)
    (fun xs _ =>
      match xs with
      | [dst, src, _] =>
        ptsTo dst .full p.2 ∗ ptsTo src .full p.2
      | _ => ⌜False⌝)

/-! ## 3. Small-Sort & Main Quicksort Loop WP Proofs -/

private theorem b124_wp_ok
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    {onExit : ProcessOutcome → Prop}
    {rv : BitVec 64} {scr : List (BitVec 8)} {R : SepProp}
    (hab0 : (ab 0).toNat + 496 ≤ 2 ^ 64) (hscr : scr.length = 496)
    (hR : R ⊢ k [.int .w64 rv]) :
    (ptsTo (ab 0) .full scr ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
        quicksortU32U32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
        (fun o _ => onExit o) 124 [.int .w64 rv] := by
  prog_enter
  prog_steps_block
  exact Entails.trans (sepConj_mono (.refl _) hR) (reclaim_ab0 hab0 hscr)

private theorem b123_wp_ok
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    {onExit : ProcessOutcome → Prop}
    {vBase : BitVec 64} {len : Nat} {scr' bs0 outBs : List (BitVec 8)} {R : SepProp}
    (hP3 : P.fns 3 = none)
    (hExtMemcpy : ∀ p : List (BitVec 8) × List (BitVec 8), ext.calls 3 3 (memcpyV4Spec p))
    (hab0 : (ab 0).toNat + 496 ≤ 2 ^ 64)
    (hlen32 : len ≤ 32) (hscr' : scr'.length = 496) (hbs0 : bs0.length = 8 * len)
    (hout : outBs.length = 8 * len) (hbytes : (scr'.drop 232).take (8 * len) = outBs)
    (hvb : vBase.toNat + 8 * len ≤ 2 ^ 64)
    (hPost : ∀ rv, (ptsTo vBase .full outBs ∗ R) ⊢ k [.int .w64 rv]) :
    (ptsTo (ab 0) .full scr' ∗ ptsTo vBase .full bs0 ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
        quicksortU32U32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
        (fun o _ => onExit o) 123 [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 vBase] := by
  prog_enter
  prog_steps_block
  have h8lenNat : (BitVec.ofNat 64 (8 * len)).toNat = 8 * len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hab232 : (ab 0 + 232#64).toNat + (BitVec.ofNat 64 (8 * len)).toNat ≤ 2 ^ 64 := by
    rw [h8lenNat, BitVec.toNat_add, show (232#64 : BitVec 64).toNat = 232 from rfl,
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 232 < 2 ^ 64)]
    omega
  have hScrSplit : ptsTo (ab 0) .full scr' ⊢
      ptsTo (ab 0 + 232#64) .full outBs ∗
      (ptsTo (ab 0 + 232#64) .full outBs -∗ ptsTo (ab 0) .full scr') := by
    have hf := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_wand (base := ab 0) (dq := .full) (bs := scr')
      (off := 232) (len := 8 * len) (by rw [hscr']; omega)
    simpa [hbytes] using hf
  refine wpProgOps_call_ext_gpr1 (sym := 3) (cc := 3) (nArgs := 3)
    (xs := [vBase, ab 0 + 232#64, BitVec.ofNat 64 (8 * len)])
    hP3 (hExtMemcpy (bs0, outBs)) (by simp [envGetList, envGet]) rfl
    (F := (ptsTo (ab 0 + 232#64) .full outBs -∗ ptsTo (ab 0) .full scr') ∗ R) ?_ ?_
  · refine Entails.trans (sepConj_mono hScrSplit (.refl _)) ?_
    refine Entails.trans
      (Q := (ptsTo vBase .full bs0 ∗ ptsTo (ab 0 + 232#64) .full outBs) ∗
        (ptsTo (ab 0 + 232#64) .full outBs -∗ ptsTo (ab 0) .full scr') ∗ R)
      (by sep_perm) ?_
    refine sepConj_mono ?_ (.refl _)
    exact pure_sepConj_intro_left
      ⟨by dsimp only; omega, by dsimp only; omega, by omega, hab232⟩ (.refl _)
  · intro rv
    prog_steps_block
    have hRejoin :
        ((ptsTo vBase .full outBs ∗ ptsTo (ab 0 + 232#64) .full outBs) ∗
          (ptsTo (ab 0 + 232#64) .full outBs -∗ ptsTo (ab 0) .full scr') ∗ R) ⊢
        (ptsTo (ab 0) .full scr' ∗ ptsTo vBase .full outBs ∗ R) := by
      refine Entails.trans (by sep_perm)
        (sepConj_mono
          (sepImp_elim (.refl (ptsTo (ab 0 + 232#64) .full outBs -∗ ptsTo (ab 0) .full scr')))
          (.refl _))
    exact Entails.trans hRejoin
      (Entails.trans (sepConj_mono (.refl _) (hPost rv)) (reclaim_ab0 hab0 hscr'))

private theorem smallSortU32_wp_ok
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    {onExit : ProcessOutcome → Prop}
    {vBase p0 p1 : BitVec 64} {len : Nat} {scr0 bs0 : List (BitVec 8)} {R : SepProp}
    (hP3 : P.fns 3 = none)
    (hExtMemcpy : ∀ p : List (BitVec 8) × List (BitVec 8), ext.calls 3 3 (memcpyV4Spec p))
    (hab0 : (ab 0).toNat + 496 ≤ 2 ^ 64)
    (hlen32 : len ≤ 32) (hscr0 : scr0.length = 496) (hbs0 : bs0.length = 8 * len)
    (hvb : vBase.toNat + 8 * len ≤ 2 ^ 64)
    (hPost : ∀ rv bs', bs'.length = 8 * len →
      List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) →
      List.Pairwise u32PairLe (decodeU32PairSlice bs') →
      (ptsTo vBase .full bs' ∗ R) ⊢ k [.int .w64 rv]) :
    (ptsTo (ab 0) .full scr0 ∗ ptsTo vBase .full bs0 ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
        quicksortU32U32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
        (fun o _ => onExit o) 1
        [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase] := by
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ rv scr' bs', out = .jump 124 [.int .w64 rv] [] ∧
      m' = [BufCell.init (ab 0) .full scr', BufCell.init vBase .full bs'] ∧
      scr'.length = 496 ∧ bs'.length = 8 * len ∧
      List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) ∧
      List.Pairwise u32PairLe (decodeU32PairSlice bs')) ∨
    (∃ scr' bs' outBs, out = .jump 123 [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 vBase] [] ∧
      m' = [BufCell.init (ab 0) .full scr', BufCell.init vBase .full bs'] ∧
      scr'.length = 496 ∧ bs'.length = 8 * len ∧ outBs.length = 8 * len ∧
      (scr'.drop 232).take (8 * len) = outBs ∧
      List.Perm (decodeU32PairSlice outBs) (decodeU32PairSlice bs0) ∧
      List.Pairwise u32PairLe (decodeU32PairSlice outBs))
  have hReach : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
      Stop 1 [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase] []
      [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
    refine smallSortHalves_ok hlen32 hscr0 hbs0 ?_ ?_
    · intro rv scr' bs' hscr' hbs' hperm hsort
      exact BufReaches.done _ _ _ _ (Or.inl ⟨rv, scr', bs', rfl, rfl, hscr', hbs', hperm, hsort⟩)
    · intro v0 v1 scr' bs' h18 hscr' hbs' hperm hsortA hsortB
      refine bidirectionalMergeLoop_ok h18 hlen32 hscr' hbs' hvb hsortA hsortB ?_
      intro scr'' outBs hscr'' hout hbytes hperm2 hsort2
      exact BufReaches.done _ _ _ _
        (Or.inr ⟨scr'', bs', outBs, rfl, rfl, hscr'', hbs', hout, hbytes, hperm2.trans hperm, hsort2⟩)
  refine Entails.trans (by rw [interpBufMem_two]; sep_perm)
    (wpBlockTerm_of_bufReaches_empty (F := R) hReach ?_ ?_)
  · intro nb nvs nrs m' hStop
    rcases hStop with ⟨rv, scr', bs', hJ, rfl, hscr', hbs', hperm, hsort⟩ |
      ⟨scr', bs', outBs, hJ, rfl, hscr', hbs', hout, hbytes, hperm, hsort⟩
    · injection hJ with hnb hnvs _
      subst hnb; subst hnvs
      exact Entails.trans (by rw [interpBufMem_two]; sep_perm)
        (b124_wp_ok hab0 hscr' (hPost rv bs' hbs' hperm hsort))
    · injection hJ with hnb hnvs _
      subst hnb; subst hnvs
      exact Entails.trans (by rw [interpBufMem_two]; sep_perm)
        (b123_wp_ok hP3 hExtMemcpy hab0 hlen32 hscr' hbs' hout hbytes hvb
          fun rv => hPost rv outBs hout hperm hsort)
  · intro _ _ _ hStop
    rcases hStop with ⟨_, _, _, hJ, _⟩ | ⟨_, _, _, hJ, _⟩ <;> exact nomatch hJ

private theorem quicksortLoop_wp_ok
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop}
    {maxLen limit0 : Nat}
    (hP0 : P.fns 0 = none) (hP1 : P.fns 1 = none) (hP2 : P.fns 2 = none) (hP3 : P.fns 3 = none)
    (hExtMed : ∀ a : MedArg maxLen, ext.calls 0 1 (medV4Spec maxLen a))
    (hExtQs : ∀ a : QsRecArg maxLen limit0, ext.calls 1 0 (qsV4Spec maxLen limit0 a))
    (hExtHeap : ∀ a : HeapArg, ext.calls 2 2 (heapV4Spec a))
    (hExtMemcpy : ∀ p : List (BitVec 8) × List (BitVec 8), ext.calls 3 3 (memcpyV4Spec p))
    (hab0 : (ab 0).toNat + 496 ≤ 2 ^ 64) :
    ∀ (len : Nat) (vBase isLess : BitVec 64) (lim : Nat)
      (anc : PairAncPivot) (scr0 bs0 : List (BitVec 8))
      (k : List Val → SepProp) (F : SepProp),
      len ≤ maxLen → lim ≤ limit0 → lim < 2 ^ 32 →
      scr0.length = 496 → bs0.length = 8 * len → 8 * len < 2 ^ 64 →
      ancValidU32 anc bs0 →
      (∀ rv bs', bs'.length = 8 * len →
        List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) →
        List.Pairwise u32PairLe (decodeU32PairSlice bs') →
        (ptsTo vBase .full bs' ∗ ancOwnU32 anc ∗ F) ⊢ k [.int .w64 rv]) →
      (∀ p0 p1,
        (ptsTo (ab 0) .full scr0 ∗ ptsTo vBase .full bs0 ∗ ancOwnU32 anc ∗ F) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
            quicksortU32U32_l2 ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
            (fun o _ => onExit o) 70
            [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase,
             .int .w64 isLess, .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
             .int .w64 56#64, .int .w64 (ab 0 + 232#64)]) ∧
      (33 ≤ len →
        (ptsTo (ab 0) .full scr0 ∗ ptsTo vBase .full bs0 ∗ ancOwnU32 anc ∗ F) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
            quicksortU32U32_l2 ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
            (fun o _ => onExit o) 71
            [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
             .int .w64 56#64, .int .w64 (ab 0 + 232#64)]) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro vBase isLess lim anc scr0 bs0 k F hlenMax hlimLe hlim32 hscr0 hbs0 h8len hanc hPost
    have h71 : 33 ≤ len →
        (ptsTo (ab 0) .full scr0 ∗ ptsTo vBase .full bs0 ∗ ancOwnU32 anc ∗ F) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
            quicksortU32U32_l2 ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
            (fun o _ => onExit o) 71
            [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
             .int .w64 56#64, .int .w64 (ab 0 + 232#64)] := by
      intro hlen33
      have hbsNe : bs0 ≠ [] := by intro h; simp [h] at hbs0; omega
      refine Entails.trans (by sep_perm)
        (entails_ptsTo_va_bound (addr := vBase) (dq := .full)
          (F := ptsTo (ab 0) .full scr0 ∗ ancOwnU32 anc ∗ F) hbsNe fun hva => ?_)
      have hvb : vBase.toNat + 8 * len < 2 ^ 64 := by
        have := va_bound_lt_pow64 hva; omega
      refine Entails.trans (by sep_perm) ?_
      prog_enter
      prog_steps_block
      by_cases hlim0 : lim = 0
      · subst hlim0
        simp only [show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl, beq_self_eq_true, ↓reduceIte]
        prog_enter
        prog_steps_block
        let ha : HeapArg := ⟨vBase, len, bs0⟩
        refine wpProgTerm_tailCall_ext_gpr1 (sym := 2) (cc := 2) (nArgs := 2)
          (xs := [vBase, BitVec.ofNat 64 len]) hP2 (hExtHeap ha)
          (by simp [envGetList, envGet]) rfl
          (F := ptsTo (ab 0) .full scr0 ∗ ancOwnU32 anc ∗ F) ?_ ?_
        · exact Entails.trans (by sep_perm)
            (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hbs0, h8len⟩ (.refl _)) (.refl _))
        · intro rv
          refine sepExists_elim_l fun bs' => ?_
          rw [sepConj_assoc]
          refine entails_pure_left fun ⟨hbs'Len, hperm, hsort⟩ => ?_
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono (.refl _) (hPost rv bs' hbs'Len hperm hsort))
              (reclaim_ab0 hab0 hscr0))
      · have hlim1 : 1 ≤ lim := by omega
        have hlimNe0 : ((BitVec.ofNat 64 lim).truncate 32 == 0#32) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have := congrArg BitVec.toNat h
          simp [BitVec.truncate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim32] at this; omega
        simp only [hlimNe0, Bool.false_eq_true, ↓reduceIte]
        have h82_wp : ∀ (pivIdx : Nat) (p1 : BitVec 64), pivIdx < len →
            (ptsTo (ab 0) .full scr0 ∗ ptsTo vBase .full bs0 ∗ ancOwnU32 anc ∗ F) ⊢
              wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
                quicksortU32U32_l2 ab
                (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
                (fun rets => |==> (midAllocaRes arm64V4Arch.logic quicksortU32U32_l2.allocas ab ∗ k rets))
                (fun o _ => onExit o) 82
                [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
                 .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
                 .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
                 .int .w64 56#64, .int .w64 (ab 0 + 232#64)] := by
          intro pivIdx p1 hpiv
          let Stop82_anc : StepOutcome → BufMem → Prop := fun out m' =>
            ((∀ x ∈ decodeU32PairSlice bs0, u32PairLe (decodeU32PairAt bs0 pivIdx) x) ∧
              out = .jump 85
                [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
                 .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
                 .int .w64 (BitVec.ofNat 64 (lim - 1)), .int .w64 56#64,
                 .int .w64 (ab 0 + BitVec.ofNat 64 232), .int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx))] [] ∧
              m' = [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc) ∨
            (out = .jump 93
              [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
               .int .w64 (BitVec.ofNat 64 (lim - 1)), .int .w64 (ancPtrU32 anc), .int .w64 56#64,
               .int .w64 (ab 0 + BitVec.ofNat 64 232), .int .w64 (BitVec.ofNat 64 (8 * pivIdx))] [] ∧
              m' = [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc)
          have hReachAnc : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
              Stop82_anc 82
              [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
               .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
               .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
               .int .w64 56#64, .int .w64 (ab 0 + 232#64)] []
              ([BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc) :=
            ancCheckBuf_ok (Stop := Stop82_anc) hlim1 hlim32 h8len hpiv hscr0 hbs0 hanc
              (fun hminPiv => BufReaches.done _ _ _ _ (Or.inl ⟨hminPiv, rfl, rfl⟩))
              (BufReaches.done _ _ _ _ (Or.inr ⟨rfl, rfl⟩))
          have hMemInit : (ptsTo (ab 0) .full scr0 ∗ ptsTo vBase .full bs0 ∗ ancOwnU32 anc ∗ F) ⊢
              (interpBufMem arm64V4Arch.logic
                ([BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc) ∗ F) := by
            cases anc with
            | none => simp [ancBufCells, ancOwnU32]; sep_perm
            | some p => rcases p with ⟨ap, dq, abs⟩; simp [ancBufCells, ancOwnU32]; sep_perm
          have hMemUnpack : (interpBufMem arm64V4Arch.logic
              ([BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc) ∗ F) ⊢
              (interpBufMem arm64V4Arch.logic [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ∗
                ancOwnU32 anc ∗ F) := by
            cases anc with
            | none => simp [ancBufCells, ancOwnU32]; sep_perm
            | some p => rcases p with ⟨ap, dq, abs⟩; simp [ancBufCells, ancOwnU32]; sep_perm
          refine Entails.trans hMemInit (wpBlockTerm_of_bufReaches_empty (F := F) hReachAnc ?_ ?_)
          · intro nb nvs nrs m' hStopAnc
            rcases hStopAnc with ⟨hminPiv, hJ, rfl⟩ | ⟨hJ, rfl⟩
            · injection hJ with hnb hnvs _
              subst hnb; subst hnvs
              let Stop85 : StepOutcome → BufMem → Prop := fun out m2 =>
                ∃ numLe scr1 bs' p0' p1', out = .jump 70
                  [.int .w64 p0', .int .w64 p1',
                   .int .w64 (BitVec.ofNat 64 (len - (numLe + 1))),
                   .int .w64 (vBase + BitVec.ofNat 64 (8 * (numLe + 1))),
                   .int .w64 isLess, .int .w64 (BitVec.ofNat 64 (lim - 1)), .int .w64 0#64,
                   .int .w64 56#64, .int .w64 (ab 0 + 232#64)] [] ∧
                m2 = [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs'] ∧
                numLe < len ∧ scr1.length = 496 ∧ bs'.length = 8 * len ∧
                List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) ∧
                (∀ i, i ≤ numLe → decodeU32PairAt bs' i = decodeU32PairAt bs0 pivIdx) ∧
                (∀ i, numLe < i → i < len → u32PairLe (decodeU32PairAt bs0 pivIdx) (decodeU32PairAt bs' i))
              have hReach85 : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
                  Stop85 85
                  [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
                   .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
                   .int .w64 (BitVec.ofNat 64 (lim - 1)), .int .w64 56#64,
                   .int .w64 (ab 0 + BitVec.ofNat 64 232), .int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx))] []
                  [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] :=
                partitionEqBuf_ok hlen33 h8len hpiv hscr0 hbs0 hvb hminPiv
                  (fun numLe scr1 bs' p0' p1' h1 h2 h3 h4 h5 h6 =>
                    BufReaches.done _ _ _ _ ⟨numLe, scr1, bs', p0', p1', rfl, rfl, h1, h2, h3, h4, h5, h6⟩)
              refine Entails.trans hMemUnpack
                (wpBlockTerm_of_bufReaches_empty (F := ancOwnU32 anc ∗ F) hReach85 ?_ ?_)
              · intro nb2 nvs2 _ m2 hStop85
                rcases hStop85 with ⟨numLe, scr1, bs', p0', p1', hJ2, rfl, hnumLe, hscr1, hbs', hperm, hEqL, hGeR⟩
                injection hJ2 with hnb2 hnvs2 _
                subst hnb2; subst hnvs2
                let kSplit := numLe + 1
                let bsEq := bs'.take (8 * kSplit)
                let bsR := bs'.drop (8 * kSplit)
                have hbsEqLen : bsEq.length = 8 * kSplit := by simp [bsEq, hbs']; omega
                have hbsRLen : bsR.length = 8 * (len - kSplit) := by simp [bsR, hbs']; omega
                have hEqSort : List.Pairwise u32PairLe (decodeU32PairSlice bsEq) := by
                  rw [List.pairwise_iff_getElem]
                  intro i j hi hj _
                  have hi' : i < kSplit := by rw [decodeU32PairSlice_length_div, hbsEqLen] at hi; omega
                  have hj' : j < kSplit := by rw [decodeU32PairSlice_length_div, hbsEqLen] at hj; omega
                  rw [decodeU32PairSlice_take_getElem hbs' (by omega) hi',
                    decodeU32PairSlice_take_getElem hbs' (by omega) hj',
                    unpack64_word64OfBytesLE, unpack64_word64OfBytesLE,
                    hEqL i (by omega), hEqL j (by omega)]
                  exact u32PairLe_refl _
                refine Entails.trans (by rw [interpBufMem_two]; sep_perm) ?_
                rw [ptsTo_split_two hbs' h8len (by omega : kSplit ≤ len)]
                exact Entails.trans (by simp [ancOwnU32, bsEq, bsR]; sep_perm)
                  ((ih (len - kSplit) (by omega) (vBase + BitVec.ofNat 64 (8 * kSplit)) isLess (lim - 1) none
                    scr1 bsR k (ptsTo vBase .full bsEq ∗ ancOwnU32 anc ∗ F)
                    (by omega) (by omega) (by omega) hscr1 hbsRLen (by omega) trivial
                    (fun rv bsR' hbsR' hpermR hsortR => by
                      refine Entails.trans
                        (Q := (ptsTo vBase .full bsEq ∗ ptsTo (vBase + BitVec.ofNat 64 (8 * kSplit)) .full bsR') ∗
                          ancOwnU32 anc ∗ F)
                        (by simp [ancOwnU32]; sep_perm) ?_
                      rw [ptsTo_merge_two hbsEqLen hbsR' h8len (by omega : kSplit ≤ len)]
                      refine hPost rv (bsEq ++ bsR') (by simp [hbsEqLen, hbsR']; omega) ?_ ?_
                      · rw [decodeU32PairSlice_append bsEq bsR' (by omega)]
                        have hsplit := decodeU32PairSlice_take_drop_eq hbs' (by omega : kSplit ≤ len)
                        exact ((List.Perm.append_left _ hpermR).trans (by rw [← hsplit])).trans hperm
                      · rw [decodeU32PairSlice_append bsEq bsR' (by omega)]
                        refine pairwise_append_of_le hEqSort hsortR fun a ha b hb => ?_
                        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
                        have hi' : i < kSplit := by rw [decodeU32PairSlice_length_div, hbsEqLen] at hi; omega
                        rw [decodeU32PairSlice_take_getElem hbs' (by omega) hi',
                          unpack64_word64OfBytesLE, hEqL i (by omega)]
                        have hb' := hpermR.mem_iff.mp hb
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
                        have hj' : j < len - kSplit := by rw [decodeU32PairSlice_length_div, hbsRLen] at hj; omega
                        rw [decodeU32PairSlice_drop_getElem hbs' (by omega) hj', unpack64_word64OfBytesLE]
                        exact hGeR (kSplit + j) (by omega) (by omega))
                    ).1 p0' p1')
              · intro _ _ _ hStop85
                rcases hStop85 with ⟨_, _, _, _, _, hJ2, _⟩; exact nomatch hJ2
            · injection hJ with hnb hnvs _
              subst hnb; subst hnvs
              let Stop93 : StepOutcome → BufMem → Prop := fun out m2 =>
                ∃ numLt scr1 bsFin, out = .jump 105
                  [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
                   .int .w64 vBase, .int .w64 isLess, .int .w64 (BitVec.ofNat 64 (lim - 1)),
                   .int .w64 (ancPtrU32 anc), .int .w64 56#64, .int .w64 (ab 0 + 232#64)] [] ∧
                m2 = [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bsFin] ∧
                numLt < len ∧ scr1.length = 496 ∧ bsFin.length = 8 * len ∧
                Arm64.word64OfBytesLE bsFin 0 = Arm64.word64OfBytesLE bs0 (8 * pivIdx) ∧
                List.Perm (sliceWords64 len bsFin) (sliceWords64 len bs0) ∧
                (∀ i, 1 ≤ i → i < 1 + numLt →
                  pairLt64 (Arm64.word64OfBytesLE bsFin (8 * i)) (Arm64.word64OfBytesLE bs0 (8 * pivIdx)) = true) ∧
                (∀ i, 1 + numLt ≤ i → i < len →
                  pairLt64 (Arm64.word64OfBytesLE bsFin (8 * i)) (Arm64.word64OfBytesLE bs0 (8 * pivIdx)) = false)
              have hReach93 : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
                  Stop93 93
                  [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
                   .int .w64 (BitVec.ofNat 64 (lim - 1)), .int .w64 (ancPtrU32 anc), .int .w64 56#64,
                   .int .w64 (ab 0 + BitVec.ofNat 64 232), .int .w64 (BitVec.ofNat 64 (8 * pivIdx))] []
                  [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] :=
                partitionNormalPreCallBuf_ok hlen33 h8len hpiv hscr0 hbs0 hvb
                  (fun numLt scr1 bsFin h1 h2 h3 h4 h5 h6 h7 =>
                    BufReaches.done _ _ _ _ ⟨numLt, scr1, bsFin, rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩)
              refine Entails.trans hMemUnpack
                (wpBlockTerm_of_bufReaches_empty (F := ancOwnU32 anc ∗ F) hReach93 ?_ ?_)
              · intro nb2 nvs2 _ m2 hStop93
                rcases hStop93 with ⟨numLt, scr1, bsFin, hJ2, rfl, hnumLt, hscr1, hbsFin, hpiv0, hpermFin, hltFin, hgeFin⟩
                injection hJ2 with hnb2 hnvs2 _
                subst hnb2; subst hnvs2
                refine Entails.trans
                  (Q := ptsTo vBase .full bsFin ∗ ptsTo (ab 0) .full scr1 ∗ ancOwnU32 anc ∗ F)
                  (by rw [interpBufMem_two]; sep_perm) ?_
                prog_enter
                prog_steps_block
                refine ProofLib.Core.V5.wpOps_load_slice_u64_pulled_erased
                  (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) (off := 8 * numLt) rfl ?_ ?_ ?_
                · simp [envGet, bv_ofNat_shl3 (by omega : 8 * numLt < 2 ^ 64)]
                · rw [hbsFin, MemW.bytes]; omega
                prog_steps_block
                let bsMid := bsFin.take 0 ++ Arm64.leBytes64 (Arm64.word64OfBytesLE bsFin (8 * numLt)) ++ bsFin.drop (0 + 8)
                have hbsMidLen : bsMid.length = 8 * len := by
                  dsimp only [bsMid]; simp [hbsFin]; omega
                refine ProofLib.Core.V5.wpOps_store_slice_erased
                  (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
                  (w := .w64) (off := 8 * numLt) (endOff := 8 * numLt + 8)
                  (newBs := Arm64.leBytes64 (Arm64.word64OfBytesLE bsFin 0)) ?_ ?_ ?_ ?_ rfl ?_
                · simp [envGet, bv_ofNat_shl3 (by omega : 8 * numLt < 2 ^ 64)]
                · change Val.encodeLE .w64 (Val.decodeLE .w64 ((bsFin.drop 0).take 8)) = _
                  rw [val_decodeLE_w64_slice]; rfl
                · simp [Arm64.leBytes64, MemW.bytes]
                · rw [hbsMidLen, MemW.bytes]; omega
                let bsOut := swapElems64 bsFin 0 numLt
                have hbsOutEq : bsMid.take (8 * numLt) ++ Arm64.leBytes64 (Arm64.word64OfBytesLE bsFin 0) ++ bsMid.drop (8 * numLt + 8) = bsOut := by
                  dsimp only [bsOut, swapElems64, bsMid, writeBytesAt]
                  simp
                rw [hbsOutEq]
                have hsw := lomuto_swap_pivot (pred := fun w => pairLt64 w (Arm64.word64OfBytesLE bs0 (8 * pivIdx)))
                  hbsFin hnumLt hpiv0 hpermFin hltFin hgeFin
                have hbsOutLen : bsOut.length = 8 * len := hsw.1
                have hpermOut : List.Perm (decodeU32PairSlice bsOut) (decodeU32PairSlice bs0) := by
                  rw [← sliceWords64_map_unpack64 hbsOutLen, ← sliceWords64_map_unpack64 hbs0]
                  exact hsw.2.2.1.map unpack64
                let piv := Arm64.word64OfBytesLE bs0 (8 * pivIdx)
                let bsL := bsOut.take (8 * numLt)
                let bsPiv := (bsOut.drop (8 * numLt)).take 8
                let bsR := bsOut.drop (8 * (numLt + 1))
                have hbsLLen : bsL.length = 8 * numLt := by simp [bsL, hbsOutLen]; omega
                have hbsPivLen : bsPiv.length = 8 := by simp [bsPiv, hbsOutLen]; omega
                have hbsRLen : bsR.length = 8 * (len - (numLt + 1)) := by simp [bsR, hbsOutLen]; omega
                have hancL : ancValidU32 anc bsL := by
                  cases anc with
                  | none => trivial
                  | some p =>
                    rcases p with ⟨ap, dq, abs⟩
                    refine ⟨hanc.1, hanc.2.1, fun x hx => hanc.2.2 x (hpermOut.subset ?_)⟩
                    rw [decodeU32PairSlice_take_drop_eq hbsOutLen (by omega : numLt ≤ len)]
                    exact List.mem_append_left _ hx
                have hPivDec : decodeU32PairAt bsPiv 0 = unpack64 piv := by
                  rw [← unpack64_word64OfBytesLE, Nat.mul_zero]
                  dsimp only [bsPiv, piv]
                  rw [word64OfBytesLE_drop_take8, hsw.2.1]
                have hLltPiv : ∀ x ∈ decodeU32PairSlice bsL, u32PairLe x (unpack64 piv) := by
                  intro x hx
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
                  have hi' : i < numLt := by rw [decodeU32PairSlice_length_div, hbsLLen] at hi; omega
                  rw [decodeU32PairSlice_take_getElem hbsOutLen (by omega) hi']
                  exact u32PairLe_of_lt ((pairLt64_eq_true_iff _ piv).mp (hsw.2.2.2.1 i hi'))
                have hPivLeR : ∀ x ∈ decodeU32PairSlice bsR, u32PairLe (unpack64 piv) x := by
                  intro x hx
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                  have hj' : j < len - (numLt + 1) := by rw [decodeU32PairSlice_length_div, hbsRLen] at hj; omega
                  rw [decodeU32PairSlice_drop_getElem hbsOutLen (by omega) hj']
                  exact (pairLt64_eq_false_iff _ piv).mp (hsw.2.2.2.2 (numLt + 1 + j) (by omega) (by omega))
                refine Entails.trans
                  (Q := (ptsTo vBase .full bsL ∗ ptsTo (vBase + BitVec.ofNat 64 (8 * numLt)) .full bsPiv ∗
                    ptsTo (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) .full bsR) ∗
                    ptsTo (ab 0) .full scr1 ∗ ancOwnU32 anc ∗ F)
                  (by
                    change (ptsTo vBase .full bsOut ∗ ptsTo (ab 0) .full scr1 ∗ ancOwnU32 anc ∗ F) ⊢ _
                    rw [ptsTo_split_three (vBase := vBase) hbsOutLen h8len hnumLt]; exact .refl _) ?_
                let qa : QsRecArg maxLen limit0 := ⟨vBase, numLt, anc, lim - 1, isLess, bsL, by omega, by omega⟩
                refine wpProgOps_call_ext_gpr1 (sym := 1) (cc := 0) (nArgs := 5)
                  (xs := [vBase, BitVec.ofNat 64 numLt, ancPtrU32 anc, BitVec.ofNat 64 (lim - 1), isLess])
                  hP1 (hExtQs qa)
                  (by simp [envGetList, envGet]; apply BitVec.eq_of_toNat_eq; simp; omega) rfl
                  (F := ptsTo (ab 0) .full scr1 ∗
                    ptsTo (vBase + BitVec.ofNat 64 (8 * numLt)) .full bsPiv ∗
                    ptsTo (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) .full bsR ∗ F) ?_ ?_
                · dsimp only [qa]
                  exact Entails.trans (by sep_perm)
                    (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hbsLLen, by omega, by omega, hancL⟩ (.refl _)) (.refl _))
                · intro rvL
                  dsimp only [wpOps]
                  refine ProofLib.V4.Tactics.wpTerm_br_erased
                    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ?_
                  simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]
                  prog_enter
                  refine ProofLib.V4.Tactics.wpOps_undef_erased
                    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) fun v hv => ?_
                  cases v with
                  | v128 _ => simp [Val.ty] at hv
                  | bool _ => simp [Val.ty] at hv
                  | int w bv =>
                  cases w <;> simp [Val.ty] at hv
                  prog_steps 2
                  rw [bv_not_add_sub1 (by omega : len < 2 ^ 64) hnumLt,
                    bv_ofNat_shl3 (by omega : 8 * numLt < 2 ^ 64),
                    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat,
                    show 8 * numLt + 8 = 8 * (numLt + 1) by omega]
                  rw [sepConj_assoc]
                  refine sepExists_elim_l fun bsL' => ?_
                  rw [sepConj_assoc]
                  refine entails_pure_left fun ⟨hbsL'Len, hpermL, hsortL⟩ => ?_
                  dsimp only [qa] at hbsL'Len hpermL hsortL ⊢
                  have hbsL'Len' : bsL'.length = 8 * numLt := by omega
                  have hSplitAll : decodeU32PairSlice bsOut =
                      decodeU32PairSlice bsL ++ [unpack64 piv] ++ decodeU32PairSlice bsR := by
                    rw [decodeU32PairSlice_take_drop_eq hbsOutLen (by omega : numLt ≤ len)]
                    have hDrop : decodeU32PairSlice (bsOut.drop (8 * numLt)) =
                        [unpack64 piv] ++ decodeU32PairSlice bsR := by
                      have hDlen : (bsOut.drop (8 * numLt)).length = 8 * (len - numLt) := by simp [hbsOutLen]; omega
                      rw [decodeU32PairSlice_take_drop_eq hDlen (by omega : 1 ≤ len - numLt)]
                      simp only [Nat.mul_one, List.drop_drop, show 8 * numLt + 8 = 8 * (numLt + 1) by omega]
                      rw [decodeU32PairSlice_singleton hbsPivLen, hPivDec]
                    rw [hDrop, List.append_assoc]
                  by_cases hpivPtr0 : vBase + BitVec.ofNat 64 (8 * numLt) = 0#64
                  · rw [hpivPtr0]
                    exact Entails.trans (by simp [ancOwnU32]; sep_perm)
                      ((ih (len - (numLt + 1)) (by omega) (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) isLess (lim - 1) none
                        scr1 bsR k (ptsTo vBase .full bsL' ∗ ptsTo 0#64 .full bsPiv ∗ ancOwnU32 anc ∗ F)
                        (by omega) (by omega) (by omega) hscr1 hbsRLen (by omega) trivial
                        (fun rv bsR' hbsR' hpermR hsortR => by
                          refine Entails.trans
                            (Q := (ptsTo vBase .full bsL' ∗ ptsTo 0#64 .full bsPiv ∗
                              ptsTo (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) .full bsR') ∗
                              ancOwnU32 anc ∗ F)
                            (by simp [ancOwnU32]; sep_perm) ?_
                          rw [← hpivPtr0, ptsTo_merge_three hbsL'Len' hbsPivLen hbsR' h8len hnumLt]
                          refine hPost rv (bsL' ++ bsPiv ++ bsR') (by simp [hbsL'Len', hbsPivLen, hbsR']; omega) ?_ ?_
                          · rw [decodeU32PairSlice_append _ _ (by simp [hbsL'Len', hbsPivLen]),
                              decodeU32PairSlice_append _ _ (by omega), decodeU32PairSlice_singleton hbsPivLen, hPivDec]
                            exact (((hpermL.append_right [unpack64 piv]).append hpermR).trans (by rw [← hSplitAll])).trans hpermOut
                          · rw [decodeU32PairSlice_append _ _ (by simp [hbsL'Len', hbsPivLen]),
                              decodeU32PairSlice_append _ _ (by omega), decodeU32PairSlice_singleton hbsPivLen, hPivDec]
                            refine pairwise_append_of_le
                              (pairwise_append_of_le hsortL (List.pairwise_singleton _ _) fun a ha b hb => by
                                rw [List.mem_singleton] at hb; subst hb; exact hLltPiv a (hpermL.mem_iff.mp ha))
                              hsortR fun a ha b hb => ?_
                            rw [List.mem_append, List.mem_singleton] at ha
                            rcases ha with haL | rfl
                            · exact u32PairLe_trans (hLltPiv a (hpermL.mem_iff.mp haL)) (hPivLeR b (hpermR.mem_iff.mp hb))
                            · exact hPivLeR b (hpermR.mem_iff.mp hb))
                        ).1 rvL bv)
                  · let ancR : PairAncPivot := some (vBase + BitVec.ofNat 64 (8 * numLt), .full, bsPiv)
                    have hancR : ancValidU32 ancR bsR :=
                      ⟨hpivPtr0, hbsPivLen, fun x hx => by rw [hPivDec]; exact hPivLeR x hx⟩
                    exact Entails.trans (by simp [ancR, ancOwnU32]; sep_perm)
                      ((ih (len - (numLt + 1)) (by omega) (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) isLess (lim - 1) ancR
                        scr1 bsR k (ptsTo vBase .full bsL' ∗ ancOwnU32 anc ∗ F)
                        (by omega) (by omega) (by omega) hscr1 hbsRLen (by omega) hancR
                        (fun rv bsR' hbsR' hpermR hsortR => by
                          refine Entails.trans
                            (Q := (ptsTo vBase .full bsL' ∗
                              ptsTo (vBase + BitVec.ofNat 64 (8 * numLt)) .full bsPiv ∗
                              ptsTo (vBase + BitVec.ofNat 64 (8 * (numLt + 1))) .full bsR') ∗
                              ancOwnU32 anc ∗ F)
                            (by simp [ancR, ancOwnU32]; sep_perm) ?_
                          rw [ptsTo_merge_three hbsL'Len' hbsPivLen hbsR' h8len hnumLt]
                          refine hPost rv (bsL' ++ bsPiv ++ bsR') (by simp [hbsL'Len', hbsPivLen, hbsR']; omega) ?_ ?_
                          · rw [decodeU32PairSlice_append _ _ (by simp [hbsL'Len', hbsPivLen]),
                              decodeU32PairSlice_append _ _ (by omega), decodeU32PairSlice_singleton hbsPivLen, hPivDec]
                            exact (((hpermL.append_right [unpack64 piv]).append hpermR).trans (by rw [← hSplitAll])).trans hpermOut
                          · rw [decodeU32PairSlice_append _ _ (by simp [hbsL'Len', hbsPivLen]),
                              decodeU32PairSlice_append _ _ (by omega), decodeU32PairSlice_singleton hbsPivLen, hPivDec]
                            refine pairwise_append_of_le
                              (pairwise_append_of_le hsortL (List.pairwise_singleton _ _) fun a ha b hb => by
                                rw [List.mem_singleton] at hb; subst hb; exact hLltPiv a (hpermL.mem_iff.mp ha))
                              hsortR fun a ha b hb => ?_
                            rw [List.mem_append, List.mem_singleton] at ha
                            rcases ha with haL | rfl
                            · exact u32PairLe_trans (hLltPiv a (hpermL.mem_iff.mp haL)) (hPivLeR b (hpermR.mem_iff.mp hb))
                            · exact hPivLeR b (hpermR.mem_iff.mp hb))
                        ).1 rvL bv)
              · intro _ _ _ hStop93
                rcases hStop93 with ⟨_, _, _, hJ2, _⟩; exact nomatch hJ2
          · intro _ _ _ hStopAnc
            rcases hStopAnc with ⟨_, hJ, _⟩ | ⟨hJ, _⟩ <;> exact nomatch hJ
        let Stop72 : StepOutcome → BufMem → Prop := fun out m' =>
          (64 ≤ len ∧ out = .jump 81
            [.int .w64 (vBase + BitVec.ofNat 64 (8 * (4 * (len / 8)))),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * (7 * (len / 8)))),
             .int .w64 (BitVec.ofNat 64 (len / 8)),
             .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
             .int .w64 56#64, .int .w64 (ab 0 + 232#64)] [] ∧
            m' = [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0]) ∨
          (∃ pivIdx p1, pivIdx < len ∧ out = .jump 82
            [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
             .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
             .int .w64 56#64, .int .w64 (ab 0 + 232#64)] [] ∧
            m' = [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0])
        have hReach72 : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
            Stop72 72
            [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
             .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ancPtrU32 anc),
             .int .w64 56#64, .int .w64 (ab 0 + 232#64)] []
            [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] :=
          choosePivotBuf_ok hlen33 h8len hscr0 hbs0
            (fun h64 => BufReaches.done _ _ _ _ (Or.inl ⟨h64, rfl, rfl⟩))
            (fun pivIdx p1 hpiv => BufReaches.done _ _ _ _ (Or.inr ⟨pivIdx, p1, hpiv, rfl, rfl⟩))
        refine Entails.trans (by rw [interpBufMem_two]; sep_perm)
          (wpBlockTerm_of_bufReaches_empty (F := ancOwnU32 anc ∗ F) hReach72 ?_ ?_)
        · intro nb nvs nrs m' hStop
          rcases hStop with ⟨h64, hJ, rfl⟩ | ⟨pivIdx, p1, hpiv, hJ, rfl⟩
          · injection hJ with hnb hnvs _
            subst hnb; subst hnvs
            refine Entails.trans (by rw [interpBufMem_two]; sep_perm) ?_
            prog_enter
            prog_steps_block
            let step := len / 8
            have hstepLe : step ≤ maxLen / 8 := Nat.div_le_div_right hlenMax
            let ma : MedArg maxLen := ⟨vBase, bs0, len, 0, len, 0, 4 * step, 7 * step, step, hstepLe⟩
            refine wpProgOps_call_ext_gpr1 (sym := 0) (cc := 1) (nArgs := 4)
              (xs := [vBase + BitVec.ofNat 64 (8 * 0), vBase + BitVec.ofNat 64 (8 * (4 * step)),
                      vBase + BitVec.ofNat 64 (8 * (7 * step)), BitVec.ofNat 64 step])
              hP0 (hExtMed ma) (by simp [envGetList, envGet, step]) rfl
              (F := ptsTo (ab 0) .full scr0 ∗ ancOwnU32 anc ∗ F) ?_ ?_
            · dsimp only [ma, step]
              exact Entails.trans (by sep_perm)
                (sepConj_mono
                  (pure_sepConj_intro_left
                    ⟨rfl, hbs0, h8len, by omega,
                     Nat.zero_le _, by omega, by omega,
                     Nat.zero_le _, by omega, by omega,
                     Nat.zero_le _, by omega, by omega,
                     Nat.le_refl _⟩ (.refl _))
                  (.refl _))
            · intro rvMed
              refine ProofLib.V4.Tactics.wpOps_undef_erased
                (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) fun v hv => ?_
              cases v with
              | int w bv =>
                cases w <;> simp [Val.ty] at hv
                dsimp only [wpOps]
                refine ProofLib.V4.Tactics.wpTerm_br_erased
                  (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ?_
                simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]
                refine sepExists_elim_l fun idx => ?_
                rw [sepConj_assoc]
                refine entails_pure_left fun ⟨_, hidxLt, hrvEq⟩ => ?_
                injection hrvEq with hrv
                subst hrv
                dsimp only [ma]
                exact Entails.trans (by sep_perm) (h82_wp idx bv hidxLt)
              | v128 _ => simp [Val.ty] at hv
              | bool _ => simp [Val.ty] at hv
          · injection hJ with hnb hnvs _
            subst hnb; subst hnvs
            exact Entails.trans (by rw [interpBufMem_two]; sep_perm) (h82_wp pivIdx p1 hpiv)
        · intro _ _ _ hStop
          rcases hStop with ⟨_, hJ, _⟩ | ⟨_, _, _, hJ, _⟩ <;> exact nomatch hJ
    refine ⟨fun p0 p1 => ?_, h71⟩
    prog_enter
    prog_steps_block
    by_cases hlt33 : len < 33
    · have hCond : (BitVec.ofNat 64 len).ult 33#64 = true := by
        rw [BitVec.ult_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]; omega
      simp only [hCond, ↓reduceIte]
      by_cases hlen0 : len = 0
      · subst hlen0
        have hvb0 : vBase.toNat + 8 * 0 ≤ 2 ^ 64 := by have := vBase.isLt; omega
        exact smallSortU32_wp_ok hP3 hExtMemcpy hab0 (by omega) hscr0 hbs0 hvb0
          (fun rv bs' hbs' hperm hsort => Entails.trans (by sep_perm) (hPost rv bs' hbs' hperm hsort))
      · have hbsNe : bs0 ≠ [] := by intro h; simp [h] at hbs0; omega
        refine Entails.trans (by sep_perm)
          (entails_ptsTo_va_bound (addr := vBase) (dq := .full)
            (F := ptsTo (ab 0) .full scr0 ∗ ancOwnU32 anc ∗ F) hbsNe fun hva => ?_)
        have hvb : vBase.toNat + 8 * len ≤ 2 ^ 64 := by
          have := va_bound_lt_pow64 hva; omega
        exact Entails.trans (by sep_perm)
          (smallSortU32_wp_ok hP3 hExtMemcpy hab0 (by omega) hscr0 hbs0 hvb
            (fun rv bs' hbs' hperm hsort => Entails.trans (by sep_perm) (hPost rv bs' hbs' hperm hsort)))
    · have hCond : (BitVec.ofNat 64 len).ult 33#64 = false := by
        rw [BitVec.ult_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact h71 (by omega)

/-! ## 4. Canonical Atom Proof & Placement-Generic Public Exports -/

private theorem quicksortU32U32_canon_id :
    quicksortU32U32CanonAtom.id = canonQuicksortU32U32AtomId := rfl

private theorem ruststd_quicksort_u32_u32_canon_rec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (maxLen memcpyStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU32U32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU32U32CanonAtom pl)
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ maxLen / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU32U32AtomId)
        (median3RecU32U32Spec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (maxLen / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU32U32Sym) (heapsortU32U32Spec subBs subLen 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ∀ (limit len : Nat) (bs : List (BitVec 8)) (anc : PairAncPivot),
      len ≤ maxLen →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortU32U32CanonAtom.id)
        (quicksortU32U32Spec bs len anc limit
          (quicksortU32U32StackNeed limit maxLen memcpyStack)) := by
  intro limit
  induction limit using Nat.strongRecOn with
  | ind limit ih =>
    intro len bs anc hlenMax
    by_cases hValid : bs.length = 8 * len ∧ 8 * len < 2 ^ 64 ∧ limit < 2 ^ 32
    · rcases hValid with ⟨hbsLen, h8len, hlim32⟩
      let medStack := median3StackNeed (maxLen / 8)
      let mcs : Nat := 592 * limit + Nat.max medStack memcpyStack
      let symAddr : SymId → BitVec 64
        | 0 => pl.atomAddr canonMedian3RecU32U32AtomId
        | 1 => pl.atomAddr quicksortU32U32CanonAtom.id
        | 2 => pl.symAddr ipnsortHeapsortU32U32Sym
        | 3 => pl.symAddr ipnsortMemcpySym
        | 4 => pl.symAddr ipnsortPanicOnOrdViolationSym
        | 99 => pl.atomAddr quicksortU32U32CanonAtom.id
        | _ => 0#64
      let stackOf : SymId → Nat
        | 0 => medStack
        | 1 => mcs
        | 2 => 0
        | 3 => memcpyStack
        | 4 => 0
        | 99 => 592 + mcs
        | _ => 0
      let ext : Arm64EnvCtx :=
        ((((Arm64EnvCtx.empty symAddr quicksortU32U32_ccTable).withCallFam 0 1 (medV4Spec maxLen)).withCallFam
          1 0 (qsV4Spec maxLen limit)).withCallFam 2 2 heapV4Spec).withCallFam 3 3 memcpyV4Spec
      let v4Spec : V4CallSpec SepProp :=
        mkV4GprSpec 0 5 1
          (fun xs =>
            match xs with
            | [ptr, aLen, x2, x3, _] =>
              ⌜aLen = BitVec.ofNat 64 len ∧
                x3.truncate 32 = BitVec.ofNat 32 limit ∧
                limit < 2 ^ 32 ∧
                bs.length = 8 * len ∧
                8 * len < 2 ^ 64⌝ ∗
              ptsTo ptr .full bs ∗
              ancPivotU32U32Res anc bs x2
            | _ => ⌜False⌝)
          (fun xs _ =>
            match xs with
            | [ptr, _, x2, _, _] =>
              ∃ₛ bs' : List (BitVec 8),
                ⌜bs'.length = 8 * len ∧
                  UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice bs')⌝ ∗
                ptsTo ptr .full bs' ∗
                ancPivotU32U32Res anc bs x2
            | _ => ⌜False⌝)
      have hAbiOk := abiCallOk_of_singleMidFn_noTpidr (onExit := onExit) (ctx := ctx)
        (ext := ext) (stackOf := stackOf) (sym := 99) (ccId := 0) (cc := quicksortU32U32_cc)
        (sig := CallSig.c 5 1 (592 + mcs) .sysv) (flavor := .sysv)
        (fn := quicksortU32U32_l2) (spec := v4Spec)
        (hExt := by
          intro s cId c sig' sp hCalls hLk hSig
          rcases hCalls with ⟨rfl, rfl, p, rfl⟩ | hCalls
          · -- sym 3: memcpy
            dsimp only [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, quicksortU32U32_ccTable,
              quicksortU32U32_ccEntries, List.find?, Option.map] at hLk
            injection hLk with hc; subst hc
            dsimp only [stackOf, callConvToCallSig?] at hSig
            injection hSig with hsigEq; subst hsigEq
            have hAbiMem := fnSpecAt_iff_abiCallOk.mp (hMemcpy p.1 p.2)
            refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl memcpyStack) ?_ ?_ hAbiMem
            · intro rb
              simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, memcpyV4Spec, mkV4GprSpec,
                ipnsortMemcpySpec, CallSpec.fn3_void, CallSig.c, CallSig.readArgs,
                regLoc_gprs_3, CallSpec.a64, AbiVal.as64, RegLoc.read,
                abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
              exact .refl _
            · intro rb rb' _
              simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, memcpyV4Spec, mkV4GprSpec,
                ipnsortMemcpySpec, CallSpec.fn3_void, CallSig.c, CallSig.readArgs, CallSig.readRets,
                regLoc_gprs_3, CallSpec.a64, AbiVal.as64, RegLoc.read,
                abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
              exact .refl _
          · rcases hCalls with ⟨rfl, rfl, a, rfl⟩ | hCalls
            · -- sym 2: heapsort
              dsimp only [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, quicksortU32U32_ccTable,
                quicksortU32U32_ccEntries, List.find?, Option.map] at hLk
              injection hLk with hc; subst hc
              dsimp only [stackOf, callConvToCallSig?] at hSig
              injection hSig with hsigEq; subst hsigEq
              have hAbiHeap := fnSpecAt_iff_abiCallOk.mp (hHeap a.bs a.len)
              refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl 0) ?_ ?_ hAbiHeap
              · intro rb
                simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, heapV4Spec, mkV4GprSpec,
                  heapsortU32U32Spec, CallSpec.fn2_void, CallSig.c, CallSig.readArgs,
                  regLoc_gprs_2, CallSpec.a64, AbiVal.as64, RegLoc.read,
                  abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
                refine entails_pure_left fun ⟨hxs, h1, h2⟩ => ?_
                injection hxs with hx0 hxs1; injection hxs1 with hx1 _
                rw [hx0]
                exact pure_sepConj_intro_left ⟨hx1, h1, h2⟩ (.refl _)
              · intro rb rb' _
                simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, heapV4Spec, mkV4GprSpec,
                  heapsortU32U32Spec, CallSpec.fn2_void, CallSig.c, CallSig.readArgs, CallSig.readRets,
                  regLoc_gprs_2, CallSpec.a64, AbiVal.as64, RegLoc.read,
                  abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
                refine sepExists_elim fun bs' => ?_
                refine entails_pure_left fun ⟨hlen', hSort⟩ => ?_
                rw [unstableSortedByKey_u32PairKey_iff] at hSort
                refine Entails.trans ?_ (sepExists_intro _ bs')
                exact pure_sepConj_intro_left ⟨hlen', hSort.1, hSort.2⟩ (.refl _)
            · rcases hCalls with ⟨rfl, rfl, a, rfl⟩ | hCalls
              · -- sym 1: recursive quicksort
                dsimp only [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, quicksortU32U32_ccTable,
                  quicksortU32U32_ccEntries, List.find?, Option.map] at hLk
                injection hLk with hc; subst hc
                dsimp only [stackOf, callConvToCallSig?, quicksortU32U32_cc] at hSig
                injection hSig with hsigEq; subst hsigEq
                have hAbiRec := fnSpecAt_iff_abiCallOk.mp (ih a.lim' a.hlt a.len a.bs a.anc a.hlenLe)
                refine fnSpecAt_of_abiCallOk_conseq ?_ ?_ ?_ hAbiRec
                · change quicksortU32U32StackNeed a.lim' maxLen memcpyStack ≤ mcs
                  dsimp only [quicksortU32U32StackNeed, mcs, medStack]
                  have := a.hlt; omega
                · intro rb
                  simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, qsV4Spec, mkV4GprSpec,
                    quicksortU32U32Spec, CallSpec.fn5_void, CallSig.c, CallSig.readArgs,
                    regLoc_gprs_5, CallSpec.a64, AbiVal.as64, RegLoc.read,
                    abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
                  refine entails_pure_left fun ⟨hxs, h1, h2, h3, h4⟩ => ?_
                  injection hxs with hx0 hxs1; injection hxs1 with hx1 hxs2
                  injection hxs2 with hx2 hxs3; injection hxs3 with hx3 hxs4
                  injection hxs4 with hx4 _
                  rw [hx0]
                  refine pure_sepConj_intro_left ⟨hx1, ?_, h3, h1, h2⟩
                    (sepConj_mono (.refl _) (ancPivotU32U32Res_of_split a.anc a.bs _ hx2 h4))
                  rw [hx3]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
                · intro rb rb' _
                  simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, qsV4Spec, mkV4GprSpec,
                    quicksortU32U32Spec, CallSpec.fn5_void, CallSig.c, CallSig.readArgs, CallSig.readRets,
                    regLoc_gprs_5, CallSpec.a64, AbiVal.as64, RegLoc.read,
                    abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
                  refine sepExists_elim fun bs' => ?_
                  refine entails_pure_left fun ⟨hlen', hSort⟩ => ?_
                  rw [unstableSortedByKey_u32PairKey_iff] at hSort
                  refine Entails.trans (sepConj_mono (.refl _) (ancPivotU32U32Res_to_split a.anc a.bs _)) ?_
                  refine Entails.trans
                    (Q := ⌜readGpr8 rb ⟨2, by decide⟩ = ancPtrU32 a.anc ∧ ancValidU32 a.anc a.bs⌝ ∗
                      ptsTo (readGpr8 rb ⟨0, by decide⟩) .full bs' ∗ ancOwnU32 a.anc)
                    (by sep_perm) ?_
                  refine entails_pure_left fun ⟨_, _⟩ => ?_
                  refine sepConj_mono ?_ (.refl _)
                  refine Entails.trans ?_ (sepExists_intro _ bs')
                  exact pure_sepConj_intro_left ⟨hlen', hSort.1, hSort.2⟩ (.refl _)
              · rcases hCalls with ⟨rfl, rfl, a, rfl⟩ | hEmpty
                · -- sym 0: median3_rec
                  dsimp only [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, quicksortU32U32_ccTable,
                    quicksortU32U32_ccEntries, List.find?, Option.map] at hLk
                  injection hLk with hc; subst hc
                  dsimp only [stackOf, callConvToCallSig?] at hSig
                  injection hSig with hsigEq; subst hsigEq
                  have hAbiMed := fnSpecAt_iff_abiCallOk.mp
                    (hMed3 a.base a.bs a.sliceLen a.lo a.hi a.ia a.ib a.ic a.n a.hn)
                  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl medStack) ?_ ?_ hAbiMed
                  · intro rb
                    simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, medV4Spec, mkV4GprSpec,
                      median3RecU32U32Spec, CallSpec.fn4, CallSig.c, CallSig.readArgs,
                      regLoc_gprs_4, CallSpec.a64, AbiVal.as64, RegLoc.read,
                      abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
                    refine entails_pure_left fun ⟨hxs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ => ?_
                    injection hxs with hx0 hxs1; injection hxs1 with hx1 hxs2
                    injection hxs2 with hx2 hxs3; injection hxs3 with hx3 _
                    exact pure_sepConj_intro_left
                      ⟨hx0, hx1, hx2, hx3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ (.refl _)
                  · intro rb rb' _
                    simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, medV4Spec, mkV4GprSpec,
                      median3RecU32U32Spec, CallSpec.fn4, CallSig.c, CallSig.readArgs, CallSig.readRets,
                      regLoc_gprs_1, regLoc_gprs_4, CallSpec.a64, AbiVal.as64, RegLoc.read,
                      abiValToValExact, matchGprList, List.map, List.reverse, List.reverseAux]
                    refine sepExists_elim fun idx => ?_
                    refine entails_pure_left fun ⟨hlo, hhi, hrv⟩ => ?_
                    refine Entails.trans ?_ (sepExists_intro _ idx)
                    exact pure_sepConj_intro_left ⟨hlo, hhi, by rw [hrv]⟩ (.refl _)
                · exact False.elim hEmpty)
        (hLookup := rfl)
        (hSig := rfl)
        (hLower := by
          intro envCtx hSymAddr _ hCC hEnvCalls
          have hLS := quicksortU32U32_lowerSoundWith onExit pl ctx envCtx mcs
            (fun d => stackOf d.sym)
            hCode hVen
            (by
              intro d hd
              simp only [quicksortU32U32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl
              · change medStack ≤ mcs; dsimp only [mcs]
                exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
              · change mcs ≤ mcs; exact Nat.le_refl _
              · change 0 ≤ mcs; exact Nat.zero_le _
              · change memcpyStack ≤ mcs; dsimp only [mcs]
                exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)
              · change 0 ≤ mcs; exact Nat.zero_le _)
            (by
              intro d calleeCc sig' sp hd hLk hSig hCall
              simp only [quicksortU32U32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl
              · have hFn := hEnvCalls 0 1 calleeCc sig' sp hLk hSig hCall
                exact ⟨rfl, by simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
                  LinkPlacement.resolveTarget] using hFn⟩
              · have hFn := hEnvCalls 1 0 calleeCc sig' sp hLk hSig hCall
                exact ⟨rfl, by simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
                  LinkPlacement.resolveTarget, quicksortU32U32_canon_id] using hFn⟩
              · have hFn := hEnvCalls 2 2 calleeCc sig' sp hLk hSig hCall
                exact ⟨rfl, by simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
                  LinkPlacement.resolveTarget, ipnsortHeapsortU32U32Sym] using hFn⟩
              · have hFn := hEnvCalls 3 3 calleeCc sig' sp hLk hSig hCall
                exact ⟨rfl, by simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
                  LinkPlacement.resolveTarget, ipnsortMemcpySym] using hFn⟩
              · have hFn := hEnvCalls 4 4 calleeCc sig' sp hLk hSig hCall
                exact ⟨rfl, by simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
                  LinkPlacement.resolveTarget, ipnsortPanicOnOrdViolationSym] using hFn⟩)
            (by
              intro d hd hJump _
              simp only [quicksortU32U32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl
              · exact absurd hJump (by decide)
              · exact absurd hJump (by decide)
              · exact Nat.zero_le _
              · exact absurd hJump (by decide)
              · exact absurd hJump (by decide))
          simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr, stackOf,
            quicksortU32U32_hints] using hLS.forget)
        (hWp := by
          intro args
          dsimp only [v4Spec, mkV4GprSpec]
          refine matchGprList_elim 5 args _
            (fun vals => wpProgCall arm64V4Arch .erased
              (MidProg.add MidProg.empty 99 { fn := quicksortU32U32_l2, cc := 0, abPred := fun _ => True })
              ext {} (fun o _ => onExit o) 99 0 vals fun rets =>
              matchGprList 5 vals fun xs => matchGprList 1 rets fun _ =>
                match xs with
                | [ptr, _, x2, _, _] =>
                  ∃ₛ bs' : List (BitVec 8),
                    ⌜bs'.length = 8 * len ∧
                      UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice bs')⌝ ∗
                    ptsTo ptr .full bs' ∗
                    ancPivotU32U32Res anc bs x2
                | _ => ⌜False⌝)
            fun xs hLen5 => ?_
          rcases xs with _ | ⟨ptr, _ | ⟨aLen, _ | ⟨x2, _ | ⟨x3, _ | ⟨isLess, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hLen5)
          refine entails_pure_left fun ⟨hLenEq, hLimEq, _, _, _⟩ => ?_
          subst hLenEq
          refine Entails.trans (sepConj_mono (.refl _) (ancPivotU32U32Res_to_split anc bs x2)) ?_
          refine Entails.trans
            (Q := ⌜x2 = ancPtrU32 anc ∧ ancValidU32 anc bs⌝ ∗ ptsTo ptr .full bs ∗ ancOwnU32 anc)
            (by sep_perm) ?_
          refine entails_pure_left fun ⟨hx2Eq, hancValid⟩ => ?_
          subst hx2Eq
          refine wpProgCall_enter_uninit (A := arm64V4Arch)
            (MidProg.lookup_add_eq MidProg.empty 99 { fn := quicksortU32U32_l2, cc := 0, abPred := fun _ => True })
            rfl fun ab _ => ?_
          change ((ptsTo ptr .full bs ∗ ancOwnU32 anc) ∗
            (⌜(ab 0).toNat + 496 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 496 ∗ emp)) ⊢ _
          refine Entails.trans
            (Q := ⌜(ab 0).toNat + 496 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 496 ∗ ptsTo ptr .full bs ∗ ancOwnU32 anc)
            (by sep_perm) (entails_pure_left fun hab0 => ?_)
          refine uninitBupd_materialize arm64V4Arch.logic (ab 0) 496 _ _ fun scr0 hscr0 => ?_
          refine entails_uninitBupd_intro _ _ _ ?_
          prog_enter
          prog_steps_block
          have hP0 : (MidProg.add MidProg.empty 99 { fn := quicksortU32U32_l2, cc := 0, abPred := fun _ => True }).fns 0 = none := by simp [MidProg.add]
          have hP1 : (MidProg.add MidProg.empty 99 { fn := quicksortU32U32_l2, cc := 0, abPred := fun _ => True }).fns 1 = none := by simp [MidProg.add]
          have hP2 : (MidProg.add MidProg.empty 99 { fn := quicksortU32U32_l2, cc := 0, abPred := fun _ => True }).fns 2 = none := by simp [MidProg.add]
          have hP3 : (MidProg.add MidProg.empty 99 { fn := quicksortU32U32_l2, cc := 0, abPred := fun _ => True }).fns 3 = none := by simp [MidProg.add]
          have hExtMed : ∀ a : MedArg maxLen, ext.calls 0 1 (medV4Spec maxLen a) := fun a =>
            Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..)))
          have hExtQs : ∀ a : QsRecArg maxLen limit, ext.calls 1 0 (qsV4Spec maxLen limit a) := fun a =>
            Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..))
          have hExtHeap : ∀ a : HeapArg, ext.calls 2 2 (heapV4Spec a) := fun a =>
            Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..)
          have hExtMemcpy : ∀ p : List (BitVec 8) × List (BitVec 8), ext.calls 3 3 (memcpyV4Spec p) := fun p =>
            Arm64EnvCtx.withCallFam_self ..
          have hPostGoal : ∀ rv bs', bs'.length = 8 * len →
              List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs) →
              List.Pairwise u32PairLe (decodeU32PairSlice bs') →
              (ptsTo ptr .full bs' ∗ ancOwnU32 anc ∗ emp) ⊢
                v4Spec.post ([ptr, BitVec.ofNat 64 len, ancPtrU32 anc, x3, isLess].map (Val.int .w64)) [.int .w64 rv] := by
            intro rv bs' hbs' hperm hsort
            dsimp only [v4Spec, mkV4GprSpec, List.map, matchGprList]
            refine Entails.trans (by rw [sepConj_emp]; exact .refl _) ?_
            refine Entails.trans ?_ (sepExists_intro _ bs')
            exact pure_sepConj_intro_left
              ⟨hbs', unstableSortedByKey_u32PairKey_iff.mpr ⟨hperm, hsort⟩⟩
              (sepConj_mono (.refl _) (ancPivotU32U32Res_of_split anc bs _ rfl hancValid))
          by_cases h33 : 33 ≤ len
          · have hCond : (33#64 : BitVec 64).ule (BitVec.ofNat 64 len) = true := by
              rw [BitVec.ule_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]; omega
            simp only [hCond, ↓reduceIte]
            prog_enter
            prog_steps_block
            rw [hLimEq, bv32_zext64_ofNat hlim32]
            refine Entails.trans (by rw [sepConj_emp]; sep_perm)
              ((quicksortLoop_wp_ok hP0 hP1 hP2 hP3 hExtMed hExtQs hExtHeap hExtMemcpy hab0
                len ptr isLess limit anc scr0 bs _ emp hlenMax (Nat.le_refl _) hlim32 hscr0 hbsLen h8len hancValid
                hPostGoal).2 h33)
          · have hCond : (33#64 : BitVec 64).ule (BitVec.ofNat 64 len) = false := by
              rw [BitVec.ule_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]; omega
            simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            by_cases hlen0 : len = 0
            · subst hlen0
              have hvb0 : ptr.toNat + 8 * 0 ≤ 2 ^ 64 := by have := ptr.isLt; omega
              exact Entails.trans (by sep_perm)
                (smallSortU32_wp_ok hP3 hExtMemcpy hab0 (by omega) hscr0 hbsLen hvb0
                  (fun rv bs' hbs' hperm hsort => Entails.trans (by rw [sepConj_emp]; sep_perm) (hPostGoal rv bs' hbs' hperm hsort)))
            · have hbsNe : bs ≠ [] := by intro h; simp [h] at hbsLen; omega
              refine Entails.trans (by sep_perm)
                (entails_ptsTo_va_bound (addr := ptr) (dq := .full)
                  (F := ptsTo (ab 0) .full scr0 ∗ ancOwnU32 anc) hbsNe fun hva => ?_)
              have hvb : ptr.toNat + 8 * len ≤ 2 ^ 64 := by
                have := va_bound_lt_pow64 hva; omega
              exact Entails.trans (by sep_perm)
                (smallSortU32_wp_ok hP3 hExtMemcpy hab0 (by omega) hscr0 hbsLen hvb
                  (fun rv bs' hbs' hperm hsort => Entails.trans (by rw [sepConj_emp]; sep_perm) (hPostGoal rv bs' hbs' hperm hsort))))
      rw [← V4CallSpec.toCallSpec_toAbiSpec_eq (sig := CallSig.c 5 1 (592 + mcs) .sysv) rfl v4Spec] at hAbiOk
      have hAbiOk' : AbiCallOk onExit (pl.atomAddr quicksortU32U32CanonAtom.id) ctx
          (V4CallSpec.toCallSpec (CallSig.c 5 1 (592 + mcs) .sysv) v4Spec).toAbiSpec .sysv := by
        simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr] using hAbiOk
      refine fnSpecAt_of_abiCallOk_conseq ?_ ?_ ?_ hAbiOk'
      · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, CallSig.c,
          quicksortU32U32Spec, CallSpec.fn5_void, quicksortU32U32StackNeed, mcs, medStack]
        omega
      · intro rb
        simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, v4Spec, mkV4GprSpec,
          quicksortU32U32Spec, CallSpec.fn5_void, CallSig.c, CallSig.readArgs,
          regLoc_gprs_5, CallSpec.a64, AbiVal.as64, RegLoc.read,
          abiValToValExact, matchGprList, List.map]
        exact .refl _
      · intro rb rb' _
        simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, v4Spec, mkV4GprSpec,
          quicksortU32U32Spec, CallSpec.fn5_void, CallSig.c, CallSig.readArgs, CallSig.readRets,
          regLoc_gprs_5, CallSpec.a64, AbiVal.as64, RegLoc.read,
          abiValToValExact, matchGprList, List.map]
        exact .refl _
    · exact fnSpecAt_iff_abiCallOk.mpr <| abiCallOk_of_false_pre fun rb => by
        simp only [quicksortU32U32Spec, CallSpec.toAbiSpec, CallSpec.fn5_void, CallSig.c,
          CallSig.readArgs, regLoc_gprs_5, CallSpec.a64, AbiVal.as64,
          RegLoc.read, List.map]
        exact entails_pure_left fun ⟨_, _, hlim32, hbsLen, h8len⟩ =>
          False.elim (hValid ⟨hbsLen, h8len, hlim32⟩)

/-- Canonical `FnSpecAt` for Rust 1.98.1 `core::slice::sort::unstable::quicksort::quicksort<(u32, u32)>`. -/
private theorem ruststd_quicksort_u32_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hStack : quicksortU32U32StackNeed limit len memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU32U32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU32U32CanonAtom pl)
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ len / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU32U32AtomId)
        (median3RecU32U32Spec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (len / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU32U32Sym) (heapsortU32U32Spec subBs subLen 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortU32U32CanonAtom.id)
      (quicksortU32U32Spec bs len anc limit stackNeed) := by
  have hBase := ruststd_quicksort_u32_u32_canon_rec len memcpyStack hCode hVen hMed3 hHeap hMemcpy
    limit len bs anc (Nat.le_refl len)
  exact Entails.trans hBase
    (fnSpecAt_mono (fun _ => .refl _) (fun _ _ => .refl _) hStack rfl rfl rfl)

/-- Placement-generic `FnSpecAt` for any code atom matching `quicksort<(u32, u32)>`. -/
public theorem ruststd_quicksort_u32_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU32U32Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU32U32StackNeed limit len memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ len / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU32U32Spec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (len / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU32U32Spec subBs subLen 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (quicksortU32U32Spec bs len anc limit stackNeed) := by
  let idMap := ipnsortIdMap2 canonQuicksortU32U32AtomId atom.id canonMedian3RecU32U32AtomId median3Id
  let symMap := quicksortSymMap ipnsortHeapsortU32U32Sym heapsortSym panicSym
  simp only [isQuicksortU32U32Atom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  have hid : atom.id = idMap quicksortU32U32CanonAtom.id := by
    rw [quicksortU32U32_canon_id]
    simp [idMap, ipnsortIdMap2]
  have hMedId : idMap canonMedian3RecU32U32AtomId = median3Id := by
    simp [idMap, ipnsortIdMap2, canonQuicksortU32U32AtomId, canonMedian3RecU32U32AtomId]
  have hHeapS : symMap ipnsortHeapsortU32U32Sym = heapsortSym := by
    simp [symMap, quicksortSymMap, ipnsortHeapsortU32U32Sym]
  have hMemcpyS : symMap ipnsortMemcpySym = ipnsortMemcpySym := by
    simp [symMap, quicksortSymMap, ipnsortHeapsortU32U32Sym, ipnsortPanicOnOrdViolationSym,
      ipnsortMemcpySym]
  have hCode' : ctx ⊢ CodeAtomLoaded quicksortU32U32CanonAtom (pullPlacement0 pl idMap symMap) :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hid (by decide) hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded quicksortU32U32CanonAtom (pullPlacement0 pl idMap symMap) :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hid hRels)
  have hRes := ruststd_quicksort_u32_u32_canon_fnSpecAt
    (pl := pullPlacement0 pl idMap symMap) bs len anc limit stackNeed memcpyStack
    hStack hCode' hVen'
    (fun base subBs subLen lo hi iA iB iC n hn => by
      simpa [pullPlacement0, hMedId] using hMed3 base subBs subLen lo hi iA iB iC n hn)
    (fun subBs subLen => by
      simpa [pullPlacement0, hHeapS] using hHeap subBs subLen)
    (fun dstBs srcBs => by
      simpa [pullPlacement0, hMemcpyS] using hMemcpy dstBs srcBs)
  simpa [pullPlacement0, ← hid] using hRes

/-- Placement-generic `AbiCallOk` export for any code atom matching `quicksort<(u32, u32)>`. -/
public theorem ruststd_quicksort_u32_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (median3Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (memcpyStack : Nat := 0)
    (hMatch : isQuicksortU32U32Atom atom median3Id heapsortSym panicSym = true)
    (hStack : quicksortU32U32StackNeed limit len memcpyStack ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ len / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU32U32Spec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (len / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU32U32Spec subBs subLen 0))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortMemcpySym)
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (quicksortU32U32Spec bs len anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_quicksort_u32_u32_fnSpecAt atom median3Id heapsortSym panicSym bs len anc limit
      stackNeed memcpyStack hMatch hStack hCode hVen hMed3 hHeap hMemcpy)

end VerifiedLibraries.RustStd.Sort
