/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.Qsort.Defs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.PartialInsertionSortV4

/-!
# ProofLib V5 `pdq.partialInsertionSort` Proofs (`VerifiedLibraries.Musl.Proofs.Qsort.PartialInsertionSort`)

Canonical zero-relocation ProofLib V5 Tier 0 (`MidProg`) proofs for stock Zig 0.17.1 / musl
`pdq.partialInsertionSort(a, b, ctxPtr)` (`165` insns, `stackNeed := 128 + max 16 cmpStack`,
`0` relocations, 32-byte local alloca, 5 indirect `BLR` sites targeting `ctx.wrapAddr`) backed by
the out-of-source generated `NoTpidr` V4/V5 certificate (`Generated/PartialInsertionSortV4`):
- `partialInsertionSort_codeAtom_ok`
- `partialInsertionSort_canon_ok`
- `partialInsertionSort_atom_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.PartialInsertionSortV4

/-! ## 1. Pure Bitvector & Separation-Logic Helpers -/

private theorem bv64_sign_bit_eq_zero_iff (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) == 0#64) = !(ret.truncate 32).slt 0#32 := by
  rw [← bit31_eq_slt_zero]
  have hbit31 : (ret.truncate 32).getLsbD 31 = ret.getLsbD 31 := by
    simp [BitVec.truncate_eq_setWidth]
  rw [hbit31]
  cases h : ret.getLsbD 31
  · simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h31 : i = 31
    · subst h31; rw [h, Bool.false_and]
    · have hc : (0x80000000#64 : BitVec 64).getLsbD i = false := by
        revert i hi h31; decide
      rw [hc, Bool.and_false]
  · simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro heq
    have hbit := congrArg (fun x : BitVec 64 => x.getLsbD 31) heq
    have hc : (0x80000000#64 : BitVec 64).getLsbD 31 = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h, hc, Bool.and_self] at hbit
    exact Bool.noConfusion hbit

private theorem bv64_sign_bit_ne_zero_iff (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) != 0#64) = (ret.truncate 32).slt 0#32 := by
  simp only [bne, bv64_sign_bit_eq_zero_iff, Bool.not_not]

private theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  simp at this
  omega

private theorem bv64_ofNat_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h : a = (a - b) + b := by omega
  conv => lhs; lhs; rw [h, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

private theorem bv64_sub_ne_zero_of_ne {a b : Nat} (hne : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = false := by
  refine beq_eq_false_iff_ne.mpr fun h => hne ?_
  have hEq : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (fun x => x + BitVec.ofNat 64 b) h
    simpa [BitVec.sub_add_cancel] using this
  have ht := congrArg BitVec.toNat hEq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  exact ht

private theorem bv64_add_neg_eq_sub (p : BitVec 64) (s : Nat) :
    p + (0#64 - BitVec.ofNat 64 s) = p - BitVec.ofNat 64 s := by
  bv_omega

private theorem bv64_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

private theorem bv64_sub_one {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  bv64_sub_ofNat_eq hn

private theorem bv64_sub_two {n : Nat} (hn : 2 ≤ n) :
    BitVec.ofNat 64 n - 2#64 = BitVec.ofNat 64 (n - 2) :=
  bv64_sub_ofNat_eq hn

private theorem ptsTo_cons_full (addr : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8))
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsTo addr .full (b :: bs) = (ptsTo addr .full [b] ∗ ptsTo (addr + 1#64) .full bs) := by
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := [b]) (bs2 := bs) (by simp; omega)
  simpa using h

/-- Split `ptsTo esPtr .full (E.rowsBytes cur)` around two adjacent elements `i` and `i + 1`,
    producing a magic wand that reassembles `listSwap cur i (i + 1)` after swapping their bytes. -/
private theorem rowsBytes_split_adj {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (cur : List α) {i : Nat} (hi1 : i + 1 < cur.length)
    (hlen64 : E.elemSize * cur.length ≤ 2 ^ 64) :
    ptsTo esPtr .full (E.rowsBytes cur) ⊢
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes (cur[i]'(by omega))) ∗
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes (cur[i + 1]'hi1)) ∗
      (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes (cur[i + 1]'hi1)) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes (cur[i]'(by omega))) -∗
        ptsTo esPtr .full (E.rowsBytes (listSwap cur i (i + 1)))) := by
  have hi : i < cur.length := by omega
  let p0 := cur.take i
  let p2 := cur.drop (i + 2)
  have hCur : cur = p0 ++ cur[i] :: cur[i + 1] :: p2 := by
    have h1 := (List.take_append_drop i cur).symm
    have h2 : cur.drop i = cur[i] :: cur.drop (i + 1) := List.drop_eq_getElem_cons hi
    have h3 : cur.drop (i + 1) = cur[i + 1] :: p2 := List.drop_eq_getElem_cons hi1
    rw [h2, h3] at h1; exact h1
  have hSwap : listSwap cur i (i + 1) = p0 ++ cur[i + 1] :: cur[i] :: p2 := by
    have hLenP0 : p0.length = i := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    apply List.ext_getElem
    · simp [p0, p2, hLenP0]; omega
    · intro k hk1 hk2
      have hk : k < cur.length := by simpa using hk1
      rw [listSwap_getElem cur hi hi1 hk]
      by_cases hlt : k < i
      · simp only [show k ≠ i + 1 by omega, show k ≠ i by omega, ↓reduceIte]
        rw [List.getElem_append_left (by rw [hLenP0]; exact hlt), List.getElem_take]
      · by_cases hki : k = i
        · subst hki
          simp only [show k ≠ k + 1 by omega, ↓reduceIte]
          rw [List.getElem_append_right (by rw [hLenP0]; omega)]
          simp [hLenP0]
        · by_cases hki1 : k = i + 1
          · subst hki1
            simp only [↓reduceIte]
            rw [List.getElem_append_right (by rw [hLenP0]; omega)]
            have hsub : i + 1 - p0.length = 1 := by omega
            simp [hsub]
          · simp only [hki, hki1, ↓reduceIte]
            rw [List.getElem_append_right (by rw [hLenP0]; omega)]
            have hsub : k - p0.length = (k - (i + 2)) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop, p2]
            congr 1; omega
  have hBytes : E.rowsBytes cur =
      E.rowsBytes p0 ++ (E.toBytes cur[i] ++ (E.toBytes cur[i + 1] ++ E.rowsBytes p2)) := by
    conv => lhs; rw [hCur]
    simp only [E.rowsBytes_append, E.rowsBytes_cons]
  have hBytesSwap : E.rowsBytes (listSwap cur i (i + 1)) =
      E.rowsBytes p0 ++ (E.toBytes cur[i + 1] ++ (E.toBytes cur[i] ++ E.rowsBytes p2)) := by
    rw [hSwap]
    simp only [E.rowsBytes_append, E.rowsBytes_cons]
  have hLen0 : (E.rowsBytes p0).length = E.elemSize * i := by
    rw [E.rowsBytes_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hLenTot : (E.rowsBytes p0).length +
      ((E.toBytes cur[i]).length + ((E.toBytes cur[i + 1]).length + (E.rowsBytes p2).length)) ≤ 2 ^ 64 := by
    have hEq := congrArg List.length hBytes
    rw [E.rowsBytes_length] at hEq
    simp only [List.length_append] at hEq
    omega
  have hAddr1 : esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length =
      esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) := by
    rw [E.toBytes_len, bv64_elem_ptr_add_step]
  have hAddr1' : esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i + 1]).length =
      esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) := by
    rw [E.toBytes_len, bv64_elem_ptr_add_step]
  have hAddr2Eq : (E.toBytes cur[i + 1]).length = (E.toBytes cur[i]).length := by
    rw [E.toBytes_len, E.toBytes_len]
  have hSplit1 : ptsTo esPtr .full (E.rowsBytes cur) =
      (ptsTo esPtr .full (E.rowsBytes p0) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes cur[i]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes cur[i + 1]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) + BitVec.ofNat 64 E.elemSize)
         .full (E.rowsBytes p2)) := by
    rw [hBytes]
    rw [ptsTo_append (by simp only [List.length_append]; omega), hLen0]
    rw [ptsTo_append (by simp only [List.length_append]; omega), hAddr1]
    rw [ptsTo_append (by omega), E.toBytes_len]
  have hSplit2 : ptsTo esPtr .full (E.rowsBytes (listSwap cur i (i + 1))) =
      (ptsTo esPtr .full (E.rowsBytes p0) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes cur[i + 1]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes cur[i]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) + BitVec.ofNat 64 E.elemSize)
         .full (E.rowsBytes p2)) := by
    rw [hBytesSwap]
    rw [ptsTo_append (by simp only [List.length_append, hAddr2Eq]; omega), hLen0]
    rw [ptsTo_append (by simp only [List.length_append, hAddr2Eq]; omega), hAddr1']
    rw [ptsTo_append (by omega), E.toBytes_len]
  rw [hSplit1, hSplit2]
  let rest := ptsTo esPtr .full (E.rowsBytes p0) ∗
    ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) + BitVec.ofNat 64 E.elemSize)
      .full (E.rowsBytes p2)
  have hJoin : rest ⊢
      (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes cur[i + 1]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes cur[i]) -∗
        (ptsTo esPtr .full (E.rowsBytes p0) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes cur[i + 1]) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes cur[i]) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) + BitVec.ofNat 64 E.elemSize)
           .full (E.rowsBytes p2))) := by
    refine sepImp_intro ?_; dsimp only [rest]; sep_perm
  refine Entails.trans (Q := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) .full (E.toBytes cur[i]) ∗
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1))) .full (E.toBytes cur[i + 1]) ∗ rest)
    (by dsimp only [rest]; sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ hJoin)

/-! ## 2. V5 `MidProg` Setup, Stack Ownership & Indirect `wrap` Call Helper -/

/-- Single-function `MidProg` for `partialInsertionSort_l1` (entry sym `0`, cc `0`). -/
private def pisProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := partialInsertionSort_l1, cc := 0 }

/-- `Arm64EnvCtx` supplying indirect `qsortWrapV4Spec` calls at `wrapAddr` (`ccId = 1`). -/
private def pisEnvCtx {α : Type} (E : QsortElem α)
    (entry esPtr wrapAddr cmpAddr : BitVec 64) (cmpRes : SepProp) (cur0 : List α) :
    Arm64EnvCtx where
  symAddr := fun _ => entry
  calls := fun _ _ _ => False
  callsInd := fun tgt ccId sp =>
    tgt = wrapAddr ∧ ccId = 1 ∧
    ∃ cur' i j, cur'.Perm cur0 ∧ sp = qsortWrapV4Spec E esPtr cmpAddr .full cmpRes cur' i j
  callConvs := partialInsertionSort_ccTable

/-- Unspilled 32-byte alloca layout (`a` stored at `ab 0 + 24`, offsets `0..23` uninit). -/
private def PisStackInit (ab : AllocaId → BitVec 64) (a : Nat) : SepProp :=
  ptsToUninit (ab 0) 8 ∗
  ptsToUninit (ab 0 + 8#64) 4 ∗
  ptsToUninit (ab 0 + 12#64) 4 ∗
  ptsToUninit (ab 0 + 16#64) 8 ∗
  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 a)

/-- Spilled 32-byte alloca layout (`rem` at `+0`, `0#32` at `+12`, `limit` at `+16`, `a` at `+24`). -/
private def PisStackSpilled (ab : AllocaId → BitVec 64) (a rem limit : Nat) : SepProp :=
  ptsToU64 (ab 0) .full (BitVec.ofNat 64 rem) ∗
  ptsToUninit (ab 0 + 8#64) 4 ∗
  ptsToU32 (ab 0 + 12#64) .full 0#32 ∗
  ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 limit) ∗
  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 a)

/-- Reclaim `PisStackInit` back to `|==> allocaRes partialInsertionSort_l1.allocas ab`. -/
private theorem pisStackInit_reclaim (ab : AllocaId → BitVec 64) (a : Nat) :
    (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ PisStackInit ab a) ⊢
      |==> midAllocaRes arm64V4Arch.logic partialInsertionSort_l1.allocas ab := by
  unfold PisStackInit
  rw [midAllocaRes_arm64_eq]
  have hAllocEq : partialInsertionSort_l1.allocas = [{ size := 32, align := 16 }] := rfl
  rw [hAllocEq]
  simp only [allocaRes, allocaResAux]
  refine pure_sepConj_elim_left fun hAb => ?_
  have h24 : ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 a) ⊢ |==> ptsToUninit (ab 0 + 24#64) 8 :=
    ptsToU64_bupd_uninit _ _
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ h24)))) ?_
  refine Entails.trans (Q := (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8) ∗
      |==> ptsToUninit (ab 0 + 24#64) 8) (by sep_perm) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
  have hJoin : ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8) ∗
      ptsToUninit (ab 0 + 24#64) 8) ⊢ ptsToUninit (ab 0) 32 := by
    have j1 : (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) ⊢
        ptsToUninit (ab 0 + 16#64) 16 := by
      simpa [BitVec.add_assoc] using (Entails.of_eq (ptsToUninit_split (ab 0 + 16#64) 8 8 (by omega)).symm)
    have j2 : (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 16) ⊢
        ptsToUninit (ab 0 + 12#64) 20 := by
      simpa [BitVec.add_assoc] using (Entails.of_eq (ptsToUninit_split (ab 0 + 12#64) 4 16 (by omega)).symm)
    have j3 : (ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 12#64) 20) ⊢
        ptsToUninit (ab 0 + 8#64) 24 := by
      simpa [BitVec.add_assoc] using (Entails.of_eq (ptsToUninit_split (ab 0 + 8#64) 4 20 (by omega)).symm)
    have j4 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) ⊢
        ptsToUninit (ab 0) 32 :=
      Entails.of_eq (ptsToUninit_split (ab 0) 8 24 (by omega)).symm
    refine Entails.trans (Q := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
        ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8) (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ j1)))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ j2))
        (Entails.trans (sepConj_mono_right _ j3) j4))
  refine Entails.trans hJoin ?_
  refine Entails.trans (pure_sepConj_intro_left hAb (Entails.refl _)) ?_
  sep_perm

/-- Reclaim `PisStackSpilled` back to `|==> PisStackInit` (and thus `midAllocaRes`). -/
private theorem pisStackSpilled_to_init (ab : AllocaId → BitVec 64) (a rem limit : Nat) :
    PisStackSpilled ab a rem limit ⊢ |==> PisStackInit ab a := by
  unfold PisStackSpilled PisStackInit
  have bupd_both : ∀ {P1 Q1 P2 Q2 : SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := fun h1 h2 =>
    Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (bupd_frame_r _ _)
        (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
  exact bupd_both (ptsToU64_bupd_uninit _ _)
    (bupd_both (bupd_intro _)
      (bupd_both (ptsToU32_bupd_uninit _ _)
        (bupd_both (ptsToU64_bupd_uninit _ _) (bupd_intro _))))

/-- Step an indirect `Op.callInd` targeting `wrapAddr` (`qsortWrapV4Spec`) inside Tier-0 `MidProg`. -/
private theorem pis_step_wrap_call {α : Type} {E : QsortElem α}
    {entry esPtr wrapAddr cmpAddr : BitVec 64} {cmpRes : SepProp} {cur0 cur : List α}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {i j : Nat}
    (hPerm : cur.Perm cur0) (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hTgt : (envGet env target).as64 = wrapAddr)
    (hArgs : envGetList env argVars =
      [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
       .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
       .int .w64 cmpAddr])
    (hPre : P ⊢ (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F))
    (hCont : ∀ ret : BitVec 64,
      (ret.truncate 32).slt 0#32 = E.lt (cur[i]'hi) (cur[j]'hj) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased pisProg
          (pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0) cfg onExit)
          .erased (pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0) cfg ab onExit
          rest (.int .w64 ret :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased pisProg
      (pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0) cfg onExit)
      .erased (pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0) cfg ab onExit
      (.callInd target 1 argVars :: rest) env k := by
  let ext := pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0
  let A := progArch arm64V4Arch .erased pisProg ext cfg onExit
  change A.logic.Entails P (wpOps A .erased ext cfg ab onExit (.callInd target 1 argVars :: rest) env k)
  refine ProofLib.V4.Tactics.wpOps_callInd_erased_rule_args (A := A) (envCtx := ext)
    (cfg := cfg) (ab := ab) (onExit := onExit)
    (tgt := wrapAddr)
    (argVals := [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
                 .int .w64 cmpAddr])
    (spec := qsortWrapV4Spec E esPtr cmpAddr .full cmpRes cur i j) (F := F)
    hTgt hArgs ⟨rfl, rfl, cur, i, j, hPerm, rfl⟩ ?_ ?_
  · change P ⊢ (qsortWrapV4Spec E esPtr cmpAddr .full cmpRes cur i j).pre _ ∗ F
    refine Entails.trans hPre ?_
    dsimp only [qsortWrapV4Spec]
    have hG : [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
               Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
               Val.int .w64 cmpAddr] =
              [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
               Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
               Val.int .w64 cmpAddr] ∧
              i < cur.length ∧ j < cur.length ∧
              esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := ⟨rfl, hi, hj, hbnd⟩
    refine Entails.trans (pure_sepConj_intro_left hG (Entails.refl _)) ?_
    sep_perm
  · intro rets
    change ((qsortWrapV4Spec E esPtr cmpAddr .full cmpRes cur i j).post _ rets ∗ F) ⊢ _
    dsimp only [qsortWrapV4Spec]
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun ret => ?_
    refine Entails.trans (Q := ⌜rets = [.int .w64 ret] ∧
        ∀ (hi' : i < cur.length) (hj' : j < cur.length),
          (ret.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hRets, hSlt⟩ => ?_
    subst hRets
    exact hCont ret (hSlt hi hj)

/-! ## 3. Shared Exit Block (B41) & Byte-Swap Loop Helpers (B17, B23, B38) -/

/-- `MidBlockCtx` abbreviation for `partialInsertionSort_l1`. -/
private abbrev pisCtx {α : Type} (E : QsortElem α)
    (entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac) (cmpRes : SepProp)
    (cur0 : List α) (a b : Nat) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop) :
    MidBlockCtx arm64V4Arch .erased where
  prog := pisProg
  ext := pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0
  cfg := { tlsBase := 0#64 }
  onExit := onExit
  fn := partialInsertionSort_l1
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic partialInsertionSort_l1.allocas ab ∗
      (partialInsertionSortV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b).post
        [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 b), .int .w64 ctxPtr] rets)

/-- Shared return block B41 (`Term.ret [r0]`) from `PisStackInit`. -/
private theorem pis_blk41_init {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 cur : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ret : BitVec 64}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hSp : SlicePerm cur0 cur a b)
    (hRet : (ret.truncate 32 = 1#32 ∧ SortedRange E cur a b) ∨ ret.truncate 32 = 0#32) :
    (PisStackInit ab a ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk
        41 [.int .w64 ret] := by
  prog_steps_block
  have hRec := pisStackInit_reclaim ab a
  refine Entails.trans (Q := (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ PisStackInit ab a) ∗
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx))
    (by refine Entails.trans (pure_sepConj_intro_left hAb (Entails.refl _)) ?_; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hRec) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  refine sepConj_mono_right _ ?_
  dsimp only [partialInsertionSortV4Spec]
  refine Entails.trans ?_ (sepExists_intro _ ret)
  refine Entails.trans ?_ (sepExists_intro _ cur)
  exact pure_sepConj_intro_left ⟨rfl, hSp, hRet⟩ (Entails.refl _)

/-- Shared return block B41 from `PisStackSpilled`. -/
private theorem pis_blk41_spilled {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 cur : List α} {a b rem limit : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ret : BitVec 64}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hSp : SlicePerm cur0 cur a b)
    (hRet : (ret.truncate 32 = 1#32 ∧ SortedRange E cur a b) ∨ ret.truncate 32 = 0#32) :
    (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk
        41 [.int .w64 ret] := by
  prog_steps_block
  refine Entails.trans (sepConj_mono_left _ (pisStackSpilled_to_init ab a rem limit)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
  have hRec := pisStackInit_reclaim ab a
  refine Entails.trans (Q := (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ PisStackInit ab a) ∗
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx))
    (by refine Entails.trans (pure_sepConj_intro_left hAb (Entails.refl _)) ?_; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hRec) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  refine sepConj_mono_right _ ?_
  dsimp only [partialInsertionSortV4Spec]
  refine Entails.trans ?_ (sepExists_intro _ ret)
  refine Entails.trans ?_ (sepExists_intro _ cur)
  exact pure_sepConj_intro_left ⟨rfl, hSp, hRet⟩ (Entails.refl _)

/-- B17 indexed byte-swap loop: swaps `bs` at `p1 + k` with `cs` at `p2 + k`, then enters B18. -/
private theorem pis_blk17_swap {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v0 v1 v2 v4 v5 v6 p1 p2 v10 : BitVec 64}
    (bs cs : List (BitVec 8)) (k : Nat) (F : SepProp)
    (hLen : bs.length = cs.length) (hPos : 1 ≤ bs.length) (hSum : k + bs.length = E.elemSize)
    (hCont : (ptsTo (p1 + BitVec.ofNat 64 k) .full cs ∗
              ptsTo (p2 + BitVec.ofNat 64 k) .full bs ∗ F) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 18
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 v4, .int .w64 v5, .int .w64 v6, .int .w64 p1, .int .w64 p2, .int .w64 v10]) :
    (ptsTo (p1 + BitVec.ofNat 64 k) .full bs ∗
     ptsTo (p2 + BitVec.ofNat 64 k) .full cs ∗ F) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 17
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 v4, .int .w64 v5, .int .w64 v6, .int .w64 p1, .int .w64 (BitVec.ofNat 64 k),
         .int .w64 p2, .int .w64 v10] := by
  induction bs generalizing cs k F with
  | nil => simp at hPos
  | cons b0 bs' ih =>
    cases cs with
    | nil => simp at hLen
    | cons c0 cs' =>
      simp only [List.length_cons] at hLen hPos hSum
      have hElemLt := E.elemSize_lt
      have hLenBnd : bs'.length + 1 ≤ 2 ^ 64 := by omega
      have hLenBndC : cs'.length + 1 ≤ 2 ^ 64 := by omega
      rw [ptsTo_cons_full _ b0 bs' hLenBnd, ptsTo_cons_full _ c0 cs' hLenBndC]
      have hAdd1 : p1 + BitVec.ofNat 64 k + 1#64 = p1 + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, bv64_add_one]
      have hAdd2 : p2 + BitVec.ofNat 64 k + 1#64 = p2 + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, bv64_add_one]
      rw [hAdd1, hAdd2]
      prog_steps_block
      have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv64_add_one k
      have hEncC : Val.encodeLE MemW.w8 (Val.int W.w8 c0) = [c0] := rfl
      have hEncB : Val.encodeLE MemW.w8 (Val.int W.w8 b0) = [b0] := rfl
      rw [hK1, hEncC, hEncB]
      cases bs' with
      | nil =>
        cases cs' with
        | nil =>
          have hkEq : k + 1 = E.elemSize := by omega
          rw [hkEq, BitVec.sub_self, beq_self_eq_true, Bool.not_true, ite_eq_right (by decide)]
          refine Entails.trans ?_ hCont
          rw [ptsTo_nil, ptsTo_nil]; sep_perm
        | cons _ _ => simp at hLen
      | cons b1 bs'' =>
        have hSubNe : (BitVec.ofNat 64 E.elemSize - BitVec.ofNat 64 (k + 1) == 0#64) = false := by
          simp only [List.length_cons] at hSum
          rw [bv64_sub_ofNat_eq (by omega)]
          exact beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
        rw [hSubNe, Bool.not_false, ite_eq_left rfl]
        refine Entails.trans (Q := ptsTo (p1 + BitVec.ofNat 64 (k + 1)) .full (b1 :: bs'') ∗
            ptsTo (p2 + BitVec.ofNat 64 (k + 1)) .full cs' ∗
            (ptsTo (p1 + BitVec.ofNat 64 k) .full [c0] ∗
             ptsTo (p2 + BitVec.ofNat 64 k) .full [b0] ∗ F)) (by sep_perm) ?_
        refine ih cs' (k + 1) _ (by simpa using hLen) (by simp)
          (by simp only [List.length_cons] at hSum ⊢; omega) ?_
        refine Entails.trans ?_ hCont
        rw [ptsTo_cons_full _ c0 cs' hLenBndC, ptsTo_cons_full _ b0 (b1 :: bs'') hLenBnd,
          hAdd1, hAdd2]
        sep_perm

/-- B23 post-increment byte-swap loop (left-sift): swaps `bs` at `q1` with `cs` at `q2`, then enters B24. -/
private theorem pis_blk23_swap {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 : BitVec 64}
    (bs cs : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp)
    (hLen : bs.length = cs.length) (hPos : 1 ≤ bs.length) (hLt : bs.length < 2 ^ 64)
    (hCont : (ptsTo q1 .full cs ∗ ptsTo q2 .full bs ∗ F) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 24
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
         .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8, .int .w64 v10, .int .w64 v11]) :
    (ptsTo q1 .full bs ∗ ptsTo q2 .full cs ∗ F) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 23
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
         .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8, .int .w64 q1,
         .int .w64 v10, .int .w64 v11, .int .w64 q2, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  induction bs generalizing cs q1 q2 F with
  | nil => simp at hPos
  | cons b0 bs' ih =>
    cases cs with
    | nil => simp at hLen
    | cons c0 cs' =>
      simp only [List.length_cons] at hLen hPos hLt ⊢
      have hLenBnd : bs'.length + 1 ≤ 2 ^ 64 := by omega
      have hLenBndC : cs'.length + 1 ≤ 2 ^ 64 := by omega
      rw [ptsTo_cons_full _ b0 bs' hLenBnd, ptsTo_cons_full _ c0 cs' hLenBndC]
      prog_steps_block
      have hSub1 : BitVec.ofNat 64 (bs'.length + 1) - 1#64 = BitVec.ofNat 64 bs'.length :=
        bv64_sub_one (by omega)
      have hEncC : Val.encodeLE MemW.w8 (Val.int W.w8 c0) = [c0] := rfl
      have hEncB : Val.encodeLE MemW.w8 (Val.int W.w8 b0) = [b0] := rfl
      rw [hSub1, hEncC, hEncB]
      cases bs' with
      | nil =>
        cases cs' with
        | nil =>
          simp only [List.length_nil]
          rw [ite_eq_right (by decide)]
          refine Entails.trans ?_ hCont
          rw [ptsTo_nil, ptsTo_nil]; sep_perm
        | cons _ _ => simp at hLen
      | cons b1 bs'' =>
        have hNe : (BitVec.ofNat 64 (b1 :: bs'').length == 0#64) = false := by
          simp only [List.length_cons] at hLt ⊢
          exact beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
        rw [hNe, Bool.not_false, ite_eq_left rfl]
        refine Entails.trans (Q := ptsTo (q1 + 1#64) .full (b1 :: bs'') ∗
            ptsTo (q2 + 1#64) .full cs' ∗
            (ptsTo q1 .full [c0] ∗ ptsTo q2 .full [b0] ∗ F)) (by sep_perm) ?_
        refine ih cs' (q1 + 1#64) (q2 + 1#64) _ (by simpa using hLen) (by simp)
          (by simp only [List.length_cons] at hLt ⊢; omega) ?_
        refine Entails.trans ?_ hCont
        rw [ptsTo_cons_full _ c0 cs' hLenBndC, ptsTo_cons_full _ b0 (b1 :: bs'') hLenBnd]
        sep_perm

/-- B38 post-increment byte-swap loop (right-sift): swaps `bs` at `q1` with `cs` at `q2`, then enters B39. -/
private theorem pis_blk38_swap {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 : BitVec 64}
    (bs cs : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp)
    (hLen : bs.length = cs.length) (hPos : 1 ≤ bs.length) (hLt : bs.length < 2 ^ 64)
    (hCont : (ptsTo q1 .full cs ∗ ptsTo q2 .full bs ∗ F) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 39
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
         .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8, .int .w64 v10]) :
    (ptsTo q1 .full bs ∗ ptsTo q2 .full cs ∗ F) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 38
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
         .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8, .int .w64 q1,
         .int .w64 v10, .int .w64 q2, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  induction bs generalizing cs q1 q2 F with
  | nil => simp at hPos
  | cons b0 bs' ih =>
    cases cs with
    | nil => simp at hLen
    | cons c0 cs' =>
      simp only [List.length_cons] at hLen hPos hLt ⊢
      have hLenBnd : bs'.length + 1 ≤ 2 ^ 64 := by omega
      have hLenBndC : cs'.length + 1 ≤ 2 ^ 64 := by omega
      rw [ptsTo_cons_full _ b0 bs' hLenBnd, ptsTo_cons_full _ c0 cs' hLenBndC]
      prog_steps_block
      have hSub1 : BitVec.ofNat 64 (bs'.length + 1) - 1#64 = BitVec.ofNat 64 bs'.length :=
        bv64_sub_one (by omega)
      have hEncC : Val.encodeLE MemW.w8 (Val.int W.w8 c0) = [c0] := rfl
      have hEncB : Val.encodeLE MemW.w8 (Val.int W.w8 b0) = [b0] := rfl
      rw [hSub1, hEncC, hEncB]
      cases bs' with
      | nil =>
        cases cs' with
        | nil =>
          simp only [List.length_nil]
          rw [ite_eq_right (by decide)]
          refine Entails.trans ?_ hCont
          rw [ptsTo_nil, ptsTo_nil]; sep_perm
        | cons _ _ => simp at hLen
      | cons b1 bs'' =>
        have hNe : (BitVec.ofNat 64 (b1 :: bs'').length == 0#64) = false := by
          simp only [List.length_cons] at hLt ⊢
          exact beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
        rw [hNe, Bool.not_false, ite_eq_left rfl]
        refine Entails.trans (Q := ptsTo (q1 + 1#64) .full (b1 :: bs'') ∗
            ptsTo (q2 + 1#64) .full cs' ∗
            (ptsTo q1 .full [c0] ∗ ptsTo q2 .full [b0] ∗ F)) (by sep_perm) ?_
        refine ih cs' (q1 + 1#64) (q2 + 1#64) _ (by simpa using hLen) (by simp)
          (by simp only [List.length_cons] at hLt ⊢; omega) ?_
        refine Entails.trans ?_ hCont
        rw [ptsTo_cons_full _ c0 cs' hLenBndC, ptsTo_cons_full _ b0 (b1 :: bs'') hLenBnd]
        sep_perm

/-! ## 4. Fast Scan (`b - a < 50`, B1..B6), Left-Sift (B21..B25), & Right-Sift (B31..B39) -/

/-- B6: computes `cset w0, eq` (`curIdx == b`) and returns via B41. -/
private theorem pis_blk6_ok {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b curIdx : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hbLt : b < 2 ^ 64) (hCurLt : curIdx < 2 ^ 64)
    (hSortedIfEq : curIdx = b → SortedRange E cur0 a b) :
    (PisStackInit ab a ∗ ptsTo esPtr .full (E.rowsBytes cur0) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 6
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 (BitVec.ofNat 64 curIdx)] := by
  prog_steps_block
  by_cases heq : curIdx = b
  · subst heq
    have hSub : BitVec.ofNat 64 curIdx - BitVec.ofNat 64 curIdx = 0#64 := BitVec.sub_self _
    rw [hSub]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact pis_blk41_init hAb (SlicePerm.refl cur0 a curIdx) (Or.inl ⟨by decide, hSortedIfEq rfl⟩)
  · have hNe : (BitVec.ofNat 64 curIdx - BitVec.ofNat 64 b == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => heq ?_
      have hEqBv : BitVec.ofNat 64 curIdx = BitVec.ofNat 64 b := by bv_omega
      have ht := congrArg BitVec.toNat hEqBv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCurLt, Nat.mod_eq_of_lt hbLt] at ht
      exact ht
    rw [hNe]
    simp only [Bool.not_false, ↓reduceIte]
    exact pis_blk41_init hAb (SlicePerm.refl cur0 a b) (Or.inr (by decide))

/-- B3..B5 fast-scan loop (`b - a < 50`, `a + 1 ≤ i < b`): scans adjacent pairs, returns 1 iff sorted. -/
private theorem pis_blk3_fast_scan {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hbLe : b ≤ cur0.length) (hLenLt : cur0.length < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64) :
    ∀ (d i : Nat), b - i = d → a + 1 ≤ i → i < b → SortedRange E cur0 a i →
      (PisStackInit ab a ∗ ptsTo esPtr .full (E.rowsBytes cur0) ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
        (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 3
          [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr,
           .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 i),
           .int .w64 wrapAddr,
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (i - 1))),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i))] := by
  intro d
  induction d with
  | zero => intro i hd _ hib _; omega
  | succ d ih =>
    intro i hd hai hib hSorted
    have hiLt : i < cur0.length := by omega
    have him1Lt : i - 1 < cur0.length := by omega
    prog_steps_block
    refine pis_step_wrap_call (List.Perm.refl cur0) hiLt him1Lt hBnd
      (by rfl) (by simp only [envGetList, envGet, List.map, List.getD_cons_zero,
        List.getD_cons_succ])
      (by sep_perm) fun ret hSlt => ?_
    prog_steps_block
    rw [bv64_sign_bit_ne_zero_iff, hSlt]
    cases hCmp : E.lt (cur0[i]'hiLt) (cur0[i - 1]'him1Lt)
    · -- `cur0[i - 1] ≤ cur0[i]`: extend `SortedRange`, enter B4
      rw [ite_eq_right (by decide)]
      have hSorted1 : SortedRange E cur0 a (i + 1) :=
        sortedRange_extend_right hai hiLt hSorted (E.lt_false_imp_ge hCmp)
      prog_steps_block
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := bv64_add_one i
      have hpCur : esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * (i + 1)) := bv64_elem_ptr_add_step esPtr E.elemSize i
      have hpPrev : esPtr + BitVec.ofNat 64 (E.elemSize * (i - 1)) + BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * i) := by
        have hEq := bv64_elem_ptr_add_step esPtr E.elemSize (i - 1)
        rwa [Nat.sub_add_cancel (by omega)] at hEq
      rw [hi1, hpCur, hpPrev]
      by_cases hNext : i + 1 = b
      · subst hNext
        rw [BitVec.sub_self, beq_self_eq_true, Bool.not_true, ite_eq_right (by decide)]
        prog_steps_block
        refine Entails.trans (by sep_perm)
          (pis_blk6_ok hAb (by omega) (by omega) (fun _ => hSorted1))
      · have hSubNe : (BitVec.ofNat 64 b - BitVec.ofNat 64 (i + 1) == 0#64) = false := by
          rw [bv64_sub_ofNat_eq (by omega)]
          exact beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
        rw [hSubNe, Bool.not_false, ite_eq_left rfl]
        have hStep := ih (i + 1) (by omega) (by omega) (by omega) hSorted1
        simp only [Nat.add_sub_cancel] at hStep
        exact Entails.trans (by sep_perm) hStep
    · -- `cur0[i] < cur0[i - 1]`: inversion found, exit via B6 returning 0
      rw [ite_eq_left rfl]
      refine Entails.trans (by sep_perm)
        (pis_blk6_ok hAb (by omega) (by omega) (fun heq => by omega))

/-- B21..B25 left-sift loop: sifts `cur[pos]` left into `[a, pos]`, exiting to B31 with `SortedRange E cur' a (curIdx + 1)`. -/
private theorem pis_blk21_sift_left {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b curIdx rem limit : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hbLe : b ≤ cur0.length) (hLenLt : cur0.length < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (hCurB : curIdx < b)
    (hCont31 : ∀ (cur' : List α),
      SlicePerm cur0 cur' a b → SortedRange E cur' a (curIdx + 1) →
      (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 31
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * curIdx))]) :
    ∀ (d pos : Nat) (cur : List α),
      pos - a = d → a < pos → pos < curIdx →
      SlicePerm cur0 cur a b → SiftLeftInv E cur a pos (curIdx + 1) →
      (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 21
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1))),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * pos)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * curIdx)),
         .int .w64 (BitVec.ofNat 64 pos)] := by
  intro d
  induction d with
  | zero => intro pos _ hd hap _ _ _; omega
  | succ d ih =>
    intro pos cur hd hap hposCur hSp hSift
    have hLenEq : cur.length = cur0.length := hSp.1.length_eq
    have hposLt : pos < cur.length := by omega
    have hpm1Lt : pos - 1 < cur.length := by omega
    have hBndCur : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hLenEq]; exact hBnd
    prog_steps_block
    have hMul0 : BitVec.ofNat 64 pos * BitVec.ofNat 64 E.elemSize =
        BitVec.ofNat 64 (E.elemSize * pos) := bv64_mul_ofNat_comm E.elemSize pos
    have hSub1 : BitVec.ofNat 64 pos - 1#64 = BitVec.ofNat 64 (pos - 1) := bv64_sub_one (by omega)
    have hMul1 : BitVec.ofNat 64 (pos - 1) * BitVec.ofNat 64 E.elemSize =
        BitVec.ofNat 64 (E.elemSize * (pos - 1)) := bv64_mul_ofNat_comm E.elemSize (pos - 1)
    refine pis_step_wrap_call hSp.1 hposLt hpm1Lt hBndCur
      (by rfl)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
            hMul0, hSub1, hMul1])
      (by sep_perm) fun ret hSlt => ?_
    prog_steps_block
    rw [bv64_sign_bit_eq_zero_iff, hSlt]
    cases hCmp : E.lt (cur[pos]'hposLt) (cur[pos - 1]'hpm1Lt)
    · -- `cur[pos - 1] ≤ cur[pos]`: sift finished, jump to B31
      rw [Bool.not_false, ite_eq_left rfl]
      have hSorted := hSift.finish (by omega) (by omega) (by omega)
        (Or.inr (E.lt_false_imp_ge hCmp))
      exact Entails.trans (by sep_perm) (hCont31 cur hSp hSorted)
    · -- `cur[pos] < cur[pos - 1]`: swap `pos - 1` and `pos` via B22 → B23 → B24
      rw [Bool.not_true, ite_eq_right (by decide)]
      rw [hSub1]
      prog_steps_block
      have hElemPos := E.elemSize_pos
      have hElemLt := E.elemSize_lt
      let pm1 := pos - 1
      have hpm1Add : pm1 + 1 = pos := by omega
      have hSplit := rowsBytes_split_adj E esPtr cur (i := pm1) (by omega) (by omega)
      let curNext := listSwap cur pm1 (pm1 + 1)
      have hCurNextEq : curNext = listSwap cur (pos - 1) pos := by simp only [curNext, pm1, hpm1Add]
      let elemPos := cur[pm1 + 1]'(by omega)
      let elemPrev := cur[pm1]'hpm1Lt
      let rest := PisStackSpilled ab a rem limit ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
      let wand := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * pm1)) .full (E.toBytes elemPos) ∗
        ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (pm1 + 1))) .full (E.toBytes elemPrev) -∗
        ptsTo esPtr .full (E.rowsBytes curNext)
      have hSwapCall := pis_blk23_swap (E := E) (entry := entry) (esPtr := esPtr)
        (ctxPtr := ctxPtr) (wrapAddr := wrapAddr) (cmpAddr := cmpAddr) (dqCtx := dqCtx)
        (cmpRes := cmpRes) (cur0 := cur0) (a := a) (b := b) (ab := ab) (onExit := onExit)
        (v0 := BitVec.ofNat 64 b) (v1 := cmpAddr) (v2 := esPtr)
        (v3 := BitVec.ofNat 64 E.elemSize) (v4 := BitVec.ofNat 64 curIdx)
        (v5 := wrapAddr) (v6 := ab 0 + 32#64)
        (v7 := esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1)))
        (v8 := esPtr + BitVec.ofNat 64 (E.elemSize * pos))
        (v10 := esPtr + BitVec.ofNat 64 (E.elemSize * curIdx))
        (v11 := BitVec.ofNat 64 (pos - 1))
        (E.toBytes elemPos) (E.toBytes elemPrev)
        (esPtr + BitVec.ofNat 64 (E.elemSize * pos))
        (esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1)))
        (wand ∗ rest) (by rw [E.toBytes_len, E.toBytes_len]) (by rw [E.toBytes_len]; omega)
        (by rw [E.toBytes_len]; omega) ?_
      · rw [E.toBytes_len] at hSwapCall
        refine Entails.trans ?_ hSwapCall
        have hAddrPos : esPtr + BitVec.ofNat 64 (E.elemSize * (pm1 + 1)) =
            esPtr + BitVec.ofNat 64 (E.elemSize * pos) := by rw [hpm1Add]
        refine Entails.trans (sepConj_mono_left _ hSplit) ?_
        refine Entails.trans (Q := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (pm1 + 1))) .full (E.toBytes elemPos) ∗
            ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * pm1)) .full (E.toBytes elemPrev) ∗ (wand ∗ rest))
          (by dsimp only [elemPos, elemPrev, wand, curNext, rest]; sep_perm) ?_
        rw [hAddrPos]; dsimp only [pm1]; exact Entails.refl _
      · -- Reassemble `ptsTo esPtr .full (E.rowsBytes curNext)` at B24
        have hReasm : (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * pos)) .full (E.toBytes elemPrev) ∗
            ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1))) .full (E.toBytes elemPos) ∗
            (wand ∗ rest)) ⊢
            (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes curNext) ∗ cmpRes ∗
             QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) := by
          have hAddrPos : esPtr + BitVec.ofNat 64 (E.elemSize * (pm1 + 1)) =
              esPtr + BitVec.ofNat 64 (E.elemSize * pos) := by rw [hpm1Add]
          refine Entails.trans (Q := (wand ∗
              (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * pm1)) .full (E.toBytes elemPos) ∗
               ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (pm1 + 1))) .full (E.toBytes elemPrev))) ∗ rest)
            (by rw [hAddrPos]; dsimp only [pm1]; sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
          dsimp only [rest]; sep_perm
        refine Entails.trans hReasm ?_
        rw [hCurNextEq]
        have hSpNext : SlicePerm cur0 (listSwap cur (pos - 1) pos) a b :=
          hSp.trans (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) (by omega))
        have hSiftNext : SiftLeftInv E (listSwap cur (pos - 1) pos) a (pos - 1) (curIdx + 1) :=
          hSift.step hap (by omega) (by omega) (E.lt_imp_le hCmp)
        unfold PisStackSpilled
        prog_steps_block
        rw [bv64_add_neg_eq_sub, bv64_add_neg_eq_sub,
          bv64_ofNat_ule_iff (by omega) (by omega), decide_eq_true (by omega), Bool.true_and,
          bv64_sub_ofNat_eq (by omega)]
        by_cases hMore : a < pos - 1
        · have hNe0 : (BitVec.ofNat 64 (pos - 1 - a) == 0#64) = false :=
            beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
          rw [hNe0, Bool.not_false, ite_eq_left rfl]
          have hpPrev' : esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1)) - BitVec.ofNat 64 E.elemSize =
              esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1 - 1)) :=
            bv64_elem_ptr_sub_step esPtr E.elemSize (pos - 1) (by omega)
          have hpPos' : esPtr + BitVec.ofNat 64 (E.elemSize * pos) - BitVec.ofNat 64 E.elemSize =
              esPtr + BitVec.ofNat 64 (E.elemSize * (pos - 1)) :=
            bv64_elem_ptr_sub_step esPtr E.elemSize pos (by omega)
          rw [hpPrev', hpPos']
          refine Entails.trans (Q := PisStackSpilled ab a rem limit ∗
              ptsTo esPtr .full (E.rowsBytes (listSwap cur (pos - 1) pos)) ∗
              cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
            (by unfold PisStackSpilled; sep_perm) ?_
          exact ih (pos - 1) (listSwap cur (pos - 1) pos) (by omega) hMore (by omega) hSpNext hSiftNext
        · have hEqA : pos - 1 = a := by omega
          have hSub0 : pos - 1 - a = 0 := by omega
          rw [hSub0]
          rw [ite_eq_right (by decide)]
          prog_steps_block
          have hSorted := hSiftNext.finish (by omega) (by omega)
            (by simp only [listSwap_length]; omega) (Or.inl hEqA)
          refine Entails.trans (Q := PisStackSpilled ab a rem limit ∗
              ptsTo esPtr .full (E.rowsBytes (listSwap cur (pos - 1) pos)) ∗
              cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
            (by unfold PisStackSpilled; sep_perm) ?_
          exact hCont31 (listSwap cur (pos - 1) pos) hSpNext hSorted

/-- B35..B39 + B34 right-sift loop: swaps adjacent inversions in `[curIdx, b)`, preserving `SlicePerm cur' cur'' curIdx b` and exiting to B8. -/
private theorem pis_blk35_sift_right {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b curIdx rem limit : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hbLe : b ≤ cur0.length) (hLenLt : cur0.length < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (haCur : a ≤ curIdx)
    (hCont8 : ∀ (cur'' : List α),
      SlicePerm cur0 cur'' a b → SortedRange E cur'' a curIdx →
      (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur'') ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 8
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64)]) :
    ∀ (d j : Nat) (cur : List α),
      b - (j + 1) = d → curIdx ≤ j → j + 1 < b →
      SlicePerm cur0 cur a b → SortedRange E cur a curIdx →
      (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 35
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 j),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1))),
         .int .w64 (BitVec.ofNat 64 (j + 1)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j))] := by
  intro d
  induction d with
  | zero => intro j _ hd _ hjb _ _; omega
  | succ d ih =>
    intro j cur hd hcj hjb hSp hSorted
    have hLenEq : cur.length = cur0.length := hSp.1.length_eq
    have hj1Lt : j + 1 < cur.length := by omega
    have hjLt : j < cur.length := by omega
    have hBndCur : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hLenEq]; exact hBnd
    prog_steps_block
    have hMul1 : BitVec.ofNat 64 (j + 1) * BitVec.ofNat 64 E.elemSize =
        BitVec.ofNat 64 (E.elemSize * (j + 1)) := bv64_mul_ofNat_comm E.elemSize (j + 1)
    have hMul0 : BitVec.ofNat 64 j * BitVec.ofNat 64 E.elemSize =
        BitVec.ofNat 64 (E.elemSize * j) := bv64_mul_ofNat_comm E.elemSize j
    refine pis_step_wrap_call hSp.1 hj1Lt hjLt hBndCur
      (by rfl)
      (by simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ,
            hMul1, hMul0])
      (by sep_perm) fun ret hSlt => ?_
    prog_steps_block
    rw [bv64_sign_bit_eq_zero_iff, hSlt]
    cases hCmp : E.lt (cur[j + 1]'hj1Lt) (cur[j]'hjLt)
    · -- `cur[j] ≤ cur[j + 1]`: right-sift done, jump to B8
      rw [Bool.not_false, ite_eq_left rfl]
      exact Entails.trans (by sep_perm) (hCont8 cur hSp hSorted)
    · -- `cur[j + 1] < cur[j]`: B36 (`elemSize ≠ 0`) → B37 → B38 → B39 → B34
      rw [Bool.not_true, ite_eq_right (by decide)]
      prog_steps_block
      have hElemPos := E.elemSize_pos
      have hElemLt := E.elemSize_lt
      have hNe0 : (BitVec.ofNat 64 E.elemSize == 0#64) = false :=
        beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero hElemPos hElemLt)
      rw [hNe0, ite_eq_right (by decide)]
      prog_steps_block
      have hSplit := rowsBytes_split_adj E esPtr cur (i := j) hj1Lt (by omega)
      let curNext := listSwap cur j (j + 1)
      let rest := PisStackSpilled ab a rem limit ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
      let wand := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) .full (E.toBytes (cur[j + 1]'hj1Lt)) ∗
        ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1))) .full (E.toBytes (cur[j]'hjLt)) -∗
        ptsTo esPtr .full (E.rowsBytes curNext)
      have hSwapCall := pis_blk38_swap (E := E) (entry := entry) (esPtr := esPtr)
        (ctxPtr := ctxPtr) (wrapAddr := wrapAddr) (cmpAddr := cmpAddr) (dqCtx := dqCtx)
        (cmpRes := cmpRes) (cur0 := cur0) (a := a) (b := b) (ab := ab) (onExit := onExit)
        (v0 := BitVec.ofNat 64 b) (v1 := cmpAddr) (v2 := esPtr)
        (v3 := BitVec.ofNat 64 E.elemSize) (v4 := BitVec.ofNat 64 curIdx)
        (v5 := wrapAddr) (v6 := ab 0 + 32#64) (v7 := BitVec.ofNat 64 (j + 1))
        (v8 := esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1)))
        (v10 := esPtr + BitVec.ofNat 64 (E.elemSize * j))
        (E.toBytes (cur[j + 1]'hj1Lt)) (E.toBytes (cur[j]'hjLt))
        (esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1)))
        (esPtr + BitVec.ofNat 64 (E.elemSize * j))
        (wand ∗ rest) (by rw [E.toBytes_len, E.toBytes_len]) (by rw [E.toBytes_len]; omega)
        (by rw [E.toBytes_len]; omega) ?_
      · rw [E.toBytes_len] at hSwapCall
        refine Entails.trans ?_ hSwapCall
        refine Entails.trans (sepConj_mono_left _ hSplit) ?_
        dsimp only [rest, wand]; sep_perm
      · have hReasm : (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1))) .full (E.toBytes (cur[j]'hjLt)) ∗
            ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) .full (E.toBytes (cur[j + 1]'hj1Lt)) ∗
            (wand ∗ rest)) ⊢
            (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes curNext) ∗ cmpRes ∗
             QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) := by
          refine Entails.trans (Q := (wand ∗
              (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) .full (E.toBytes (cur[j + 1]'hj1Lt)) ∗
               ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1))) .full (E.toBytes (cur[j]'hjLt)))) ∗ rest)
            (by dsimp only [rest]; sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
          dsimp only [rest]; sep_perm
        refine Entails.trans hReasm ?_
        have hSpLocal : SlicePerm cur curNext curIdx b :=
          SlicePerm.of_listSwap hcj (by omega) (by omega) hjb (by omega)
        have hSpNext : SlicePerm cur0 curNext a b :=
          hSp.trans (hSpLocal.widen haCur (Nat.le_refl _))
        have hSortedNext : SortedRange E curNext a curIdx :=
          sortedRange_of_slicePerm_right hSpLocal hSorted
        prog_steps_block
        prog_steps_block
        have hj2 : BitVec.ofNat 64 (j + 1) + 1#64 = BitVec.ofNat 64 (j + 2) := bv64_add_one (j + 1)
        have hpNext' : esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1)) + BitVec.ofNat 64 E.elemSize =
            esPtr + BitVec.ofNat 64 (E.elemSize * (j + 2)) := bv64_elem_ptr_add_step esPtr E.elemSize (j + 1)
        have hpJ' : esPtr + BitVec.ofNat 64 (E.elemSize * j) + BitVec.ofNat 64 E.elemSize =
            esPtr + BitVec.ofNat 64 (E.elemSize * (j + 1)) := bv64_elem_ptr_add_step esPtr E.elemSize j
        rw [hj2, hpNext', hpJ']
        by_cases hEnd : j + 2 = b
        · subst hEnd
          rw [BitVec.sub_self, beq_self_eq_true, ite_eq_left rfl]
          exact hCont8 curNext hSpNext hSortedNext
        · have hNe : (BitVec.ofNat 64 (j + 2) - BitVec.ofNat 64 b == 0#64) = false :=
            bv64_sub_ne_zero_of_ne hEnd (by omega) (by omega)
          rw [hNe, ite_eq_right (by decide)]
          exact ih (j + 1) curNext (by omega) (by omega) (by omega) hSpNext hSortedNext

/-- B31..B33 entry to right-sift, exiting to B8. -/
private theorem pis_blk31_ok {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 cur : List α} {a b curIdx rem limit : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hbLe : b ≤ cur0.length) (hLenLt : cur0.length < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (haCur : a ≤ curIdx) (hCurB : curIdx < b) (hRemLt : rem < 2 ^ 64)
    (hSp : SlicePerm cur0 cur a b) (hSorted : SortedRange E cur a (curIdx + 1))
    (hCont8 : ∀ (cur'' : List α),
      SlicePerm cur0 cur'' a b → SortedRange E cur'' a curIdx →
      (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur'') ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 8
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64)]) :
    (PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 31
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * curIdx))] := by
  have hSortedShrunk : SortedRange E cur a curIdx := sortedRange_shrink_right (by omega) hSorted
  unfold PisStackSpilled
  prog_steps_block
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_ule_iff (by decide) hRemLt]
  by_cases hRem2 : rem < 2
  · rw [decide_eq_false (by omega), Bool.not_false, ite_eq_left rfl]
    refine Entails.trans (Q := PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗
        cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
      (by unfold PisStackSpilled; sep_perm) (hCont8 cur hSp hSortedShrunk)
  · rw [decide_eq_true (by omega), Bool.not_true, ite_eq_right (by decide)]
    prog_steps_block
    have hCur1 : BitVec.ofNat 64 curIdx + 1#64 = BitVec.ofNat 64 (curIdx + 1) := bv64_add_one curIdx
    rw [hCur1, bv64_ofNat_ule_iff (by omega) (by omega)]
    by_cases hEnd : b ≤ curIdx + 1
    · rw [decide_eq_true hEnd, ite_eq_left rfl]
      refine Entails.trans (Q := PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗
          cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
        (by unfold PisStackSpilled; sep_perm) (hCont8 cur hSp hSortedShrunk)
    · rw [decide_eq_false hEnd, ite_eq_right (by decide)]
      prog_steps_block
      rw [bv64_mul_ofNat]
      refine Entails.trans (Q := PisStackSpilled ab a rem limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗
          cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
        (by unfold PisStackSpilled; sep_perm) ?_
      exact pis_blk35_sift_right hbLe hLenLt hBnd haCur hCont8
        (b - (curIdx + 1)) curIdx cur rfl (Nat.le_refl _) (by omega) hSp hSortedShrunk

/-! ## 5. General Scan (B11..B13), 5-Inversion Outer Loop (B7..B20), & Entry (B0) -/

/-- Unified stack state at B9..B14 (unspilled on initial entry from B7, spilled on loop-back from B8). -/
private def PisStackOpt (ab : AllocaId → BitVec 64) (a : Nat)
    (spilled : Option (Nat × Nat)) : SepProp :=
  match spilled with
  | none => PisStackInit ab a
  | some (rem, lim) => PisStackSpilled ab a rem lim

private theorem pis_blk41_opt {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 cur : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spilled : Option (Nat × Nat)} {ret : BitVec 64}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hSp : SlicePerm cur0 cur a b)
    (hRet : (ret.truncate 32 = 1#32 ∧ SortedRange E cur a b) ∨ ret.truncate 32 = 0#32) :
    (PisStackOpt ab a spilled ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk
        41 [.int .w64 ret] := by
  cases spilled with
  | none => exact pis_blk41_init hAb hSp hRet
  | some p => exact pis_blk41_spilled hAb hSp hRet

/-- B11..B13 general inversion scan: advances `curIdx` until either an inversion is found (B14)
    or `curIdx = b` (B40 → B41 returning `1`). -/
private theorem pis_blk11_scan {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 cur : List α} {a b limit : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spilled : Option (Nat × Nat)}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hbLe : b ≤ cur0.length) (hLenLt : cur0.length < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (hSp : SlicePerm cur0 cur a b)
    (hCont14 : ∀ (curIdx : Nat) (_haCi : a + 1 ≤ curIdx) (_hCiB : curIdx < b),
      SortedRange E cur a curIdx →
      E.le (cur[curIdx]'(by have := hSp.1.length_eq; omega))
           (cur[curIdx - 1]'(by have := hSp.1.length_eq; omega)) →
      (PisStackOpt ab a spilled ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 14
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 limit)]) :
    ∀ (d curIdx : Nat), b - curIdx = d → a + 1 ≤ curIdx → curIdx < b →
      SortedRange E cur a curIdx →
      (PisStackOpt ab a spilled ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 11
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 limit),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (curIdx - 1))),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * curIdx))] := by
  intro d
  induction d with
  | zero => intro curIdx hd _ hcb _; omega
  | succ d ih =>
    intro curIdx hd hai hcb hSorted
    have hLenEq : cur.length = cur0.length := hSp.1.length_eq
    have hiLt : curIdx < cur.length := by omega
    have him1Lt : curIdx - 1 < cur.length := by omega
    have hBndCur : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hLenEq]; exact hBnd
    prog_steps_block
    refine pis_step_wrap_call hSp.1 hiLt him1Lt hBndCur
      (by rfl) (by simp only [envGetList, envGet, List.map, List.getD_cons_zero,
        List.getD_cons_succ])
      (by sep_perm) fun ret hSlt => ?_
    prog_steps_block
    rw [bv64_sign_bit_ne_zero_iff, hSlt]
    cases hCmp : E.lt (cur[curIdx]'hiLt) (cur[curIdx - 1]'him1Lt)
    · -- `cur[curIdx - 1] ≤ cur[curIdx]`: extend sorted prefix, step B12
      rw [ite_eq_right (by decide)]
      have hSorted1 : SortedRange E cur a (curIdx + 1) :=
        sortedRange_extend_right hai hiLt hSorted (E.lt_false_imp_ge hCmp)
      prog_steps_block
      have hi1 : BitVec.ofNat 64 curIdx + 1#64 = BitVec.ofNat 64 (curIdx + 1) := bv64_add_one curIdx
      have hpCur : esPtr + BitVec.ofNat 64 (E.elemSize * curIdx) + BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * (curIdx + 1)) := bv64_elem_ptr_add_step esPtr E.elemSize curIdx
      have hpPrev : esPtr + BitVec.ofNat 64 (E.elemSize * (curIdx - 1)) + BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * curIdx) := by
        have hEq := bv64_elem_ptr_add_step esPtr E.elemSize (curIdx - 1)
        rwa [Nat.sub_add_cancel (by omega)] at hEq
      rw [hi1, hpCur, hpPrev]
      by_cases hNext : curIdx + 1 = b
      · subst hNext
        rw [BitVec.sub_self, beq_self_eq_true, Bool.not_true, ite_eq_right (by decide)]
        prog_steps_block
        prog_steps_block
        have h41 := pis_blk41_opt (E := E) (entry := entry) (esPtr := esPtr) (ctxPtr := ctxPtr)
          (wrapAddr := wrapAddr) (cmpAddr := cmpAddr) (dqCtx := dqCtx) (cmpRes := cmpRes)
          (cur0 := cur0) (cur := cur) (a := a) (b := curIdx + 1) (ab := ab) (onExit := onExit)
          (spilled := spilled) (ret := 1#64) hAb hSp (Or.inl ⟨by decide, hSorted1⟩)
        exact Entails.trans (by sep_perm) h41
      · have hSubNe : (BitVec.ofNat 64 b - BitVec.ofNat 64 (curIdx + 1) == 0#64) = false := by
          rw [bv64_sub_ofNat_eq (by omega)]
          exact beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
        rw [hSubNe, Bool.not_false, ite_eq_left rfl]
        have hStep := ih (curIdx + 1) (by omega) (by omega) (by omega) hSorted1
        simp only [Nat.add_sub_cancel] at hStep
        exact Entails.trans (by sep_perm) hStep
    · -- `cur[curIdx] < cur[curIdx - 1]`: inversion found, exit to B14
      rw [ite_eq_left rfl]
      exact Entails.trans (by sep_perm)
        (hCont14 curIdx hai hcb hSorted (E.lt_imp_le hCmp))

/-- B9 outer 5-inversion loop (`limit < 5`): scans for up to 5 inversions, sifting each left
    and right, returning `1` when `[a, b)` is sorted or `0` once `limit` reaches `5`. -/
private theorem pis_blk9_outer {α : Type} {E : QsortElem α}
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b : Nat} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hAb : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hbLe : b ≤ cur0.length) (hLenLt : cur0.length < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64) :
    ∀ (k limit curIdx : Nat) (cur : List α) (spilled : Option (Nat × Nat)),
      5 - limit = k → limit < 5 → a + 1 ≤ curIdx → curIdx ≤ b →
      SlicePerm cur0 cur a b → SortedRange E cur a curIdx →
      (PisStackOpt ab a spilled ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 9
        [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 curIdx),
         .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 limit)] := by
  intro k
  induction k with
  | zero => intro limit _ _ _ hK hLim _ _ _ _; omega
  | succ k ih =>
    intro limit curIdx cur spilled hK hLim haCur hCurB hSp hSorted
    have hLenEq : cur.length = cur0.length := hSp.1.length_eq
    -- Continuation at B14 when `curIdx < b` and `E.le cur[curIdx] cur[curIdx - 1]`
    have hBlk14Inv : ∀ (ci : Nat) (_haCi : a + 1 ≤ ci) (_hCiB : ci < b),
        SortedRange E cur a ci →
        E.le (cur[ci]'(by omega)) (cur[ci - 1]'(by omega)) →
        (PisStackOpt ab a spilled ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
        (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 14
          [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 ci),
           .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 limit)] := by
      intro ci haCi hCiB hSrtCi hLeCi
      prog_steps_block
      have hSubRem : BitVec.ofNat 64 b - BitVec.ofNat 64 ci = BitVec.ofNat 64 (b - ci) :=
        bv64_sub_ofNat_eq (by omega)
      have hSubNe : (BitVec.ofNat 64 (b - ci) == 0#64) = false :=
        beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero (by omega) (by omega))
      rw [hSubRem, hSubNe]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      -- Step B15: store `limit` (+16), `0#32` (+12), `b - ci` (+0), branch on `elemSize == 0`
      have hB15Body : (PisStackSpilled ab a (b - ci) limit ∗ ptsTo esPtr .full (E.rowsBytes cur) ∗
          cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
          (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 16
            [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 ci),
             .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64),
             .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * ci)),
             .int .w64 (BitVec.ofNat 64 (ci - 1))] := by
        -- Continuation at B8 (after right-sift): increment `limit`, exit to B41 if `5` else loop to B9
        have hCont8 : ∀ (cur'' : List α),
            SlicePerm cur0 cur'' a b → SortedRange E cur'' a ci →
            (PisStackSpilled ab a (b - ci) limit ∗ ptsTo esPtr .full (E.rowsBytes cur'') ∗ cmpRes ∗
              QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
            (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 8
              [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 ci),
               .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64)] := by
          intro cur'' hSp'' hSrt''
          unfold PisStackSpilled
          prog_steps_block
          have hLim1 : BitVec.ofNat 64 limit + 1#64 = BitVec.ofNat 64 (limit + 1) := bv64_add_one limit
          rw [hLim1]
          by_cases hHit5 : limit + 1 = 5
          · rw [hHit5]
            have hEq5 : ((BitVec.ofNat 64 5 - 5#64) == 0#64) = true := by decide
            rw [hEq5, ite_eq_left rfl]
            refine Entails.trans (Q := PisStackSpilled ab a (b - ci) limit ∗
                ptsTo esPtr .full (E.rowsBytes cur'') ∗ cmpRes ∗
                QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
              (by unfold PisStackSpilled; sep_perm) ?_
            exact pis_blk41_spilled hAb hSp'' (Or.inr (by decide))
          · have hNe5 : ((BitVec.ofNat 64 (limit + 1) - 5#64) == 0#64) = false :=
              bv64_sub_ne_zero_of_ne hHit5 (by omega) (by decide)
            rw [hNe5, ite_eq_right (by decide)]
            refine Entails.trans (Q := PisStackOpt ab a (some (b - ci, limit)) ∗
                ptsTo esPtr .full (E.rowsBytes cur'') ∗ cmpRes ∗
                QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
              (by dsimp only [PisStackOpt]; unfold PisStackSpilled; sep_perm) ?_
            exact ih (limit + 1) ci cur'' (some (b - ci, limit)) (by omega) (by omega) haCi (by omega) hSp'' hSrt''
        -- Continuation at B31 (after left-sift)
        have hCont31 : ∀ (cur' : List α),
            SlicePerm cur0 cur' a b → SortedRange E cur' a (ci + 1) →
            (PisStackSpilled ab a (b - ci) limit ∗ ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
              QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
            (pisCtx E entry esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b ab onExit).wpBlk 31
              [.int .w64 (BitVec.ofNat 64 b), .int .w64 cmpAddr, .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 ci),
               .int .w64 wrapAddr, .int .w64 (ab 0 + 32#64),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * ci))] :=
          fun cur' hSp' hSrt' =>
            pis_blk31_ok hbLe hLenLt hBnd (by omega) hCiB (by omega) hSp' hSrt' hCont8
        -- Step B16 → B17 (initial indexed byte-swap of `ci - 1` and `ci`)
        prog_steps_block
        rw [bv64_mul_ofNat_comm E.elemSize (ci - 1)]
        have hElemPos := E.elemSize_pos
        have hElemLt := E.elemSize_lt
        let cm1 := ci - 1
        have hcm1Add : cm1 + 1 = ci := by omega
        have hSplit := rowsBytes_split_adj E esPtr cur (i := cm1) (by rw [hcm1Add]; omega) (by rw [hLenEq]; omega)
        let cur1 := listSwap cur cm1 (cm1 + 1)
        have hCur1Eq : cur1 = listSwap cur (ci - 1) ci := by simp only [cur1, cm1, hcm1Add]
        let elemCi := cur[cm1 + 1]'(by rw [hcm1Add]; omega)
        let elemPrev := cur[cm1]'(by dsimp only [cm1]; omega)
        let rest := PisStackSpilled ab a (b - ci) limit ∗ cmpRes ∗
          QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
        let wand := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * cm1)) .full (E.toBytes elemCi) ∗
          ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (cm1 + 1))) .full (E.toBytes elemPrev) -∗
          ptsTo esPtr .full (E.rowsBytes cur1)
        have hSwap17 := pis_blk17_swap (E := E) (entry := entry) (esPtr := esPtr)
          (ctxPtr := ctxPtr) (wrapAddr := wrapAddr) (cmpAddr := cmpAddr) (dqCtx := dqCtx)
          (cmpRes := cmpRes) (cur0 := cur0) (a := a) (b := b) (ab := ab) (onExit := onExit)
          (v0 := BitVec.ofNat 64 b) (v1 := cmpAddr) (v2 := esPtr)
          (v4 := BitVec.ofNat 64 ci) (v5 := wrapAddr) (v6 := ab 0 + 32#64)
          (p1 := esPtr + BitVec.ofNat 64 (E.elemSize * (ci - 1)))
          (p2 := esPtr + BitVec.ofNat 64 (E.elemSize * ci))
          (v10 := BitVec.ofNat 64 (ci - 1))
          (E.toBytes elemPrev) (E.toBytes elemCi) 0 (wand ∗ rest)
          (by rw [E.toBytes_len, E.toBytes_len]) (by rw [E.toBytes_len]; omega)
          (by rw [E.toBytes_len]; omega) ?_
        · simp only [BitVec.add_zero] at hSwap17
          refine Entails.trans ?_ hSwap17
          have hAddrCi : esPtr + BitVec.ofNat 64 (E.elemSize * (cm1 + 1)) =
              esPtr + BitVec.ofNat 64 (E.elemSize * ci) := by rw [hcm1Add]
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSplit)) ?_
          refine Entails.trans (Q := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * cm1)) .full (E.toBytes elemPrev) ∗
              ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (cm1 + 1))) .full (E.toBytes elemCi) ∗ (wand ∗ rest))
            (by dsimp only [elemPrev, elemCi, wand, cur1, rest]; sep_perm) ?_
          rw [hAddrCi]; dsimp only [cm1]; exact Entails.refl _
        · -- Reassemble `cur1` at B18, then run B18 → B19 → B20 → B21 (left-sift)
          simp only [BitVec.add_zero]
          have hReasm : (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (ci - 1))) .full (E.toBytes elemCi) ∗
              ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * ci)) .full (E.toBytes elemPrev) ∗
              (wand ∗ rest)) ⊢
              (PisStackSpilled ab a (b - ci) limit ∗ ptsTo esPtr .full (E.rowsBytes cur1) ∗ cmpRes ∗
               QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) := by
            have hAddrCi : esPtr + BitVec.ofNat 64 (E.elemSize * (cm1 + 1)) =
                esPtr + BitVec.ofNat 64 (E.elemSize * ci) := by rw [hcm1Add]
            refine Entails.trans (Q := (wand ∗
                (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * cm1)) .full (E.toBytes elemCi) ∗
                 ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * (cm1 + 1))) .full (E.toBytes elemPrev))) ∗ rest)
              (by rw [hAddrCi]; dsimp only [cm1]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
            dsimp only [rest]; sep_perm
          refine Entails.trans hReasm ?_
          rw [hCur1Eq]
          have hSp1 : SlicePerm cur0 (listSwap cur (ci - 1) ci) a b :=
            hSp.trans (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) (by omega))
          have hSift1 : SiftLeftInv E (listSwap cur (ci - 1) ci) a (ci - 1) (ci + 1) :=
            SiftLeftInv.init haCi (by omega) hSrtCi hLeCi
          unfold PisStackSpilled
          prog_steps_block
          rw [bv64_sub_ofNat_eq (by omega), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            bv64_ofNat_ule_iff (by decide) (by omega)]
          by_cases hLt2 : ci - a < 2
          · rw [decide_eq_false (by omega), Bool.not_false, ite_eq_left rfl]
            have hSorted1 := hSift1.finish (by omega) (by omega)
              (by simp only [listSwap_length]; omega) (Or.inl (by omega))
            refine Entails.trans (Q := PisStackSpilled ab a (b - ci) limit ∗
                ptsTo esPtr .full (E.rowsBytes (listSwap cur (ci - 1) ci)) ∗ cmpRes ∗
                QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
              (by unfold PisStackSpilled; sep_perm) (hCont31 _ hSp1 hSorted1)
          · rw [decide_eq_true (by omega), Bool.not_true, ite_eq_right (by decide)]
            prog_steps_block
            rw [bv64_ofNat_ule_iff (by omega) (by omega), decide_eq_true (by omega),
              bv64_sub_ne_zero_of_ne (by omega) (by omega) (by omega),
              Bool.not_false, Bool.and_self, Bool.not_true, ite_eq_right (by decide)]
            prog_steps_block
            rw [bv64_sub_two (by omega), bv64_mul_ofNat]
            have hSub2Eq : ci - 2 = ci - 1 - 1 := by omega
            rw [hSub2Eq]
            refine Entails.trans (Q := PisStackSpilled ab a (b - ci) limit ∗
                ptsTo esPtr .full (E.rowsBytes (listSwap cur (ci - 1) ci)) ∗ cmpRes ∗
                QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
              (by unfold PisStackSpilled; sep_perm) ?_
            exact pis_blk21_sift_left hbLe hLenLt hBnd hCiB hCont31
              (ci - 1 - a) (ci - 1) (listSwap cur (ci - 1) ci) rfl (by omega) (by omega) hSp1 hSift1
      -- Execute B15 from either `spilled = none` or `spilled = some _`
      cases spilled with
      | none =>
        dsimp only [PisStackOpt]
        unfold PisStackInit
        prog_steps_block
        have hNe0 : (BitVec.ofNat 64 E.elemSize == 0#64) = false :=
          beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero E.elemSize_pos E.elemSize_lt)
        rw [hNe0, ite_eq_right (by decide), bv64_mul_ofNat_comm E.elemSize ci, bv64_sub_one (by omega)]
        have hU64_16 : ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 limit))) =
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 limit) := rfl
        have hU32_12 : ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) =
            ptsToU32 (ab 0 + 12#64) .full 0#32 := rfl
        have hU64_0 : ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 (b - ci)))) =
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 (b - ci)) := rfl
        rw [hU64_16, hU32_12, hU64_0]
        refine Entails.trans (Q := PisStackSpilled ab a (b - ci) limit ∗
            ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
            QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
          (by unfold PisStackSpilled; sep_perm) hB15Body
      | some p =>
        dsimp only [PisStackOpt]
        unfold PisStackSpilled
        prog_steps_block
        have hNe0 : (BitVec.ofNat 64 E.elemSize == 0#64) = false :=
          beq_eq_false_iff_ne.mpr (bv64_ofNat_ne_zero E.elemSize_pos E.elemSize_lt)
        rw [hNe0, ite_eq_right (by decide), bv64_mul_ofNat_comm E.elemSize ci, bv64_sub_one (by omega)]
        have hU64_16 : ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 limit))) =
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 limit) := rfl
        have hU32_12 : ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) =
            ptsToU32 (ab 0 + 12#64) .full 0#32 := rfl
        have hU64_0 : ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 (b - ci)))) =
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 (b - ci)) := rfl
        rw [hU64_16, hU32_12, hU64_0]
        refine Entails.trans (Q := PisStackSpilled ab a (b - ci) limit ∗
            ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
            QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
          (by unfold PisStackSpilled; sep_perm) hB15Body
    -- Step B9: check `curIdx ≥ b`
    prog_steps_block
    rw [bv64_ofNat_ule_iff (by omega) (by omega)]
    by_cases hDone : b ≤ curIdx
    · rw [decide_eq_true hDone, ite_eq_left rfl]
      have hEq : curIdx = b := by omega
      subst hEq
      prog_steps_block
      rw [BitVec.sub_self]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact pis_blk41_opt hAb hSp (Or.inl ⟨by decide, hSorted⟩)
    · rw [decide_eq_false hDone, ite_eq_right (by decide)]
      prog_steps_block
      rw [bv64_sub_one (by omega), bv64_mul_ofNat, bv64_mul_ofNat]
      exact pis_blk11_scan hAb hbLe hLenLt hBnd hSp hBlk14Inv
        (b - curIdx) curIdx rfl haCur (by omega) hSorted

/-- Full Tier-0 `MidProg` WP proof of `partialInsertionSort_l1` from entry B0. -/
private theorem pis_wp_ok {α : Type} (E : QsortElem α)
    {entry esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur0 : List α} {a b : Nat}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} :
    ∀ args,
      (partialInsertionSortV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b).pre args ⊢
      wpProgCall arm64V4Arch .erased pisProg
        (pisEnvCtx E entry esPtr wrapAddr cmpAddr cmpRes cur0)
        { tlsBase := 0#64 } onExit 0 0 args
        ((partialInsertionSortV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur0 a b).post args) := by
  intro args
  dsimp only [partialInsertionSortV4Spec]
  refine pure_sepConj_elim_left fun ⟨hArgs, hab, hbLe, hLenLt, hBnd⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  have hAllocEq : partialInsertionSort_l1.allocas = [{ size := 32, align := 16 }] := rfl
  have hMidEq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep partialInsertionSort_l1.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := by
    change midAllocaRes arm64V4Arch.logic partialInsertionSort_l1.allocas ab = _
    rw [midAllocaRes_arm64_eq, hAllocEq]
    simp only [allocaRes, allocaResAux]
  -- Extract `cur0.length + 1 < 2 ^ 64` from `ptsTo_va_bound` (`USER_VA_LIMIT = 2 ^ 48`).
  have hCurLenBound : ptsTo esPtr .full (E.rowsBytes cur0) ⊢
      ⌜cur0.length + 1 < 2 ^ 64⌝ ∗ ptsTo esPtr .full (E.rowsBytes cur0) := by
    cases hNil : cur0 with
    | nil => exact pure_sepConj_intro_left (by simp) (Entails.refl _)
    | cons x xs =>
      have hNe : E.rowsBytes (x :: xs) ≠ [] := by
        intro hEq
        have hL := congrArg List.length hEq
        rw [E.rowsBytes_length, List.length_cons, List.length_nil] at hL
        have := E.elemSize_pos
        have : 1 * (xs.length + 1) ≤ E.elemSize * (xs.length + 1) := Nat.mul_le_mul_right _ this
        omega
      refine Entails.trans (AtomSep.IPM.instIpmLogicAtomSep.assert_pure_left (ptsTo_va_bound hNe)) ?_
      refine pure_sepConj_elim_left fun hVa => pure_sepConj_intro_left ?_ (Entails.refl _)
      rw [E.rowsBytes_length] at hVa
      have hVaVal : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hMul : 1 * (x :: xs).length ≤ E.elemSize * (x :: xs).length :=
        Nat.mul_le_mul_right _ E.elemSize_pos
      omega
  refine Entails.trans (Q := ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ⌜cur0.length + 1 < 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 32 ∗ ptsTo esPtr .full (E.rowsBytes cur0) ∗ cmpRes ∗
       QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx))
    (by
      rw [hMidEq]
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hCurLenBound)) ?_
      sep_perm) ?_
  refine pure_sepConj_elim_left fun hAb => pure_sepConj_elim_left fun hLenPlus1 => ?_
  prog_alloca_split (ab 0) into [8, 4, 4, 8, 8]
  unfold QsortCtxStructOwn
  prog_steps_block
  have hU64 : ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 a))) =
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 a) := rfl
  rw [hU64, bv64_sub_ofNat_eq hab, bv64_add_one a,
    show (0x32#64 : BitVec 64) = BitVec.ofNat 64 50 from rfl,
    bv64_ofNat_ule_iff (by decide) (by omega)]
  by_cases hBig : 50 ≤ b - a
  · -- `b - a ≥ 50`: enter B7 → B9 (5-inversion outer loop)
    rw [decide_eq_true hBig, ite_eq_left rfl]
    prog_steps_block
    refine Entails.trans (Q := PisStackOpt ab a none ∗ ptsTo esPtr .full (E.rowsBytes cur0) ∗
        cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
      (by dsimp only [PisStackOpt]; unfold PisStackInit QsortCtxStructOwn; sep_perm) ?_
    exact pis_blk9_outer hAb hbLe hLenLt hBnd 5 0 (a + 1) cur0 none rfl (by omega)
      (Nat.le_refl _) (by omega) (SlicePerm.refl cur0 a b) (sortedRange_le_one E cur0 a (a + 1) (Nat.le_refl _))
  · -- `b - a < 50`: enter B1 (fast scan)
    rw [decide_eq_false hBig, ite_eq_right (by decide)]
    prog_steps_block
    rw [bv64_ofNat_ule_iff (by omega) (by omega)]
    by_cases hSmall : b ≤ a + 1
    · rw [decide_eq_true hSmall, ite_eq_left rfl]
      refine Entails.trans (Q := PisStackInit ab a ∗ ptsTo esPtr .full (E.rowsBytes cur0) ∗
          cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
        (by unfold PisStackInit QsortCtxStructOwn; sep_perm) ?_
      exact pis_blk6_ok hAb (by omega) (by omega) (fun _ => sortedRange_le_one E cur0 a b hSmall)
    · rw [decide_eq_false hSmall, ite_eq_right (by decide)]
      prog_steps_block
      rw [bv64_mul_ofNat, bv64_mul_ofNat]
      refine Entails.trans (Q := PisStackInit ab a ∗ ptsTo esPtr .full (E.rowsBytes cur0) ∗
          cmpRes ∗ QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
        (by unfold PisStackInit QsortCtxStructOwn; sep_perm) ?_
      have hScan := pis_blk3_fast_scan (entry := entry) (ctxPtr := ctxPtr) (wrapAddr := wrapAddr)
        (cmpAddr := cmpAddr) (dqCtx := dqCtx) (cmpRes := cmpRes) (onExit := onExit)
        hAb hbLe hLenLt hBnd
        (b - (a + 1)) (a + 1) rfl (Nat.le_refl _) (by omega)
        (sortedRange_le_one E cur0 a (a + 1) (Nat.le_refl _))
      simp only [Nat.add_sub_cancel] at hScan
      exact hScan

/-! ## 6. Public Placement-Generic Template Exports -/

private theorem matches_partialInsertionSortCanon :
    matchesNoRelocAtom partialInsertionSortCanonAtom partialInsertionSortCanonAtom = true := by
  unfold matchesNoRelocAtom
  simp only [beq_self_eq_true, Bool.true_and]
  rfl

private theorem matches_partialInsertionSortAtomOf (ids : QsortIds) :
    matchesNoRelocAtom partialInsertionSortCanonAtom (partialInsertionSortAtomOf ids) = true := by
  unfold matchesNoRelocAtom partialInsertionSortAtomOf
  simp only [beq_self_eq_true, Bool.true_and]
  rfl

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 Tier 0 (`MidProg`) proof for `pdq.partialInsertionSort`
    (`165` insns, `0` relocations, `stackNeed := 128 + max 16 cmpStack`). -/
theorem partialInsertionSort_codeAtom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac) (cmpRes : SepProp)
    (cur : List α) (a b cmpStack : Nat)
    (hWrap : ∀ (cur' : List α) (i j : Nat), cur'.Perm cur →
      AbiCallOk onExit wrapAddr ctx
        (qsortWrapSpec E esPtr cmpAddr .full cmpRes cur' i j cmpStack) .sysv)
    (hMatch : matchesNoRelocAtom partialInsertionSortCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (partialInsertionSortSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b cmpStack) .sysv := by
  let ext := pisEnvCtx E (pl.atomAddr atom.id) esPtr wrapAddr cmpAddr cmpRes cur
  let stackOf : SymId → Nat := fun _ => 128 + max 16 cmpStack
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 0) ctx envCtx
        partialInsertionSort_cc (stackOf 0) .sysv partialInsertionSort_l1 := by
    intro envCtx _ hIndEq _ _
    exact (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit partialInsertionSortCanonAtom
      (constAtomAddrPlacement atom.id pl) ctx partialInsertionSort_ccTable partialInsertionSort_cc
      partialInsertionSort_hints partialInsertionSort_l1
      envCtx (max 16 cmpStack) (fun _ => 0)
      (by rfl)
      (by intro l hl; exact hl)
      (Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch))
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
      partialInsertionSort_atom_ok
      partialInsertionSort_no_tpidr
      (by intro _ h; cases h)
      (by intro _ _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc spec hDesc hLookup hCall => by
        have hCcId : desc.ccId = 1 ∧ desc.isTail = false ∧ desc.flavor = .sysv := by
          simp only [partialInsertionSort_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
          rcases hDesc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hCc1, hTailF, hFlav⟩ := hCcId
        rw [hCc1] at hLookup hCall
        rw [hTailF, hFlav]
        have hCcEq : calleeCc = aapcs64CallConv 3 1 0 0 false := by
          have : partialInsertionSort_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := rfl
          rw [this] at hLookup; exact (Option.some.inj hLookup).symm
        subst hCcEq
        rw [hIndEq] at hCall
        rcases hCall with ⟨rfl, _, cur', i, j, hPerm, rfl⟩
        refine ⟨max 16 cmpStack, CallSig.c 3 1 (max 16 cmpStack) .sysv, Nat.le_refl _, rfl, ?_⟩
        exact fnSpecAt_qsortWrapV4Spec E rfl (hWrap cur' i j hPerm))).forget
  have hAbi := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := stackOf) (sym := 0) (ccId := 0)
    (cc := partialInsertionSort_cc) (sig := CallSig.c 3 1 (128 + max 16 cmpStack) .sysv)
    (fn := partialInsertionSort_l1)
    (spec := partialInsertionSortV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b)
    (fun _ _ _ _ _ h => False.elim h)
    rfl
    rfl
    hLower
    (pis_wp_ok E)
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec partialInsertionSort_cc (128 + max 16 cmpStack)
      (partialInsertionSortV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b))
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hAbi
  · change (⌜rb.x0 = BitVec.ofNat 64 a ∧ rb.x1 = BitVec.ofNat 64 b ∧ rb.x2 = ctxPtr ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
          [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b), Val.int .w64 ctxPtr] ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hab, hb, hlen, hbnd⟩ => ?_
    exact pure_sepConj_intro_left ⟨by simp [h0, h1, h2], hab, hb, hlen, hbnd⟩ (Entails.refl _)
  · change (∃ₛ (ret : BitVec 64) (cur' : List α),
      ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 ret] ∧ SlicePerm cur cur' a b ∧
        ((ret.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨ ret.truncate 32 = 0#32)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
      (∃ₛ cur' : List α,
      ⌜SlicePerm cur cur' a b ∧
        ((rb'.x0.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨ rb'.x0.truncate 32 = 0#32)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
    refine sepExists_elim fun ret => sepExists_elim fun cur' => ?_
    refine pure_sepConj_elim_left fun ⟨hRets, hSp, hRet⟩ => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRets
    subst hRets
    refine Entails.trans ?_ (sepExists_intro _ cur')
    exact pure_sepConj_intro_left ⟨hSp, hRet⟩ (Entails.refl _)

/-- Canonical-atom ProofLib V5 proof for `partialInsertionSortCanonAtom`. -/
theorem partialInsertionSort_canon_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded partialInsertionSortCanonAtom pl)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac) (cmpRes : SepProp)
    (cur : List α) (a b cmpStack : Nat)
    (hWrap : ∀ (cur' : List α) (i j : Nat), cur'.Perm cur →
      AbiCallOk onExit wrapAddr ctx
        (qsortWrapSpec E esPtr cmpAddr .full cmpRes cur' i j cmpStack) .sysv) :
    AbiCallOk onExit (pl.atomAddr partialInsertionSortCanonId) ctx
      (partialInsertionSortSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b cmpStack) .sysv :=
  partialInsertionSort_codeAtom_ok E hcode esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b cmpStack
    hWrap matches_partialInsertionSortCanon

/-- `AtomId`-parametric ProofLib V5 proof for `partialInsertionSortAtomOf ids`. -/
theorem partialInsertionSort_atom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ids : QsortIds)
    (hcode : ctx ⊢ CodeAtomLoaded (partialInsertionSortAtomOf ids) pl)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac) (cmpRes : SepProp)
    (cur : List α) (a b cmpStack : Nat)
    (hWrap : ∀ (cur' : List α) (i j : Nat), cur'.Perm cur →
      AbiCallOk onExit wrapAddr ctx
        (qsortWrapSpec E esPtr cmpAddr .full cmpRes cur' i j cmpStack) .sysv) :
    AbiCallOk onExit (pl.atomAddr ids.partialInsertionSort) ctx
      (partialInsertionSortSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b cmpStack) .sysv :=
  partialInsertionSort_codeAtom_ok E hcode esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b cmpStack
    hWrap (matches_partialInsertionSortAtomOf ids)

end

end VerifiedLibraries.Musl
