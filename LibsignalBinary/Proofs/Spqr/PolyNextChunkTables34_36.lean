/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows34 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows36 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30 -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` `.rodata` Basis Tables `N ∈ {34, 36}` (`PolyNextChunkTables34_36`)

Verifies the precomputed `.rodata` basis loops for `N = 34` (`0x099c .. 0x0a58`, `atom193`) and
`N = 36` (`0x0754 .. 0x0810`, `atom194`) joining `exit_a5c_to_ae8` -> `LagrangeSumGoal` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkTables34_36

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.Pure (leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 PolyEncoder constPolysToPolys)
open CryptoVerification.SpqrV1.Poly.NextChunk (cp34Polys cp36Polys)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  completeBasisPolys enumeratePts_length SpqrPolyNextChunkPlacement d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (bv_add_ofNat_add ptsTo_u64_pair)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  basisMaxPhysCost basisMaxSlotsCost polyOwn_of_exact LagrangeSumGoal
  reaches_pull_alloc4 X29SimdPres reaches_x29SimdPres pure_alloc_const
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30 (
  polySliceOwn_take_succ ro_pair128 ro_u32 ro_u64 flatten_row_slice exit_a5c_to_ae8
)
open LibsignalBinary.Generated.Spqr (
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom
)

private abbrev atom193 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
private abbrev atom194 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom

/-! ## 1. `N = 34` (`0x099c .. 0x0a58 -> 0x0a5c`) -/

set_option maxRecDepth 16384 in
private theorem atom193_len : atom193.bytes.length = atom193.size := rfl

private theorem cp34_lens :
    ∀ p ∈ constPolysToPolys cp34Polys, p.coefficients.length = 34 := by decide

set_option maxRecDepth 16384 in
private theorem atom193_eq_cp34 :
    atom193.bytes =
      ((constPolysToPolys cp34Polys).map (fun p => gf16ListLeBytes p.coefficients)).flatten := rfl

private theorem cp34_length : (constPolysToPolys cp34Polys).length = 34 := rfl

private theorem row34_facts {i : Nat} (hi' : i < (constPolysToPolys cp34Polys).length) :
    let off := 68 * i
    let w0 := word128OfBytesLE atom193.bytes off
    let w1 := word128OfBytesLE atom193.bytes (off + 16)
    let w2 := word128OfBytesLE atom193.bytes (off + 32)
    let w3 := word128OfBytesLE atom193.bytes (off + 48)
    let w4 := word32OfBytesLE atom193.bytes (off + 64)
    let p := (constPolysToPolys cp34Polys)[i]'hi'
    (atom193.bytes.drop off).take 32 = leBytes128 w0 ++ leBytes128 w1 ∧
    (atom193.bytes.drop (off + 32)).take 32 = leBytes128 w2 ++ leBytes128 w3 ∧
    (atom193.bytes.drop (off + 64)).take 4 = leBytes32 w4 ∧
    (leBytes128 w0 ++ leBytes128 w1) ++ ((leBytes128 w2 ++ leBytes128 w3) ++ leBytes32 w4) =
      gf16ListLeBytes p.coefficients ∧
    p.coefficients.length = 34 := by
  have hi : i < 34 := cp34_length ▸ hi'
  have hp_len : ((constPolysToPolys cp34Polys)[i]'hi').coefficients.length = 34 :=
    cp34_lens _ (List.getElem_mem hi')
  have hlen : atom193.bytes.length = 2312 := atom193_len
  have hw0 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i)
    (by rw [hlen]; omega)).symm
  have hw1 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i + 16)
    (by rw [hlen]; omega)).symm
  have hw2 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i + 32)
    (by rw [hlen]; omega)).symm
  have hw3 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i + 48)
    (by rw [hlen]; omega)).symm
  have hw4 := (leBytes32_word32OfBytesLE (xs := atom193.bytes) (off := 68 * i + 64)
    (by rw [hlen]; omega)).symm
  have hb01 : (atom193.bytes.drop (68 * i)).take 32 =
      leBytes128 (word128OfBytesLE atom193.bytes (68 * i)) ++
      leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 16)) := by
    rw [← hw0, ← hw1, ← List.drop_drop, ← List.take_add]
  have hb23 : (atom193.bytes.drop (68 * i + 32)).take 32 =
      leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 32)) ++
      leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 48)) := by
    rw [← hw2, ← hw3, show 68 * i + 48 = (68 * i + 32) + 16 by omega]
    simp only [← List.drop_drop, ← List.take_add]
  have hrow68 : (atom193.bytes.drop (68 * i)).take 68 =
      gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi').coefficients := by
    rw [atom193_eq_cp34]
    exact flatten_row_slice (fun p => gf16ListLeBytes p.coefficients) 68
      (constPolysToPolys cp34Polys)
      (fun q hq => by rw [gf16ListLeBytes_length, cp34_lens q hq]) hi'
  have hcat :
      (leBytes128 (word128OfBytesLE atom193.bytes (68 * i)) ++
       leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 16))) ++
      ((leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 32)) ++
        leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 48))) ++
       leBytes32 (word32OfBytesLE atom193.bytes (68 * i + 64))) =
      gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi').coefficients := by
    rw [← hb01, ← hb23, ← hw4, show 68 * i + 64 = (68 * i + 32) + 32 by omega]
    simp only [← List.drop_drop, ← List.take_add]
    exact hrow68
  exact ⟨hb01, hb23, hw4, hcat, hp_len⟩

section Tables34And36
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)

set_option maxHeartbeats 400000 in
private theorem basis_loop_34
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro193 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr : BitVec 64) (rb0 : MachineRegs)
    (postGoal : BitVec 64 → SepProp)
    (hsp_align : sp'.toNat % 16 = 0)
    (hp_bnd : polysPtr.toNat + 816 ≤ 2 ^ 64) :
    ∀ (rem i pCur sCur : Nat) (frameR : SepProp) (rb : MachineRegs),
      1 ≤ rem → i + rem = 34 →
      rem * mallocPhysCost 68 ≤ pCur →
      rem * mallocSlotsCost 68 ≤ sCur →
      rb.sp = sp' →
      rb.x19 = polysPtr →
      rb.x20 = BitVec.ofNat 64 (24 * i) →
      rb.x21 = pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) →
      rb.x22 = BitVec.ofNat 64 (i + 1) →
      rb.x24 = 34#64 → rb.x27 = 24#64 → rb.x28 = ptVecPtr →
      X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x24 = 34#64 → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xa5c)
          (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
           ptsToU64 (sp' + 0x370#64) .full 34#64 ∗
           ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
           ptsToU64 (sp' + 0x380#64) .full 34#64 ∗
           PolySliceOwn m.Block polysPtr .full (constPolysToPolys cp34Polys) ∗
           m.Heap (pCur - rem * mallocPhysCost 68) (sCur - rem * mallocSlotsCost 68) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xa00)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0x370#64) .full 34#64 ∗
         ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 i) ∗
         PolySliceOwn m.Block polysPtr .full ((constPolysToPolys cp34Polys).take i) ∗
         ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
         m.Heap pCur sCur ∗
         frameR) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i pCur sCur frameR rb _ hsum hp_cur hs_cur hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28 hpres hk
    have hi34 : i < 34 := by omega
    have hp68 : mallocPhysCost 68 ≤ pCur := by rw [Nat.succ_mul] at hp_cur; omega
    have hs68 : mallocSlotsCost 68 ≤ sCur := by rw [Nat.succ_mul] at hs_cur; omega
    have hrb : rb = { rb with
        sp := sp', x19 := polysPtr, x20 := BitVec.ofNat 64 (24 * i),
        x21 := pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i),
        x22 := BitVec.ofNat 64 (i + 1), x24 := 34#64, x27 := 24#64, x28 := ptVecPtr } := by
      cases rb
      dsimp only at hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28
      subst hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28; rfl
    rw [hrb]; clear hrb hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28
    have _v1 := hpl.ven_next_chunk 0xa00 (by decide)
    have _v2 := hpl.ven_next_chunk 0xa0c (by decide)
    sym_call hdeps.shim_ok
    refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
    clear ‹CalleeSavedPreserved _ _›
    sym_steps
    have _hp := pure_alloc_const 68 2 pCur sCur (by decide) hp68 hs68
    have hall := hdeps.alloc_ok pCur sCur
    sym_call hall
    refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
    clear ‹CalleeSavedPreserved _ _›
    refine reaches_pull_alloc4 fun rowPtr hrow_eq ⟨hrow_ne, _hal16, _, hrow_bnd_raw⟩ => ?_
    rw [hrow_eq] at *; clear hrow_eq
    have _hsz : (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat = 68 := rfl
    try rw [_hsz] at hrow_bnd_raw
    try rw [_hsz]
    clear _hsz
    have hrow_bnd : rowPtr.toNat + 68 ≤ 2 ^ 64 := (by omega); clear hrow_bnd_raw
    sym_branch hbr_oom
    · exfalso; simp at hbr_oom; exact hrow_ne hbr_oom
    · have hi_len : i < (constPolysToPolys cp34Polys).length := cp34_length.symm ▸ hi34
      rcases row34_facts hi_len with ⟨hb01, hb23, hb4, hrow_cat, hplen34⟩
      let w0 := word128OfBytesLE atom193.bytes (68 * i)
      let w1 := word128OfBytesLE atom193.bytes (68 * i + 16)
      let w2 := word128OfBytesLE atom193.bytes (68 * i + 32)
      let w3 := word128OfBytesLE atom193.bytes (68 * i + 48)
      let w4 := word32OfBytesLE atom193.bytes (68 * i + 64)
      have hd01 := Entails.trans hro193 (ro_pair128 pl (68 * i) w0 w1 (by change 68 * i + 32 ≤ 2312; omega) rfl atom193_len hb01)
      have hd23 := Entails.trans hro193 (ro_pair128 pl (68 * i + 32) w2 w3 (by change 68 * i + 32 + 32 ≤ 2312; omega) rfl atom193_len hb23)
      have hd4 := Entails.trans hro193 (ro_u32 pl (68 * i + 64) w4 (by change 68 * i + 64 + 4 ≤ 2312; omega) rfl atom193_len hb4)
      let roSlice :=
        ptsTo (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i)) .discarded (leBytes128 w0 ++ leBytes128 w1) ∗
        ptsTo (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i + 32)) .discarded (leBytes128 w2 ++ leBytes128 w3) ∗
        ptsToU32 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i + 64)) .discarded w4
      have hdup : ctx ⊢ ctx ∗ roSlice := by
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ ?_)
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hd01 ?_)
        exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hd23 hd4)
      refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
      rw [sepConj_assoc]
      have hrow_split : ptsToUninit rowPtr 68 =
          (ptsToUninit rowPtr 32 ∗ ptsToUninit (rowPtr + 0x20#64) 32 ∗ ptsToUninit (rowPtr + 0x40#64) 4) := by
        rw [show (68 : Nat) = 32 + (32 + 4) from rfl,
            ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            bv_add_ofNat_add rowPtr 0x20 32]
      rw [hrow_split]
      dsimp only [roSlice]
      sym_steps
      sym_branch hbr_grow
      · have hpolys_split :
            ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
            (ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
             ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i + 16)) 8 ∗
             ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
          rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega),
              bv_add_ofNat_add, bv_add_ofNat_add,
              show 24 * i + 16 + 8 = 24 * (i + 1) by omega]
        rw [hpolys_split]
        sym_steps
        have hrow_merge :
            (ptsTo rowPtr .full (leBytes128 w0 ++ leBytes128 w1) ∗
             ptsTo (rowPtr + 0x20#64) .full (leBytes128 w2 ++ leBytes128 w3) ∗
             ptsTo (rowPtr + 0x40#64) .full (leBytes32 w4)) =
            ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi_len).coefficients) := by
          have hl01 : (leBytes128 w0 ++ leBytes128 w1).length = 32 := by simp
          have hl23 : (leBytes128 w2 ++ leBytes128 w3).length = 32 := by simp
          have hl4 : (leBytes32 w4).length = 4 := by simp
          have happ1 := ptsTo_append (addr := rowPtr + 0x20#64) (dq := .full)
            (bs1 := leBytes128 w2 ++ leBytes128 w3) (bs2 := leBytes32 w4) (by rw [hl23, hl4]; decide)
          have happ0 := ptsTo_append (addr := rowPtr) (dq := .full)
            (bs1 := leBytes128 w0 ++ leBytes128 w1)
            (bs2 := (leBytes128 w2 ++ leBytes128 w3) ++ leBytes32 w4)
            (by rw [hl01, List.length_append, hl23, hl4]; decide)
          rw [hl23] at happ1; rw [hl01] at happ0
          have ha64 : rowPtr + 0x40#64 = (rowPtr + 0x20#64) + 32#64 :=
            (bv_add_ofNat_add rowPtr 0x20 32).symm
          rw [ha64, ← happ1, ← happ0, hrow_cat]
        have hslot_bnd : (polysPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
          have h24i : (BitVec.ofNat 64 (24 * i)).toNat = 24 * i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, h24i, Nat.mod_eq_of_lt (by omega)]; omega
        have hpoly_i :
            (ptsTo (polysPtr + BitVec.ofNat 64 (24 * i)) .full (leBytes64 34#64 ++ leBytes64 rowPtr) ∗
             ptsTo (polysPtr + BitVec.ofNat 64 (24 * i + 16)) .full (leBytes64 34#64) ∗
             ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi_len).coefficients) ∗
             m.Block rowPtr 68) ⊢
            PolyOwn m.Block (polysPtr + BitVec.ofNat 64 (24 * i)) .full
              ((constPolysToPolys cp34Polys)[i]'hi_len) := by
          rw [ptsTo_u64_pair, sepConj_assoc, ← bv_add_ofNat_add polysPtr (24 * i) 16]
          exact polyOwn_of_exact m.Block _ rowPtr _ 34 hplen34 (by decide) (by decide)
            hslot_bnd hrow_ne (by omega) hrow_bnd
        have hadd_i2 : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 2) :=
          (@BitVec.ofNat_add 64 (i + 1) 1).symm
        sym_branch hbr_done
        · rcases rem' with _ | rem2
          · have hi33 : i = 33 := by omega
            subst hi33
            refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl hpres2.congr) ?_
            have htake34 : (constPolysToPolys cp34Polys).take 34 = constPolysToPolys cp34Polys :=
              List.take_of_length_le (by decide)
            have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
            simp only [Nat.mul_zero, ptsToUninit_zero, hu64]
            sep_rw [hrow_merge]; sep_rw [hpoly_i]
            sep_rw [polySliceOwn_take_succ m.Block polysPtr (constPolysToPolys cp34Polys) hi_len]
            rw [htake34, Nat.one_mul, Nat.one_mul]
            refine Entails.trans ?_ (sepConj_elim_right roSlice _); dsimp only [roSlice]; sep_perm
          · exfalso
            rw [hadd_i2] at hbr_done
            have hne35 : BitVec.ofNat 64 (i + 2) ≠ 35#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
              change i + 2 = 35 at ht; omega
            simp [hne35] at hbr_done
        · rcases rem' with _ | rem2
          · exfalso
            have hi33 : i = 33 := by omega
            subst hi33; simp at hbr_done
          · refine reaches_perm_from_2nd
              (ih (i + 1) (pCur - mallocPhysCost 68) (sCur - mallocSlotsCost 68) frameR _
                (by omega) (by omega)
                (by rw [Nat.succ_mul] at hp_cur; omega)
                (by rw [Nat.succ_mul] at hs_cur; omega)
                rfl rfl
                (by rw [← BitVec.ofNat_add]; rfl)
                rfl
                hadd_i2 rfl rfl rfl hpres2.congr
                (fun rb_out hsp_o hx24_o hx27_o hx28_o hpres_o => ?_)) ?_
            · refine reaches_perm_from_2nd (hk rb_out hsp_o hx24_o hx27_o hx28_o hpres_o) ?_
              rw [Nat.sub_sub, Nat.add_comm (mallocPhysCost 68), ← Nat.succ_mul,
                  Nat.sub_sub, Nat.add_comm (mallocSlotsCost 68), ← Nat.succ_mul]
              exact Entails.rfl
            · have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
              simp only [hu64]
              sep_rw [hrow_merge]; sep_rw [hpoly_i]
              sep_rw [polySliceOwn_take_succ m.Block polysPtr (constPolysToPolys cp34Polys) hi_len]
              refine Entails.trans ?_ (sepConj_elim_right roSlice _); dsimp only [roSlice]; sep_perm
      · exfalso
        have hsub1 : BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [hsub1] at hbr_grow
        have hne34 : BitVec.ofNat 64 i ≠ 34#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change i = 34 at ht; omega
        simp [hne34] at hbr_grow

/-- `N = 34` basis path (`0x099c .. 0x0a58 -> 0x0a5c -> 0x0ae8`). -/
theorem basis_case_n34
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro193 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn34 : ys.length = 34) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x99c)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗
       frameR) postGoal := by
  have hcostP : mallocPhysCost 816 + 34 * mallocPhysCost 68 + mallocPhysCost 68 ≤ basisMaxPhysCost ys.length := by
    rw [hn34]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 816 + 34 * mallocSlotsCost 68 + mallocSlotsCost 68 ≤ basisMaxSlotsCost ys.length := by
    rw [hn34]; dsimp [basisMaxSlotsCost]; omega
  have h370_split : ptsToUninit (sp' + 0x370#64) 24 =
      (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToUninit (sp' + 0x378#64) 8 ∗ ptsToUninit (sp' + 0x380#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        bv_add_ofNat_add sp' 0x370 8, bv_add_ofNat_add sp' 0x378 8]
  rw [h370_split]
  have hrb : rb = { rb with sp := sp', x24 := 34#64, x27 := 24#64, x28 := ptVecPtr } := by
    rw [hn34] at hx24; clear hv9 hv10 hd11 hx29; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  have hpres0 : X29SimdPres rb0 { rb with sp := sp', x24 := 34#64, x27 := 24#64, x28 := ptVecPtr } :=
    ⟨hx29, hv9, hv10, hd11⟩
  have _v1 := hpl.ven_next_chunk 0x99c (by decide)
  have _v2 := hpl.ven_next_chunk 0x9a8 (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres0 ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  have _hp := pure_alloc_const 816 8 physAt584 slotsAt584 (by decide) (by omega) (by omega)
  have hall := hdeps.alloc_ok physAt584 slotsAt584
  sym_call hall
  refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun polysPtr hp_eq ⟨hp_ne, hp_al16, _, hp_bnd_raw⟩ => ?_
  rw [hp_eq] at *; clear hp_eq
  have _hsz : (BitVec.zeroExtend 64 (BitVec.truncate 32 816#64)).toNat = 816 := rfl
  try rw [_hsz] at hp_bnd_raw
  try rw [_hsz]
  clear _hsz
  have hp_bnd : polysPtr.toNat + 816 ≤ 2 ^ 64 := (by omega); clear hp_bnd_raw
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hp_ne hbr_oom
  · sym_steps to 0xa00
    have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
    have hbasis34 : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp34Polys := by
      unfold completeBasisPolys; rw [enumeratePts_length, hn34]; rfl
    let loopFrame34 : SepProp :=
      m.Block polysPtr 816 ∗
      ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
      ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
      ptsToUninit (sp' + 0x360#64) 16 ∗
      ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
      frameR
    refine reaches_perm_from_2nd
      (basis_loop_34 m hpl hcode hro193 hdeps sp' ptVecPtr polysPtr rb0 postGoal hsp_align hp_bnd
        34 0 (physAt584 - mallocPhysCost 816) (slotsAt584 - mallocSlotsCost 816) loopFrame34 _
        (by decide) rfl (by omega) (by omega)
        rfl rfl rfl (by dsimp only; rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm) rfl rfl rfl rfl hpres2.congr
        (fun rb_out hsp_o hx24_o hx27_o hx28_o hpres_o => ?_))
      (by simp only [hu64, List.take_zero, PolySliceOwn, Nat.mul_zero, Nat.reduceMul,
            Carbon.emp_sepConj, BitVec.add_zero,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 34#64) = 34#64 from rfl]
          dsimp only [loopFrame34]; sep_perm)
    refine reaches_perm_from_2nd
      (exit_a5c_to_ae8 m hpl hcode hdeps sp' ptVecPtr polysPtr ys j
        (physAt584 - mallocPhysCost 816 - 34 * mallocPhysCost 68)
        (slotsAt584 - mallocSlotsCost 816 - 34 * mallocSlotsCost 68)
        physAt584 slotsAt584 rb0 rb_out frameR postGoal
        (by omega) (by omega) hsp_align hp_ne (by omega) (by rw [hn34]; exact hp_bnd)
        (by rw [hn34] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn34] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn34] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn34] at *; simp only [Nat.reduceMul] at *; omega)
        hsp_o (by rw [hn34]; exact hx24_o) hx27_o hx28_o hpres_o hk_sum)
      (by dsimp only [loopFrame34]; rw [hbasis34, hn34]; simp only [Nat.reduceMul]; sep_perm)

/-! ## 2. `N = 36` (`0x0754 .. 0x0810 -> 0x0a5c`) -/

set_option maxRecDepth 16384 in
private theorem atom194_len : atom194.bytes.length = atom194.size := rfl

private theorem cp36_lens :
    ∀ p ∈ constPolysToPolys cp36Polys, p.coefficients.length = 36 := by decide

set_option maxRecDepth 16384 in
private theorem atom194_eq_cp36 :
    atom194.bytes =
      ((constPolysToPolys cp36Polys).map (fun p => gf16ListLeBytes p.coefficients)).flatten := rfl

private theorem cp36_length : (constPolysToPolys cp36Polys).length = 36 := rfl

private theorem row36_facts {i : Nat} (hi' : i < (constPolysToPolys cp36Polys).length) :
    let off := 72 * i
    let w0 := word128OfBytesLE atom194.bytes off
    let w1 := word128OfBytesLE atom194.bytes (off + 16)
    let w2 := word128OfBytesLE atom194.bytes (off + 32)
    let w3 := word128OfBytesLE atom194.bytes (off + 48)
    let w4 := word64OfBytesLE atom194.bytes (off + 64)
    let p := (constPolysToPolys cp36Polys)[i]'hi'
    (atom194.bytes.drop off).take 32 = leBytes128 w0 ++ leBytes128 w1 ∧
    (atom194.bytes.drop (off + 32)).take 32 = leBytes128 w2 ++ leBytes128 w3 ∧
    (atom194.bytes.drop (off + 64)).take 8 = leBytes64 w4 ∧
    (leBytes128 w0 ++ leBytes128 w1) ++ ((leBytes128 w2 ++ leBytes128 w3) ++ leBytes64 w4) =
      gf16ListLeBytes p.coefficients ∧
    p.coefficients.length = 36 := by
  have hi : i < 36 := cp36_length ▸ hi'
  have hp_len : ((constPolysToPolys cp36Polys)[i]'hi').coefficients.length = 36 :=
    cp36_lens _ (List.getElem_mem hi')
  have hlen : atom194.bytes.length = 2592 := atom194_len
  have hw0 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i)
    (by rw [hlen]; omega)).symm
  have hw1 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i + 16)
    (by rw [hlen]; omega)).symm
  have hw2 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i + 32)
    (by rw [hlen]; omega)).symm
  have hw3 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i + 48)
    (by rw [hlen]; omega)).symm
  have hw4 := (leBytes64_word64OfBytesLE (xs := atom194.bytes) (off := 72 * i + 64)
    (by rw [hlen]; omega)).symm
  have hb01 : (atom194.bytes.drop (72 * i)).take 32 =
      leBytes128 (word128OfBytesLE atom194.bytes (72 * i)) ++
      leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 16)) := by
    rw [← hw0, ← hw1, ← List.drop_drop, ← List.take_add]
  have hb23 : (atom194.bytes.drop (72 * i + 32)).take 32 =
      leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 32)) ++
      leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 48)) := by
    rw [← hw2, ← hw3, show 72 * i + 48 = (72 * i + 32) + 16 by omega]
    simp only [← List.drop_drop, ← List.take_add]
  have hrow72 : (atom194.bytes.drop (72 * i)).take 72 =
      gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi').coefficients := by
    rw [atom194_eq_cp36]
    exact flatten_row_slice (fun p => gf16ListLeBytes p.coefficients) 72
      (constPolysToPolys cp36Polys)
      (fun q hq => by rw [gf16ListLeBytes_length, cp36_lens q hq]) hi'
  have hcat :
      (leBytes128 (word128OfBytesLE atom194.bytes (72 * i)) ++
       leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 16))) ++
      ((leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 32)) ++
        leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 48))) ++
       leBytes64 (word64OfBytesLE atom194.bytes (72 * i + 64))) =
      gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi').coefficients := by
    rw [← hb01, ← hb23, ← hw4, show 72 * i + 64 = (72 * i + 32) + 32 by omega]
    simp only [← List.drop_drop, ← List.take_add]
    exact hrow72
  exact ⟨hb01, hb23, hw4, hcat, hp_len⟩

set_option maxHeartbeats 400000 in
private theorem basis_loop_36
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro194 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr : BitVec 64) (rb0 : MachineRegs)
    (postGoal : BitVec 64 → SepProp)
    (hsp_align : sp'.toNat % 16 = 0)
    (hp_bnd : polysPtr.toNat + 864 ≤ 2 ^ 64) :
    ∀ (rem i pCur sCur : Nat) (frameR : SepProp) (rb : MachineRegs),
      1 ≤ rem → i + rem = 36 →
      rem * mallocPhysCost 72 ≤ pCur →
      rem * mallocSlotsCost 72 ≤ sCur →
      rb.sp = sp' →
      rb.x19 = polysPtr →
      rb.x20 = BitVec.ofNat 64 (24 * i) →
      rb.x21 = pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) →
      rb.x22 = BitVec.ofNat 64 (i + 1) →
      rb.x24 = 36#64 → rb.x27 = 24#64 → rb.x28 = ptVecPtr →
      X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x24 = 36#64 → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xa5c)
          (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
           ptsToU64 (sp' + 0x370#64) .full 36#64 ∗
           ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
           ptsToU64 (sp' + 0x380#64) .full 36#64 ∗
           PolySliceOwn m.Block polysPtr .full (constPolysToPolys cp36Polys) ∗
           m.Heap (pCur - rem * mallocPhysCost 72) (sCur - rem * mallocSlotsCost 72) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x7b8)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0x370#64) .full 36#64 ∗
         ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 i) ∗
         PolySliceOwn m.Block polysPtr .full ((constPolysToPolys cp36Polys).take i) ∗
         ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
         m.Heap pCur sCur ∗
         frameR) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i pCur sCur frameR rb _ hsum hp_cur hs_cur hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28 hpres hk
    have hi36 : i < 36 := by omega
    have hp72 : mallocPhysCost 72 ≤ pCur := by rw [Nat.succ_mul] at hp_cur; omega
    have hs72 : mallocSlotsCost 72 ≤ sCur := by rw [Nat.succ_mul] at hs_cur; omega
    have hrb : rb = { rb with
        sp := sp', x19 := polysPtr, x20 := BitVec.ofNat 64 (24 * i),
        x21 := pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i),
        x22 := BitVec.ofNat 64 (i + 1), x24 := 36#64, x27 := 24#64, x28 := ptVecPtr } := by
      cases rb
      dsimp only at hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28
      subst hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28; rfl
    rw [hrb]; clear hrb hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28
    have _v1 := hpl.ven_next_chunk 0x7b8 (by decide)
    have _v2 := hpl.ven_next_chunk 0x7c4 (by decide)
    sym_call hdeps.shim_ok
    refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
    clear ‹CalleeSavedPreserved _ _›
    sym_steps
    have _hp := pure_alloc_const 72 2 pCur sCur (by decide) hp72 hs72
    have hall := hdeps.alloc_ok pCur sCur
    sym_call hall
    refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
    clear ‹CalleeSavedPreserved _ _›
    refine reaches_pull_alloc4 fun rowPtr hrow_eq ⟨hrow_ne, _hal16, _, hrow_bnd_raw⟩ => ?_
    rw [hrow_eq] at *; clear hrow_eq
    have _hsz : (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat = 72 := rfl
    try rw [_hsz] at hrow_bnd_raw
    try rw [_hsz]
    clear _hsz
    have hrow_bnd : rowPtr.toNat + 72 ≤ 2 ^ 64 := (by omega); clear hrow_bnd_raw
    sym_branch hbr_oom
    · exfalso; simp at hbr_oom; exact hrow_ne hbr_oom
    · have hi_len : i < (constPolysToPolys cp36Polys).length := cp36_length.symm ▸ hi36
      rcases row36_facts hi_len with ⟨hb01, hb23, hb4, hrow_cat, hplen36⟩
      let w0 := word128OfBytesLE atom194.bytes (72 * i)
      let w1 := word128OfBytesLE atom194.bytes (72 * i + 16)
      let w2 := word128OfBytesLE atom194.bytes (72 * i + 32)
      let w3 := word128OfBytesLE atom194.bytes (72 * i + 48)
      let w4 := word64OfBytesLE atom194.bytes (72 * i + 64)
      have hd01 := Entails.trans hro194 (ro_pair128 pl (72 * i) w0 w1 (by change 72 * i + 32 ≤ 2592; omega) rfl atom194_len hb01)
      have hd23 := Entails.trans hro194 (ro_pair128 pl (72 * i + 32) w2 w3 (by change 72 * i + 32 + 32 ≤ 2592; omega) rfl atom194_len hb23)
      have hd4 := Entails.trans hro194 (ro_u64 pl (72 * i + 64) w4 (by change 72 * i + 64 + 8 ≤ 2592; omega) rfl atom194_len hb4)
      let roSlice :=
        ptsTo (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i)) .discarded (leBytes128 w0 ++ leBytes128 w1) ∗
        ptsTo (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i + 32)) .discarded (leBytes128 w2 ++ leBytes128 w3) ∗
        ptsToU64 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i + 64)) .discarded w4
      have hdup : ctx ⊢ ctx ∗ roSlice := by
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ ?_)
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hd01 ?_)
        exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hd23 hd4)
      refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
      rw [sepConj_assoc]
      have hrow_split : ptsToUninit rowPtr 72 =
          (ptsToUninit rowPtr 32 ∗ ptsToUninit (rowPtr + 0x20#64) 32 ∗ ptsToUninit (rowPtr + 0x40#64) 8) := by
        rw [show (72 : Nat) = 32 + (32 + 8) from rfl,
            ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            bv_add_ofNat_add rowPtr 0x20 32]
      rw [hrow_split]
      dsimp only [roSlice]
      sym_steps
      sym_branch hbr_grow
      · have hpolys_split :
            ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
            (ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
             ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i + 16)) 8 ∗
             ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
          rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega),
              bv_add_ofNat_add, bv_add_ofNat_add,
              show 24 * i + 16 + 8 = 24 * (i + 1) by omega]
        rw [hpolys_split]
        sym_steps
        have hrow_merge :
            (ptsTo rowPtr .full (leBytes128 w0 ++ leBytes128 w1) ∗
             ptsTo (rowPtr + 0x20#64) .full (leBytes128 w2 ++ leBytes128 w3) ∗
             ptsTo (rowPtr + 0x40#64) .full (leBytes64 w4)) =
            ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi_len).coefficients) := by
          have hl01 : (leBytes128 w0 ++ leBytes128 w1).length = 32 := by simp
          have hl23 : (leBytes128 w2 ++ leBytes128 w3).length = 32 := by simp
          have hl4 : (leBytes64 w4).length = 8 := by simp
          have happ1 := ptsTo_append (addr := rowPtr + 0x20#64) (dq := .full)
            (bs1 := leBytes128 w2 ++ leBytes128 w3) (bs2 := leBytes64 w4) (by rw [hl23, hl4]; decide)
          have happ0 := ptsTo_append (addr := rowPtr) (dq := .full)
            (bs1 := leBytes128 w0 ++ leBytes128 w1)
            (bs2 := (leBytes128 w2 ++ leBytes128 w3) ++ leBytes64 w4)
            (by rw [hl01, List.length_append, hl23, hl4]; decide)
          rw [hl23] at happ1; rw [hl01] at happ0
          have ha64 : rowPtr + 0x40#64 = (rowPtr + 0x20#64) + 32#64 :=
            (bv_add_ofNat_add rowPtr 0x20 32).symm
          rw [ha64, ← happ1, ← happ0, hrow_cat]
        have hslot_bnd : (polysPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
          have h24i : (BitVec.ofNat 64 (24 * i)).toNat = 24 * i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, h24i, Nat.mod_eq_of_lt (by omega)]; omega
        have hpoly_i :
            (ptsTo (polysPtr + BitVec.ofNat 64 (24 * i)) .full (leBytes64 36#64 ++ leBytes64 rowPtr) ∗
             ptsTo (polysPtr + BitVec.ofNat 64 (24 * i + 16)) .full (leBytes64 36#64) ∗
             ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi_len).coefficients) ∗
             m.Block rowPtr 72) ⊢
            PolyOwn m.Block (polysPtr + BitVec.ofNat 64 (24 * i)) .full
              ((constPolysToPolys cp36Polys)[i]'hi_len) := by
          rw [ptsTo_u64_pair, sepConj_assoc, ← bv_add_ofNat_add polysPtr (24 * i) 16]
          exact polyOwn_of_exact m.Block _ rowPtr _ 36 hplen36 (by decide) (by decide)
            hslot_bnd hrow_ne (by omega) hrow_bnd
        have hadd_i2 : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 2) :=
          (@BitVec.ofNat_add 64 (i + 1) 1).symm
        sym_branch hbr_done
        · rcases rem' with _ | rem2
          · have hi35 : i = 35 := by omega
            subst hi35
            refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl hpres2.congr) ?_
            have htake36 : (constPolysToPolys cp36Polys).take 36 = constPolysToPolys cp36Polys :=
              List.take_of_length_le (by decide)
            have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
            simp only [Nat.mul_zero, ptsToUninit_zero, hu64]
            sep_rw [hrow_merge]; sep_rw [hpoly_i]
            sep_rw [polySliceOwn_take_succ m.Block polysPtr (constPolysToPolys cp36Polys) hi_len]
            rw [htake36, Nat.one_mul, Nat.one_mul]
            refine Entails.trans ?_ (sepConj_elim_right roSlice _); dsimp only [roSlice]; sep_perm
          · exfalso
            rw [hadd_i2] at hbr_done
            have hne37 : BitVec.ofNat 64 (i + 2) ≠ 37#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
              change i + 2 = 37 at ht; omega
            simp [hne37] at hbr_done
        · rcases rem' with _ | rem2
          · exfalso
            have hi35 : i = 35 := by omega
            subst hi35; simp at hbr_done
          · refine reaches_perm_from_2nd
              (ih (i + 1) (pCur - mallocPhysCost 72) (sCur - mallocSlotsCost 72) frameR _
                (by omega) (by omega)
                (by rw [Nat.succ_mul] at hp_cur; omega)
                (by rw [Nat.succ_mul] at hs_cur; omega)
                rfl rfl
                (by rw [← BitVec.ofNat_add]; rfl)
                rfl
                hadd_i2 rfl rfl rfl hpres2.congr
                (fun rb_out hsp_o hx24_o hx27_o hx28_o hpres_o => ?_)) ?_
            · refine reaches_perm_from_2nd (hk rb_out hsp_o hx24_o hx27_o hx28_o hpres_o) ?_
              rw [Nat.sub_sub, Nat.add_comm (mallocPhysCost 72), ← Nat.succ_mul,
                  Nat.sub_sub, Nat.add_comm (mallocSlotsCost 72), ← Nat.succ_mul]
              exact Entails.rfl
            · have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
              simp only [hu64]
              sep_rw [hrow_merge]; sep_rw [hpoly_i]
              sep_rw [polySliceOwn_take_succ m.Block polysPtr (constPolysToPolys cp36Polys) hi_len]
              refine Entails.trans ?_ (sepConj_elim_right roSlice _); dsimp only [roSlice]; sep_perm
      · exfalso
        have hsub1 : BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [hsub1] at hbr_grow
        have hne36 : BitVec.ofNat 64 i ≠ 36#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change i = 36 at ht; omega
        simp [hne36] at hbr_grow

/-- `N = 36` basis path (`0x0754 .. 0x0810 -> 0x0a5c -> 0x0ae8`). -/
theorem basis_case_n36
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro194 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn36 : ys.length = 36) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x754)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗
       frameR) postGoal := by
  have hcostP : mallocPhysCost 864 + 36 * mallocPhysCost 72 + mallocPhysCost 72 ≤ basisMaxPhysCost ys.length := by
    rw [hn36]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 864 + 36 * mallocSlotsCost 72 + mallocSlotsCost 72 ≤ basisMaxSlotsCost ys.length := by
    rw [hn36]; dsimp [basisMaxSlotsCost]; omega
  have h370_split : ptsToUninit (sp' + 0x370#64) 24 =
      (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToUninit (sp' + 0x378#64) 8 ∗ ptsToUninit (sp' + 0x380#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        bv_add_ofNat_add sp' 0x370 8, bv_add_ofNat_add sp' 0x378 8]
  rw [h370_split]
  have hrb : rb = { rb with sp := sp', x24 := 36#64, x27 := 24#64, x28 := ptVecPtr } := by
    rw [hn36] at hx24; clear hv9 hv10 hd11 hx29; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  have hpres0 : X29SimdPres rb0 { rb with sp := sp', x24 := 36#64, x27 := 24#64, x28 := ptVecPtr } :=
    ⟨hx29, hv9, hv10, hd11⟩
  have _v1 := hpl.ven_next_chunk 0x754 (by decide)
  have _v2 := hpl.ven_next_chunk 0x760 (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres0 ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  have _hp := pure_alloc_const 864 8 physAt584 slotsAt584 (by decide) (by omega) (by omega)
  have hall := hdeps.alloc_ok physAt584 slotsAt584
  sym_call hall
  refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun polysPtr hp_eq ⟨hp_ne, hp_al16, _, hp_bnd_raw⟩ => ?_
  rw [hp_eq] at *; clear hp_eq
  have _hsz : (BitVec.zeroExtend 64 (BitVec.truncate 32 864#64)).toNat = 864 := rfl
  try rw [_hsz] at hp_bnd_raw
  try rw [_hsz]
  clear _hsz
  have hp_bnd : polysPtr.toNat + 864 ≤ 2 ^ 64 := (by omega); clear hp_bnd_raw
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hp_ne hbr_oom
  · sym_steps to 0x7b8
    have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
    have hbasis36 : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp36Polys := by
      unfold completeBasisPolys; rw [enumeratePts_length, hn36]; rfl
    let loopFrame36 : SepProp :=
      m.Block polysPtr 864 ∗
      ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
      ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
      ptsToUninit (sp' + 0x360#64) 16 ∗
      ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
      frameR
    refine reaches_perm_from_2nd
      (basis_loop_36 m hpl hcode hro194 hdeps sp' ptVecPtr polysPtr rb0 postGoal hsp_align hp_bnd
        36 0 (physAt584 - mallocPhysCost 864) (slotsAt584 - mallocSlotsCost 864) loopFrame36 _
        (by decide) rfl (by omega) (by omega)
        rfl rfl rfl (by dsimp only; rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm) rfl rfl rfl rfl hpres2.congr
        (fun rb_out hsp_o hx24_o hx27_o hx28_o hpres_o => ?_))
      (by simp only [hu64, List.take_zero, PolySliceOwn, Nat.mul_zero, Nat.reduceMul,
            Carbon.emp_sepConj, BitVec.add_zero,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 36#64) = 36#64 from rfl]
          dsimp only [loopFrame36]; sep_perm)
    refine reaches_perm_from_2nd
      (exit_a5c_to_ae8 m hpl hcode hdeps sp' ptVecPtr polysPtr ys j
        (physAt584 - mallocPhysCost 864 - 36 * mallocPhysCost 72)
        (slotsAt584 - mallocSlotsCost 864 - 36 * mallocSlotsCost 72)
        physAt584 slotsAt584 rb0 rb_out frameR postGoal
        (by omega) (by omega) hsp_align hp_ne (by omega) (by rw [hn36]; exact hp_bnd)
        (by rw [hn36] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn36] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn36] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn36] at *; simp only [Nat.reduceMul] at *; omega)
        hsp_o (by rw [hn36]; exact hx24_o) hx27_o hx28_o hpres_o hk_sum)
      (by dsimp only [loopFrame36]; rw [hbasis36, hn36]; simp only [Nat.reduceMul]; sep_perm)

end Tables34And36

end LibsignalBinary.Proofs.Spqr.PolyNextChunkTables34_36
