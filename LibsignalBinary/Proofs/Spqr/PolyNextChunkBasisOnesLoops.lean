/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Scalar & 4-Wide `ones` Sub-Loops (`PolyNextChunkBasisOnesLoops`)

Verifies the scalar tail loop (`0x1200 .. 0x122c`) and 4-wide NEON gather/interleave loop
(`0x11a8 .. 0x1200`) for general-`N` `ones` construction in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesLoops

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_emp
  ptsTo_append ptsTo_nil ptsToUninit_add ptsToUninit_zero
  simdStoreRegsBytes encodeSimdSizedPure
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (ptListLeBytes ptListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom ptListLeBytes_cons ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (lsl2_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (enumeratePts_length d11To15)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add pack4h pack8h st2_4h_bytes_eq
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (
  enumeratePts_append list_split4 reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (X29SimdPres)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (
  completeOnes completeOnes_length completeOnes_append
  gather4h_trunc64_eq pt4_ptsTo_split
)

/-! ## 3. Scalar, 4-Wide NEON, & 16-Wide NEON `ones` Sub-Loops -/

section SubLoops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

/-- Scalar `ones` tail loop (`0x1218 .. 0x1228 -> 0x122c`). -/
private theorem ones_scalar_loop
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr onesPtr : BitVec 64) (n : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536)
    (_hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (_ho_bnd : onesPtr.toNat + 4 * n ≤ 2 ^ 64) :
    ∀ (ysRem : List GF16) (cur : Nat) (frameR : SepProp) (rb : MachineRegs),
      ysRem ≠ [] → cur + ysRem.length = n →
      rb.x8 = BitVec.ofNat 64 ysRem.length →
      rb.x9 = (onesPtr + BitVec.ofNat 64 (4 * cur)) + 2#64 →
      rb.x10 = ptVecPtr + BitVec.ofNat 64 (4 * cur) →
      rb.x15.truncate 16 = 1#16 →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 →
        rb_out.x24 = rb.x24 → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = rb.x28 → rb_out.simd = rb.simd →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x122c)
          (ctx ∗ regsOwn rb_out ∗
           ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (completeOnes cur ysRem.length)) ∗
           ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1218)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) (4 * ysRem.length) ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
         frameR) postGoal := by
  intro ysRem
  induction ysRem with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons y0 tail ih =>
    intro cur frameR rb _ hsum hx8 hx9 hx10 hx15 hk
    simp only [List.length_cons] at hsum hx8 ⊢
    have hpt_split :
        ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
          (ptListLeBytes (PolyEncoder.enumeratePts cur (y0 :: tail))) =
        (ptsToU16 (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full (BitVec.ofNat 16 cur) ∗
         ptsToU16 ((ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 2#64) .full y0.value ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 1))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (cur + 1) tail))) := by
      dsimp only [PolyEncoder.enumeratePts, GF16.new]
      rw [ptListLeBytes_cons]
      have hl4 : (leBytes16 (BitVec.ofNat 16 cur) ++ leBytes16 y0.value).length = 4 := rfl
      have ha0 := ptsTo_append (addr := ptVecPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := leBytes16 (BitVec.ofNat 16 cur) ++ leBytes16 y0.value)
        (bs2 := ptListLeBytes (PolyEncoder.enumeratePts (cur + 1) tail))
        (by rw [hl4, ptListLeBytes_length, enumeratePts_length]; omega)
      have ha1 := ptsTo_append (addr := ptVecPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := leBytes16 (BitVec.ofNat 16 cur)) (bs2 := leBytes16 y0.value) (by change 2 + 2 ≤ 2 ^ 64; decide)
      rw [ha0, hl4, bv_add_ofNat_add ptVecPtr (4 * cur) 4, show 4 * cur + 4 = 4 * (cur + 1) by omega, ha1]
      dsimp only [ptsToU16]; rw [sepConj_assoc]; rfl
    have ho_split :
        ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) (4 * (tail.length + 1)) =
        (ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) 2 ∗
         ptsToUninit ((onesPtr + BitVec.ofNat 64 (4 * cur)) + 2#64) 2 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (cur + 1))) (4 * tail.length)) := by
      rw [show 4 * (tail.length + 1) = (2 + 2) + 4 * tail.length by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by decide),
          bv_add_ofNat_add onesPtr (4 * cur) 4, show 4 * cur + 4 = 4 * (cur + 1) by omega, sepConj_assoc]
    rw [hpt_split, ho_split]
    have hrb : rb = { rb with
        x8 := BitVec.ofNat 64 (tail.length + 1),
        x9 := (onesPtr + BitVec.ofNat 64 (4 * cur)) + 2#64,
        x10 := ptVecPtr + BitVec.ofNat 64 (4 * cur) } := by
      cases rb; dsimp only at hx8 hx9 hx10; subst hx8 hx9 hx10; rfl
    rw [hrb]; clear hrb hx8 hx9 hx10
    generalize hoCur : onesPtr + BitVec.ofNat 64 (4 * cur) = oCur
    sym_steps
    subst hoCur
    have hx8_sub : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hw11_tr : (BitVec.zeroExtend 64 (BitVec.ofNat 16 cur)).truncate 16 = BitVec.ofNat 16 cur := by
      apply BitVec.eq_of_toNat_eq; simp
    have hw15_tr : BitVec.truncate 16 ((rb.x15.truncate 32).zeroExtend 64) = 1#16 := by
      rw [← hx15]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]
    have ho_one :
        (ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full (leBytes16 (BitVec.ofNat 16 cur)) ∗
         ptsTo ((onesPtr + BitVec.ofNat 64 (4 * cur)) + 2#64) .full (leBytes16 1#16) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * (cur + 1))) .full
           (ptListLeBytes (completeOnes (cur + 1) tail.length))) =
        ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full
          (ptListLeBytes (completeOnes cur (tail.length + 1))) := by
      dsimp only [completeOnes, GF16.new, GF16.ONE]
      rw [ptListLeBytes_cons]
      have hl4 : (leBytes16 (BitVec.ofNat 16 cur) ++ leBytes16 1#16).length = 4 := rfl
      have ha0 := ptsTo_append (addr := onesPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := leBytes16 (BitVec.ofNat 16 cur) ++ leBytes16 1#16)
        (bs2 := ptListLeBytes (completeOnes (cur + 1) tail.length))
        (by rw [hl4, ptListLeBytes_length, completeOnes_length]; omega)
      have ha1 := ptsTo_append (addr := onesPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := leBytes16 (BitVec.ofNat 16 cur)) (bs2 := leBytes16 1#16) (by change 2 + 2 ≤ 2 ^ 64; decide)
      rw [ha0, hl4, bv_add_ofNat_add onesPtr (4 * cur) 4, show 4 * cur + 4 = 4 * (cur + 1) by omega, ha1]
      rw [sepConj_assoc]; rfl
    sym_branch hbr_more
    · rcases tail with _ | ⟨y1, tail'⟩
      · exfalso; simp at hbr_more
      · refine reaches_perm_from_2nd
          (ih (cur + 1)
            (ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full (leBytes16 (BitVec.ofNat 16 cur)) ∗
             ptsTo ((onesPtr + BitVec.ofNat 64 (4 * cur)) + 2#64) .full (leBytes16 1#16) ∗
             ptsToU16 (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full (BitVec.ofNat 16 cur) ∗
             ptsToU16 ((ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 2#64) .full y0.value ∗
             frameR)
            _ (List.cons_ne_nil _ _) (by omega)
            hx8_sub
            (by dsimp only
                rw [bv_add_ofNat_add onesPtr (4 * cur) 6,
                    bv_add_ofNat_add onesPtr (4 * (cur + 1)) 2]
                exact congrArg (fun k => onesPtr + BitVec.ofNat 64 k) (by omega))
            (by dsimp only; exact congrArg (fun k => ptVecPtr + BitVec.ofNat 64 k) (by omega))
            hx15
            (fun rb_out hsp h29 h24 h25 h26 h27 h28 hsimd => ?_))
          (by rw [hw11_tr, hx15]; sep_perm)
        refine reaches_perm_from_2nd
          (hk rb_out hsp h29 h24 h25 h26 h27 h28 hsimd)
          (by sep_rw [ho_one]; sep_rw [hpt_split.symm]; sep_perm)
    · rcases tail with _ | ⟨y1, tail'⟩
      · refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        have ho_nil : ptsTo (onesPtr + BitVec.ofNat 64 (4 * (cur + 1))) .full
            (ptListLeBytes (completeOnes (cur + 1) 0)) = emp := ptsTo_nil _ _
        have ho_one0 := ho_one
        rw [List.length_nil, ho_nil, sepConj_emp] at ho_one0
        have hpt_nil := hpt_split
        rw [show ptListLeBytes (PolyEncoder.enumeratePts (cur + 1) []) = [] from rfl,
            ptsTo_nil, sepConj_emp] at hpt_nil
        rw [hw11_tr, hx15, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
        sep_rw [ho_one0]; sep_rw [hpt_nil.symm]; sep_perm
      · exfalso
        rw [List.length_cons] at hbr_more hsum
        have hne1 : BitVec.ofNat 64 (tail'.length + 1 + 1) ≠ 1#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change tail'.length + 1 + 1 = 1 at ht; omega
        simp [hne1] at hbr_more

/-- Entry wrapper at `0x1200 .. 0x122c` for the scalar `ones` loop. -/
theorem ones_scalar_from_1200
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (sp' ptVecPtr onesPtr : BitVec 64) (ysRem : List GF16) (cur n : Nat)
    (frameR : SepProp) (rb : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hsp_align : sp'.toNat % 16 = 0)
    (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (ho_bnd : onesPtr.toNat + 4 * n ≤ 2 ^ 64)
    (hne : ysRem ≠ []) (hsum : cur + ysRem.length = n)
    (hsp : rb.sp = sp') (hx8 : rb.x8 = BitVec.ofNat 64 cur)
    (hx15 : rb.x15.truncate 16 = 1#16)
    (hx24 : rb.x24 = onesPtr) (hx28 : rb.x28 = ptVecPtr)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x29 = rb.x29 →
      rb_out.x24 = onesPtr → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
      rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr → rb_out.simd = rb.simd →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x122c)
        (ctx ∗ regsOwn rb_out ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (completeOnes cur ysRem.length)) ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1200)
      (ctx ∗ regsOwn rb ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) (4 * ysRem.length) ∗
       ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
         (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
       frameR) postGoal := by
  have hrb : rb = { rb with
      sp := sp', x8 := BitVec.ofNat 64 cur, x24 := onesPtr, x28 := ptVecPtr } := by
    cases rb; dsimp only at hsp hx8 hx24 hx28; subst hsp hx8 hx24 hx28; rfl
  rw [hrb]; clear hrb hsp hx8 hx24 hx28
  have hlsl2 : (BitVec.ofNat 64 cur) <<< 2 = BitVec.ofNat 64 (4 * cur) := lsl2_ofNat_eq (by omega)
  have hsub_n : BitVec.ofNat 64 n - BitVec.ofNat 64 cur = BitVec.ofNat 64 ysRem.length := by
    rw [← hsum, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 cur), BitVec.add_sub_cancel]
  sym_steps to 0x1218
  refine reaches_perm_from_2nd
    (ones_scalar_loop hcode ptVecPtr onesPtr n postGoal hn hpt_bnd ho_bnd ysRem cur
      (ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗ frameR) _ hne hsum
      hsub_n (by rw [hlsl2]) (by rw [hlsl2]) hx15
      (fun rb_out hsp h29 h24 h25 h26 h27 h28 hsimd => ?_))
    (by sep_perm)
  refine reaches_perm_from_2nd (hk rb_out hsp h29 h24 h25 h26 h27 h28 hsimd) (by sep_perm)

private theorem st2_4h_mregs_5_eq {r : MachineRegs}
    (x0 x1 x2 x3 : BitVec 16)
    (hv5 : r.simd.v5.truncate 64 = (pack4h x0 x1 x2 x3).truncate 64)
    (hv6 : r.simd.v6.truncate 64 = (pack4h 1#16 1#16 1#16 1#16).truncate 64) :
    leBytes64 ((simdInterleaveChunk false 1#2 2 5#5 r.readVReg128 5#5).truncate 64) ++
      leBytes64 ((simdInterleaveChunk false 1#2 2 5#5 r.readVReg128 6#5).truncate 64) =
      ptListLeBytes
        [ { x := ⟨x0⟩, y := ⟨1#16⟩ }, { x := ⟨x1⟩, y := ⟨1#16⟩ },
          { x := ⟨x2⟩, y := ⟨1#16⟩ }, { x := ⟨x3⟩, y := ⟨1#16⟩ } ] := by
  have h := st2_4h_bytes_eq 5#5 r.readVReg128 x0 x1 x2 x3 1#16 1#16 1#16 1#16 hv5 hv6
  simpa only [simdStoreRegsBytes, encodeSimdSizedPure, List.append_nil,
    show (5#5 : BitVec 5) + 1#5 = 6#5 from rfl] using h

set_option maxHeartbeats 400000 in
/-- 4-wide NEON `ones` loop (`0x11d0 .. 0x11fc -> 0x1200`). -/
private theorem ones_neon4_loop
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr onesPtr : BitVec 64) (n n4' : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hn4_le : n4' ≤ n)
    (_hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (_ho_bnd : onesPtr.toNat + 4 * n ≤ 2 ^ 64) :
    ∀ (blocks cur : Nat) (ysRem : List GF16) (frameR : SepProp) (rb : MachineRegs),
      1 ≤ blocks → cur + 4 * blocks = n4' → cur + ysRem.length = n →
      rb.x8 = BitVec.ofNat 64 n4' →
      rb.x9 = BitVec.ofNat 64 cur - BitVec.ofNat 64 n4' →
      rb.x10 = onesPtr + BitVec.ofNat 64 (4 * cur) →
      rb.x11 = ptVecPtr + BitVec.ofNat 64 (4 * cur) →
      rb.simd.v6 = pack4h 1#16 1#16 1#16 1#16 →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 →
        rb_out.x8 = BitVec.ofNat 64 n4' → rb_out.x15 = rb.x15 →
        rb_out.x24 = rb.x24 → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = rb.x28 →
        rb_out.simd.v6 = pack4h 1#16 1#16 1#16 1#16 →
        rb_out.simd.v8 = rb.simd.v8 → rb_out.simd.v9 = rb.simd.v9 →
        rb_out.simd.v10 = rb.simd.v10 → rb_out.simd.v11 = rb.simd.v11 →
        rb_out.simd.v12 = rb.simd.v12 → rb_out.simd.v13 = rb.simd.v13 →
        rb_out.simd.v14 = rb.simd.v14 → rb_out.simd.v15 = rb.simd.v15 →
        rb_out.simd.v16 = rb.simd.v16 → rb_out.simd.v17 = rb.simd.v17 →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1200)
          (ctx ∗ regsOwn rb_out ∗
           ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (completeOnes cur (n4' - cur))) ∗
           ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * n4')) (4 * (n - n4')) ∗
           ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x11d0)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) (4 * (n - cur)) ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
         frameR) postGoal := by
  intro blocks
  induction blocks with
  | zero => intro _ _ _ _ h1; omega
  | succ b' ih =>
    intro cur ysRem frameR rb _ hb_sum hys_sum hx8 hx9 hx10 hx11 hv6 hk
    obtain ⟨y0, y1, y2, y3, tail, hys_eq⟩ := list_split4 ysRem (by omega)
    subst hys_eq
    simp only [List.cons_append, List.nil_append, List.length_cons] at hys_sum ⊢
    let x0 := BitVec.ofNat 16 cur
    let x1 := BitVec.ofNat 16 (cur + 1)
    let x2 := BitVec.ofNat 16 (cur + 2)
    let x3 := BitVec.ofNat 16 (cur + 3)
    have hpt_split :
        ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
          (ptListLeBytes (PolyEncoder.enumeratePts cur (y0 :: y1 :: y2 :: y3 :: tail))) =
        (ptsToU64 (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full ((pack4h x0 y0.value x1 y1.value).truncate 64) ∗
         ptsToU32 (ptVecPtr + BitVec.ofNat 64 (4 * cur + 8)) .full (y2.value ++ x2) ∗
         ptsToU16 (ptVecPtr + BitVec.ofNat 64 (4 * cur + 12)) .full x3 ∗
         ptsToU16 (ptVecPtr + BitVec.ofNat 64 (4 * cur + 14)) .full y3.value ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 4))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (cur + 4) tail))) := by
      change ptsTo _ .full (ptListLeBytes (PolyEncoder.enumeratePts cur ([y0, y1, y2, y3] ++ tail))) = _
      rw [enumeratePts_append]
      have hl16 : (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])).length = 16 := rfl
      have happ := ptsTo_append (addr := ptVecPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3]))
        (bs2 := ptListLeBytes (PolyEncoder.enumeratePts (cur + 4) tail))
        (by rw [hl16, ptListLeBytes_length, enumeratePts_length]; omega)
      have henum4 : PolyEncoder.enumeratePts cur [y0, y1, y2, y3] =
          [ { x := ⟨x0⟩, y := y0 }, { x := ⟨x1⟩, y := y1 },
            { x := ⟨x2⟩, y := y2 }, { x := ⟨x3⟩, y := y3 } ] := by
        dsimp only [PolyEncoder.enumeratePts, GF16.new, x0, x1, x2, x3]
      rw [show ([y0, y1, y2, y3] : List GF16).length = 4 from rfl]
      rw [ptListLeBytes_append, happ, hl16, bv_add_ofNat_add,
          show 4 * cur + 16 = 4 * (cur + 4) by omega, henum4, pt4_ptsTo_split,
          bv_add_ofNat_add ptVecPtr (4 * cur) 8,
          bv_add_ofNat_add ptVecPtr (4 * cur) 12,
          bv_add_ofNat_add ptVecPtr (4 * cur) 14]
      simp only [sepConj_assoc]
    have ho_split :
        ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) (4 * (n - cur)) =
        (ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) 16 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (cur + 4))) (4 * (n - (cur + 4)))) := by
      rw [show 4 * (n - cur) = 16 + 4 * (n - (cur + 4)) by omega,
          ptsToUninit_add (by omega), bv_add_ofNat_add, show 4 * cur + 16 = 4 * (cur + 4) by omega]
    rw [hpt_split, ho_split]
    have hrb : rb = { rb with
        x8 := BitVec.ofNat 64 n4',
        x9 := BitVec.ofNat 64 cur - BitVec.ofNat 64 n4',
        x10 := onesPtr + BitVec.ofNat 64 (4 * cur),
        x11 := ptVecPtr + BitVec.ofNat 64 (4 * cur),
        simd := { rb.simd with v6 := pack4h 1#16 1#16 1#16 1#16 } } := by
      cases rb; rename_i simd; cases simd
      dsimp only at hx8 hx9 hx10 hx11 hv6; subst hx8 hx9 hx10 hx11 hv6; rfl
    rw [hrb]; clear hrb hx8 hx9 hx10 hx11 hv6
    dsimp only [ptsToU32]
    sym_steps
    simp only [BitVec.or_self]
    have hv5_g := gather4h_trunc64_eq x0 y0.value x1 y1.value x2 y2.value x3
    dsimp only at hv5_g
    have hx9_next : (BitVec.ofNat 64 cur - BitVec.ofNat 64 n4') + 4#64 =
        BitVec.ofNat 64 (cur + 4) - BitVec.ofNat 64 n4' := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 4 = 4#64 from rfl]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
    have ho4_eq :
        ptListLeBytes [ { x := ⟨x0⟩, y := ⟨1#16⟩ }, { x := ⟨x1⟩, y := ⟨1#16⟩ },
                        { x := ⟨x2⟩, y := ⟨1#16⟩ }, { x := ⟨x3⟩, y := ⟨1#16⟩ } ] =
          ptListLeBytes (completeOnes cur 4) := by
      dsimp only [completeOnes, GF16.new, GF16.ONE, x0, x1, x2, x3]
    have ho_join :
        (ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full (ptListLeBytes (completeOnes cur 4)) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * (cur + 4))) .full
           (ptListLeBytes (completeOnes (cur + 4) (n4' - (cur + 4))))) =
        ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full (ptListLeBytes (completeOnes cur (n4' - cur))) := by
      have hlen16 : (ptListLeBytes (completeOnes cur 4)).length = 16 := rfl
      have happ := ptsTo_append (addr := onesPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := ptListLeBytes (completeOnes cur 4))
        (bs2 := ptListLeBytes (completeOnes (cur + 4) (n4' - (cur + 4))))
        (by rw [hlen16, ptListLeBytes_length, completeOnes_length]; omega)
      rw [show n4' - cur = 4 + (n4' - (cur + 4)) by omega,
          completeOnes_append, ptListLeBytes_append, happ, hlen16,
          bv_add_ofNat_add, show 4 * cur + 16 = 4 * (cur + 4) by omega]
    sym_branch hbr_more
    · rcases b' with _ | b2
      · exfalso
        have hc4 : n4' = cur + 4 := by omega
        rw [hx9_next, hc4, BitVec.sub_self] at hbr_more; simp at hbr_more
      · refine reaches_perm_from_2nd
          (ih (cur + 4) tail
            (ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full (ptListLeBytes (completeOnes cur 4)) ∗
             ptsToU64 (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full ((pack4h x0 y0.value x1 y1.value).truncate 64) ∗
             ptsToU32 (ptVecPtr + BitVec.ofNat 64 (4 * cur + 8)) .full (y2.value ++ x2) ∗
             ptsToU16 (ptVecPtr + BitVec.ofNat 64 (4 * cur + 12)) .full x3 ∗
             ptsToU16 (ptVecPtr + BitVec.ofNat 64 (4 * cur + 14)) .full y3.value ∗
             frameR) _
            (by omega) (by omega) (by omega)
            rfl hx9_next
            (by dsimp only; exact congrArg (fun k => onesPtr + BitVec.ofNat 64 k) (by omega))
            (by dsimp only; exact congrArg (fun k => ptVecPtr + BitVec.ofNat 64 k) (by omega))
            rfl
            (fun rb_out hsp h29 hx8_o hx15_o h24 h25 h26 h27 h28 hv6_o hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17 => ?_))
          (by rw [st2_4h_mregs_5_eq x0 x1 x2 x3 hv5_g rfl, ho4_eq]; sep_perm)
        refine reaches_perm_from_2nd
          (hk rb_out hsp h29 hx8_o hx15_o h24 h25 h26 h27 h28 hv6_o hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17)
          (by dsimp only [ptsToU32] at hpt_split; sep_rw [ho_join]; sep_rw [hpt_split.symm]; dsimp only [List.cons_append, List.nil_append]; sep_perm)
    · rcases b' with _ | b2
      · have hc4 : n4' = cur + 4 := by omega
        refine reaches_perm_from_2nd
          (hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        rw [st2_4h_mregs_5_eq x0 x1 x2 x3 hv5_g rfl, ho4_eq,
            show n4' - cur = 4 by omega, hc4]
        dsimp only [ptsToU32] at hpt_split
        sep_rw [hpt_split.symm]; dsimp only [List.cons_append, List.nil_append]; sep_perm
      · exfalso
        have hlt_n4 : cur + 4 < n4' := by omega
        have hne_x9 : BitVec.ofNat 64 (cur + 4) - BitVec.ofNat 64 n4' ≠ 0#64 := by
          intro heq
          have h2 : BitVec.ofNat 64 (cur + 4) = BitVec.ofNat 64 n4' := by
            rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (cur + 4)) (BitVec.ofNat 64 n4'),
                heq, BitVec.zero_add]
          have ht := congrArg BitVec.toNat h2
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
        rw [hx9_next] at hbr_more; simp [hne_x9] at hbr_more

private theorem ite_elim_any {α : Type _} {P : Prop} (d : Decidable P) (t e v : α)
    (ht : P → t = v) (hf : ¬ P → e = v) :
    @ite α P d t e = v := by
  cases d with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact hf hnp

/-- Entry wrapper at `0x11a8 .. 0x1200 -> 0x122c` for 4-wide NEON + scalar tail. -/
theorem ones_neon4_from_11a8 {rb0 : MachineRegs}
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (sp' ptVecPtr onesPtr : BitVec 64) (ysRem : List GF16) (start n : Nat)
    (frameR : SepProp) (rb : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hsp_align : sp'.toNat % 16 = 0)
    (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (ho_bnd : onesPtr.toNat + 4 * n ≤ 2 ^ 64)
    (halign4 : start % 4 = 0) (hge5 : start + 5 ≤ n) (hsum : start + ysRem.length = n)
    (hsp : rb.sp = sp') (hx8 : rb.x8 = BitVec.ofNat 64 start)
    (hx15 : rb.x15.truncate 16 = 1#16)
    (hx24 : rb.x24 = onesPtr) (hx28 : rb.x28 = ptVecPtr)
    (hv6 : rb.simd.v6 = pack4h 1#16 1#16 1#16 1#16)
    (hv17 : rb.simd.v17 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)
    (hpres : X29SimdPres rb0 rb)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' →
      rb_out.x24 = onesPtr → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
      rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr →
      rb_out.simd.v6 = pack4h 1#16 1#16 1#16 1#16 →
      rb_out.simd.v17 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 →
      X29SimdPres rb0 rb_out →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x122c)
        (ctx ∗ regsOwn rb_out ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * start)) .full
           (ptListLeBytes (completeOnes start ysRem.length)) ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * start)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts start ysRem)) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x11a8)
      (ctx ∗ regsOwn rb ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * start)) (4 * (n - start)) ∗
       ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * start)) .full
         (ptListLeBytes (PolyEncoder.enumeratePts start ysRem)) ∗
       frameR) postGoal := by
  have hrb : rb = { rb with
      sp := sp', x8 := BitVec.ofNat 64 start, x24 := onesPtr, x28 := ptVecPtr,
      simd := { rb.simd with v6 := pack4h 1#16 1#16 1#16 1#16 } } := by
    cases rb; rename_i simd; cases simd
    dsimp only at hsp hx8 hx24 hx28 hv6; subst hsp hx8 hx24 hx28 hv6; rfl
  rw [hrb]; clear hrb hsp hx8 hx24 hx28 hv6
  have hlsl2 : (BitVec.ofNat 64 start) <<< 2 = BitVec.ofNat 64 (4 * start) := lsl2_ofNat_eq (by omega)
  have hand3 : BitVec.ofNat 64 n &&& 0x3#64 = BitVec.ofNat 64 (n % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        show (0x3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 4 < 2 ^ 64)]
  let tail4 := if n % 4 = 0 then 4 else n % 4
  let n4' := n - tail4
  let blocks4 := (n4' - start) / 4
  have htail4_bnd : 1 ≤ tail4 ∧ tail4 ≤ 4 := by dsimp [tail4]; split <;> omega
  have hb4_pos : 1 ≤ blocks4 ∧ start + 4 * blocks4 = n4' := by
    dsimp [blocks4, n4', tail4]; split <;> omega
  sym_steps to 0x11d0
  have hcsel4_true (hc : (BitVec.ofNat 64 n &&& 3#64 == 0#64) = true) :
      BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = BitVec.ofNat 64 tail4 := by
    rw [hand3] at hc
    have hm0 : n % 4 = 0 := by
      rw [beq_iff_eq] at hc
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    dsimp only [tail4]; rw [ite_eq_left_iff.mpr fun h => absurd hm0 h]; rfl
  have hcsel4_false (hc : ¬ (BitVec.ofNat 64 n &&& 3#64 == 0#64) = true) :
      BitVec.ofNat 64 n &&& 3#64 = BitVec.ofNat 64 tail4 := by
    rw [hand3] at hc ⊢
    have hm0 : n % 4 ≠ 0 := by
      intro h0; apply hc; rw [h0]; rfl
    dsimp only [tail4]; rw [ite_eq_right_iff.mpr fun h => absurd h hm0]
  have hx8_n4 : BitVec.ofNat 64 n - BitVec.ofNat 64 tail4 = BitVec.ofNat 64 n4' := by
    have hle : tail4 ≤ n := by omega
    dsimp only [n4']
    conv_lhs => rw [← Nat.sub_add_cancel hle]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hx9_init : (BitVec.ofNat 64 tail4 + BitVec.ofNat 64 start) - BitVec.ofNat 64 n =
      BitVec.ofNat 64 start - BitVec.ofNat 64 n4' := by
    have hle : tail4 ≤ n := by omega
    have hn_eq : BitVec.ofNat 64 n = BitVec.ofNat 64 n4' + BitVec.ofNat 64 tail4 := by
      dsimp only [n4']
      conv_lhs => rw [← Nat.sub_add_cancel hle]
      rw [BitVec.ofNat_add]
    have hsum_bv : BitVec.ofNat 64 tail4 + BitVec.ofNat 64 start =
        (BitVec.ofNat 64 start - BitVec.ofNat 64 n4') + (BitVec.ofNat 64 n4' + BitVec.ofNat 64 tail4) := by
      rw [← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_comm]
    rw [hn_eq, hsum_bv, BitVec.add_sub_cancel]
  refine reaches_perm_from_2nd
    (ones_neon4_loop hcode ptVecPtr onesPtr n n4' postGoal hn (by omega) hpt_bnd ho_bnd
      blocks4 start ysRem (ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗ frameR) _
      hb4_pos.1 hb4_pos.2 hsum
      (by dsimp only
          exact (congrArg (fun x => BitVec.ofNat 64 n - x)
            (ite_elim_any _ _ _ _ hcsel4_true hcsel4_false)).trans hx8_n4)
      (by dsimp only
          exact (congrArg (fun x => (x + BitVec.ofNat 64 start) - BitVec.ofNat 64 n)
            (ite_elim_any _ _ _ _ hcsel4_true hcsel4_false)).trans hx9_init)
      (by dsimp only; rw [hlsl2]) (by dsimp only; rw [hlsl2]) rfl
      (fun rb_m hsp_m h29_m hx8_m hx15_m h24_m h25_m h26_m h27_m h28_m hv6_m hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17_m => ?_))
    (by sep_perm)
  have hys_split_n4 :
      ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * start)) .full
        (ptListLeBytes (PolyEncoder.enumeratePts start ysRem)) =
      (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * start)) .full
         (ptListLeBytes (PolyEncoder.enumeratePts start (ysRem.take (n4' - start)))) ∗
       ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * n4')) .full
         (ptListLeBytes (PolyEncoder.enumeratePts n4' (ysRem.drop (n4' - start))))) := by
    conv_lhs => rw [← List.take_append_drop (n4' - start) ysRem]
    have hltake : (ysRem.take (n4' - start)).length = n4' - start :=
      List.length_take_of_le (by omega)
    rw [enumeratePts_append, hltake, show start + (n4' - start) = n4' by omega, ptListLeBytes_append]
    have happ := ptsTo_append (addr := ptVecPtr + BitVec.ofNat 64 (4 * start)) (dq := .full)
      (bs1 := ptListLeBytes (PolyEncoder.enumeratePts start (ysRem.take (n4' - start))))
      (bs2 := ptListLeBytes (PolyEncoder.enumeratePts n4' (ysRem.drop (n4' - start))))
      (by rw [ptListLeBytes_length, enumeratePts_length, hltake,
              ptListLeBytes_length, enumeratePts_length, List.length_drop]; omega)
    rw [happ, ptListLeBytes_length, enumeratePts_length, hltake,
        bv_add_ofNat_add, show 4 * start + (n4' - start) * 4 = 4 * n4' by omega]
  have hdrop_len : (ysRem.drop (n4' - start)).length = n - n4' := by
    rw [List.length_drop]; omega
  have hdrop_ne : ysRem.drop (n4' - start) ≠ [] := by
    intro hnil; rw [hnil] at hdrop_len; simp at hdrop_len; omega
  refine reaches_perm_from_2nd
    (ones_scalar_from_1200 hcode sp' ptVecPtr onesPtr (ysRem.drop (n4' - start)) n4' n
      (ptsTo (onesPtr + BitVec.ofNat 64 (4 * start)) .full (ptListLeBytes (completeOnes start (n4' - start))) ∗
       ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * start)) .full
         (ptListLeBytes (PolyEncoder.enumeratePts start (ysRem.take (n4' - start)))) ∗
       frameR)
      rb_m postGoal hn hsp_align hpt_bnd ho_bnd hdrop_ne (by omega)
      hsp_m hx8_m (by rw [hx15_m]; exact hx15) h24_m h28_m
      (fun rb_o hsp_o h29_o h24_o h25_o h26_o h27_o h28_o hsimd_o => ?_))
    (by rw [hdrop_len]; sep_rw [hys_split_n4]; sep_perm)
  have ho_join_all :
      (ptsTo (onesPtr + BitVec.ofNat 64 (4 * start)) .full (ptListLeBytes (completeOnes start (n4' - start))) ∗
       ptsTo (onesPtr + BitVec.ofNat 64 (4 * n4')) .full
         (ptListLeBytes (completeOnes n4' (ysRem.drop (n4' - start)).length))) =
      ptsTo (onesPtr + BitVec.ofNat 64 (4 * start)) .full (ptListLeBytes (completeOnes start ysRem.length)) := by
    rw [hdrop_len]
    have hl1 : (ptListLeBytes (completeOnes start (n4' - start))).length = 4 * (n4' - start) := by
      rw [ptListLeBytes_length, completeOnes_length]; omega
    have happ := ptsTo_append (addr := onesPtr + BitVec.ofNat 64 (4 * start)) (dq := .full)
      (bs1 := ptListLeBytes (completeOnes start (n4' - start)))
      (bs2 := ptListLeBytes (completeOnes n4' (n - n4')))
      (by rw [hl1, ptListLeBytes_length, completeOnes_length]; omega)
    rw [show ysRem.length = (n4' - start) + (n - n4') by omega,
        completeOnes_append, show start + (n4' - start) = n4' by omega,
        ptListLeBytes_append, happ, hl1, bv_add_ofNat_add,
        show 4 * start + 4 * (n4' - start) = 4 * n4' by omega]
  have hpres_o : X29SimdPres rb0 rb_o := by
    refine ⟨h29_o.trans (h29_m.trans hpres.x29), ?_, ?_, ?_⟩
    · rw [hsimd_o, hv9]; exact hpres.d9
    · rw [hsimd_o, hv10]; exact hpres.d10
    · simp only [d11To15, hsimd_o, hv8, hv11, hv12, hv13, hv14, hv15]
      exact hpres.d11
  refine reaches_perm_from_2nd
    (hk rb_o hsp_o h24_o (h25_o.trans h25_m) (h26_o.trans h26_m) (h27_o.trans h27_m) h28_o
      (by rw [hsimd_o]; exact hv6_m) (by rw [hsimd_o, hv17_m]; exact hv17) hpres_o)
    (by sep_rw [ho_join_all]; sep_rw [hys_split_n4.symm]; sep_perm)

end SubLoops

end LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesLoops
