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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` `enumeratePts` & `checkCompletePoints` (`PolyNextChunkEnum`)

Verifies the 16-wide NEON `st2` loop (`0x1060 .. 0x10ac`) and top-level `0x04ac .. 0x0584`
per-slot `ptVec` allocation, `enumeratePts` dispatch, and `checkCompletePoints` block contract in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkEnum

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
  ptsTo_append ptsTo_nil ptsToUninit_add ptsToUninit_zero
  simdStoreRegsBytes encodeSimdSizedPure
  evalPureInstr? evalCondComparePure applyOptPState evalAddSubNoCarry
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded step_atom_pure_noReloc)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Point PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  PointOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom SpqrPolyExtDeps
  gf16ListLeBytes_nil gf16ListLeBytes_append ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (lsl2_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  enumeratePts_length SpqrPolyNextChunkPlacement d11To15 d11To15_of_cs
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  OptPtVecBlock bv_add_ofNat_add pointSliceOwn_focus
  pack4h pack8h ptsTo_gf16_8 zipSimdLanes_add_8h st2_8h_bytes_eq
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (
  enumeratePts_append list_split16 bv_and_mask16_eq bv_and_0xc_eq_zero_iff
  reaches_perm_from_2nd check_complete_loop enum_scalar_from_534 enum_neon4_from_10b0
)

/-! ## 1. 16-Wide NEON `st2` Loop (`0x107c .. 0x10ac`) -/

section Neon16Loop
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}

private theorem st2_8h_mregs_0_eq {r : MachineRegs}
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 16)
    (hv0 : r.simd.v0 = pack8h x0 x1 x2 x3 x4 x5 x6 x7)
    (hv1 : r.simd.v1 = pack8h y0 y1 y2 y3 y4 y5 y6 y7) :
    leBytes128 (simdInterleaveChunk true 1#2 2 0#5 r.readVReg128 0#5) ++
      leBytes128 (simdInterleaveChunk true 1#2 2 0#5 r.readVReg128 1#5) =
      ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ }, { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ },
        { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ }, { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ] := by
  have h := st2_8h_bytes_eq 0#5 r.readVReg128 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 hv0 hv1
  simpa only [simdStoreRegsBytes, encodeSimdSizedPure, List.append_nil, show (0#5 : BitVec 5) + 1#5 = 1#5 from rfl] using h

private theorem st2_8h_mregs_2_eq {r : MachineRegs}
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 16)
    (hv2 : r.simd.v2 = pack8h x0 x1 x2 x3 x4 x5 x6 x7)
    (hv3 : r.simd.v3 = pack8h y0 y1 y2 y3 y4 y5 y6 y7) :
    leBytes128 (simdInterleaveChunk true 1#2 2 2#5 r.readVReg128 2#5) ++
      leBytes128 (simdInterleaveChunk true 1#2 2 2#5 r.readVReg128 3#5) =
      ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ }, { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ },
        { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ }, { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ] := by
  have h := st2_8h_bytes_eq 2#5 r.readVReg128 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 hv2 hv3
  simpa only [simdStoreRegsBytes, encodeSimdSizedPure, List.append_nil, show (2#5 : BitVec 5) + 1#5 = 3#5 from rfl] using h

set_option maxHeartbeats 400000 in
/-- 16-wide NEON `st2` loop (`0x107c .. 0x10ac`). -/
theorem enum_neon16_loop [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr ysPtr : BitVec 64) (n n16 : Nat) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hn16_eq : n16 = n / 16 * 16)
    (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64) (hys_bnd : ysPtr.toNat + 2 * n ≤ 2 ^ 64) :
    ∀ (blocks16 cur : Nat) (ysRem : List GF16) (rb : MachineRegs),
      1 ≤ blocks16 → cur + 16 * blocks16 = n16 → cur + ysRem.length = n →
      rb.x8 = BitVec.ofNat 64 n16 → rb.x9 = BitVec.ofNat 64 n &&& 0xc#64 →
      rb.x10 = (ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 0x20#64 →
      rb.x11 = (ysPtr + BitVec.ofNat 64 (2 * cur)) + 0x10#64 →
      rb.x12 = BitVec.ofNat 64 (16 * blocks16) →
      rb.x19 = ysPtr → rb.x24 = BitVec.ofNat 64 n → rb.x28 = ptVecPtr →
      rb.simd.v0 = pack8h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1)) (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
        (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5)) (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)) →
      rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
      rb.simd.v5 = pack8h 16#16 16#16 16#16 16#16 16#16 16#16 16#16 16#16 →
      rb.simd.v9.truncate 64 = 0x0003000200010000#64 → rb.simd.v10.truncate 64 = 0x0004000400040004#64 →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 → rb_out.x14 = rb.x14 →
        rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr →
        rb_out.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
        rb_out.simd.v9.truncate 64 = 0x0003000200010000#64 → rb_out.simd.v10.truncate 64 = 0x0004000400040004#64 →
        d11To15 rb_out = d11To15 rb →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x554)
          (ctx ∗ regsOwn rb_out ∗ ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
           ptsTo (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (gf16ListLeBytes ysRem) ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x107c)
        (ctx ∗ regsOwn rb ∗ ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * cur)) (4 * ysRem.length) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (gf16ListLeBytes ysRem) ∗ frameR) postGoal := by
  intro blocks16; revert frameR; induction blocks16 with
  | zero => intro _ _ _ _ h1; omega
  | succ b' ih =>
    intro frameR cur ysRem rb _ hb_sum hys_sum hx8 hx9 hx10 hx11 hx12 hx19 hx24 hx28 hv0 hv4 hv5 hv9 hv10 hk
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, tail, hys_decomp⟩ :=
      list_split16 ysRem (by omega)
    have htail_sum : cur + 16 + tail.length = n := by
      have := congrArg List.length hys_decomp
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have hys_split : ptsTo (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (gf16ListLeBytes ysRem) =
        (ptsToU128 (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (pack8h y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value) ∗
         ptsToU128 ((ysPtr + BitVec.ofNat 64 (2 * cur)) + 16#64) .full (pack8h y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * (cur + 16))) .full (gf16ListLeBytes tail)) := by
      conv_lhs => rw [hys_decomp]
      have hl1 : (gf16ListLeBytes [y0, y1, y2, y3, y4, y5, y6, y7]).length = 16 := rfl
      have hl2 : (gf16ListLeBytes [y8, y9, y10, y11, y12, y13, y14, y15]).length = 16 := rfl
      rw [gf16ListLeBytes_append, gf16ListLeBytes_append, ptsTo_append (by rw [hl1, List.length_append, hl2, gf16ListLeBytes_length]; omega), hl1,
          ptsTo_append (by rw [hl2, gf16ListLeBytes_length]; omega), hl2, ptsTo_gf16_8, ptsTo_gf16_8]
      congr 2; rw [bv_add_ofNat_add, bv_add_ofNat_add, show 2 * cur + 16 + 16 = 2 * (cur + 16) by omega]
    have hpt_split : ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * cur)) (4 * ysRem.length) =
        (ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * cur)) 32 ∗ ptsToUninit ((ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 0x20#64) 32 ∗
         ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 16))) (4 * tail.length)) := by
      rw [show 4 * ysRem.length = 32 + (32 + 4 * tail.length) by omega, ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
      congr 2; rw [bv_add_ofNat_add, bv_add_ofNat_add, show 4 * cur + 32 + 32 = 4 * (cur + 16) by omega]
    rw [hys_split, hpt_split]
    have hrb : rb = { rb with
        x8 := BitVec.ofNat 64 n16, x9 := BitVec.ofNat 64 n &&& 0xc#64,
        x10 := (ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 0x20#64, x11 := (ysPtr + BitVec.ofNat 64 (2 * cur)) + 0x10#64,
        x12 := BitVec.ofNat 64 (16 * (b' + 1)), x19 := ysPtr, x24 := BitVec.ofNat 64 n, x28 := ptVecPtr,
        simd := { rb.simd with
          v0 := pack8h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1)) (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
            (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5)) (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)),
          v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16,
          v5 := pack8h 16#16 16#16 16#16 16#16 16#16 16#16 16#16 16#16 } } := by
      cases rb; rename_i simd; cases simd
      dsimp only at hx8 hx9 hx10 hx11 hx12 hx19 hx24 hx28 hv0 hv4 hv5
      subst hx8 hx9 hx10 hx11 hx12 hx19 hx24 hx28 hv0 hv4 hv5; rfl
    rw [hrb]; clear hrb hx8 hx9 hx10 hx11 hx12 hx19 hx24 hx28 hv0 hv4 hv5
    generalize hptCur : ptVecPtr + BitVec.ofNat 64 (4 * cur) = ptCur
    generalize hysCur : ysPtr + BitVec.ofNat 64 (2 * cur) = ysCur
    sym_steps
    rw [← hptCur, ← hysCur]; clear hptCur hysCur
    have hv2_eq :
        zipSimdLanes true 16
          (pack8h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                  (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
                  (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5))
                  (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)))
          (pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16)
          (fun a b => if false = true then a - b else a + b) =
        pack8h (BitVec.ofNat 16 (cur + 8)) (BitVec.ofNat 16 (cur + 9))
               (BitVec.ofNat 16 (cur + 10)) (BitVec.ofNat 16 (cur + 11))
               (BitVec.ofNat 16 (cur + 12)) (BitVec.ofNat 16 (cur + 13))
               (BitVec.ofNat 16 (cur + 14)) (BitVec.ofNat 16 (cur + 15)) := by
      rw [zipSimdLanes_add_8h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun a b => if false = true then a - b else a + b) (fun _ _ => rfl)]
      have add8 (m : Nat) : BitVec.ofNat 16 m + 8#16 = BitVec.ofNat 16 (m + 8) :=
        (@BitVec.ofNat_add 16 m 8).symm
      rw [add8, add8, add8, add8, add8, add8, add8, add8,
          show cur + 1 + 8 = cur + 9 by omega, show cur + 2 + 8 = cur + 10 by omega,
          show cur + 3 + 8 = cur + 11 by omega, show cur + 4 + 8 = cur + 12 by omega,
          show cur + 5 + 8 = cur + 13 by omega, show cur + 6 + 8 = cur + 14 by omega,
          show cur + 7 + 8 = cur + 15 by omega]
    have hv0_next :
        zipSimdLanes true 16
          (pack8h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                  (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
                  (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5))
                  (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)))
          (pack8h 16#16 16#16 16#16 16#16 16#16 16#16 16#16 16#16)
          (fun a b => if false = true then a - b else a + b) =
        pack8h (BitVec.ofNat 16 (cur + 16)) (BitVec.ofNat 16 (cur + 16 + 1))
               (BitVec.ofNat 16 (cur + 16 + 2)) (BitVec.ofNat 16 (cur + 16 + 3))
               (BitVec.ofNat 16 (cur + 16 + 4)) (BitVec.ofNat 16 (cur + 16 + 5))
               (BitVec.ofNat 16 (cur + 16 + 6)) (BitVec.ofNat 16 (cur + 16 + 7)) := by
      rw [zipSimdLanes_add_8h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun a b => if false = true then a - b else a + b) (fun _ _ => rfl)]
      have add16 (m : Nat) : BitVec.ofNat 16 m + 16#16 = BitVec.ofNat 16 (m + 16) :=
        (@BitVec.ofNat_add 16 m 16).symm
      rw [add16, add16, add16, add16, add16, add16, add16, add16,
          show cur + 1 + 16 = cur + 16 + 1 by omega, show cur + 2 + 16 = cur + 16 + 2 by omega,
          show cur + 3 + 16 = cur + 16 + 3 by omega, show cur + 4 + 16 = cur + 16 + 4 by omega,
          show cur + 5 + 16 = cur + 16 + 5 by omega, show cur + 6 + 16 = cur + 16 + 6 by omega,
          show cur + 7 + 16 = cur + 16 + 7 by omega]
    have hx12_sub : BitVec.ofNat 64 (16 * (b' + 1)) - 0x10#64 = BitVec.ofNat 64 (16 * b') := by
      rw [show 16 * (b' + 1) = 16 * b' + 16 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hpt16_join :
        (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7])) ∗
         ptsTo ((ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 0x20#64) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (cur + 8) [y8, y9, y10, y11, y12, y13, y14, y15]))) =
        ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
          (ptListLeBytes (PolyEncoder.enumeratePts cur
            [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])) := by
      change _ = ptsTo _ .full
        (ptListLeBytes (PolyEncoder.enumeratePts cur ([y0, y1, y2, y3, y4, y5, y6, y7] ++
          [y8, y9, y10, y11, y12, y13, y14, y15])))
      rw [enumeratePts_append]
      have hl32 : (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7])).length = 32 := rfl
      have hl32_hi : (ptListLeBytes (PolyEncoder.enumeratePts (cur + 8) [y8, y9, y10, y11, y12, y13, y14, y15])).length = 32 := rfl
      rw [show ([y0, y1, y2, y3, y4, y5, y6, y7] : List GF16).length = 8 from rfl,
          ptListLeBytes_append, ptsTo_append (by rw [hl32, hl32_hi]; decide), hl32]
    have hpt_full_join :
        (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts cur
             [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])) ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 16))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (cur + 16) tail))) =
        ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
          (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) := by
      conv_rhs => rw [hys_decomp, ← List.append_assoc]
      rw [enumeratePts_append]
      have hl64 : (ptListLeBytes (PolyEncoder.enumeratePts cur
          [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])).length = 64 := rfl
      change _ = ptsTo _ .full (ptListLeBytes (PolyEncoder.enumeratePts cur
          [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15] ++
          PolyEncoder.enumeratePts (cur + 16) tail))
      rw [ptListLeBytes_append,
          ptsTo_append (by rw [hl64, ptListLeBytes_length, enumeratePts_length]; omega), hl64,
          bv_add_ofNat_add, show 4 * cur + 64 = 4 * (cur + 16) by omega]
    sym_branch hbr_more
    · rcases b' with _ | b2
      · exfalso; simp at hbr_more
      · refine reaches_perm_from_2nd
          (ih (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
                 (ptListLeBytes (PolyEncoder.enumeratePts cur
                   [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])) ∗
               ptsToU128 (ysPtr + BitVec.ofNat 64 (2 * cur)) .full
                 (pack8h y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value) ∗
               ptsToU128 ((ysPtr + BitVec.ofNat 64 (2 * cur)) + 16#64) .full
                 (pack8h y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value) ∗
               frameR)
            (cur + 16) tail _ (by omega) (by omega) htail_sum
            rfl rfl
            (by rw [bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
                exact congrArg (fun k => ptVecPtr + BitVec.ofNat 64 k) (by omega))
            (by rw [bv_add_ofNat_add, bv_add_ofNat_add, bv_add_ofNat_add]
                exact congrArg (fun k => ysPtr + BitVec.ofNat 64 k) (by omega))
            hx12_sub rfl rfl rfl hv0_next rfl rfl hv9 hv10
            (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4_o hv9_o hv10_o hd11 => ?_))
          (by simp only [BitVec.sub_eq_add_neg] at hv2_eq
              rw [st2_8h_mregs_0_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1)) (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)) (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5)) (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)) y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value rfl rfl,
                  st2_8h_mregs_2_eq (BitVec.ofNat 16 (cur + 8)) (BitVec.ofNat 16 (cur + 9)) (BitVec.ofNat 16 (cur + 10)) (BitVec.ofNat 16 (cur + 11)) (BitVec.ofNat 16 (cur + 12)) (BitVec.ofNat 16 (cur + 13)) (BitVec.ofNat 16 (cur + 14)) (BitVec.ofNat 16 (cur + 15)) y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value hv2_eq rfl]
              have addc (k : Nat) : cur + 8 + k = cur + (8 + k) := by omega
              have add1 (a b : Nat) : a + b + 1 = a + (b + 1) := by omega
              conv at hpt16_join =>
                lhs; dsimp only [PolyEncoder.enumeratePts, GF16.new]; simp only [addc, add1, Nat.reduceAdd]
              sep_rw [hpt16_join]; sep_perm)
        refine reaches_perm_from_2nd
          (hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4_o hv9_o hv10_o hd11)
          (by sep_rw [hpt_full_join]; sep_rw [hys_split.symm]; sep_perm)
    · rcases b' with _ | b2
      · have hn16_cur : n16 = cur + 16 := by omega
        sym_steps
        sym_branch hbr_exact
        · have hnn16 : n = n16 := by
            simp at hbr_exact
            have ht := congrArg BitVec.toNat hbr_exact
            rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
          have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst htail_nil
          refine reaches_perm_from_2nd
            (hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hv9 hv10 rfl) ?_
          simp only [BitVec.sub_eq_add_neg] at hv2_eq
          simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]
          rw [st2_8h_mregs_0_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1)) (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)) (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5)) (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)) y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value rfl rfl,
              st2_8h_mregs_2_eq (BitVec.ofNat 16 (cur + 8)) (BitVec.ofNat 16 (cur + 9)) (BitVec.ofNat 16 (cur + 10)) (BitVec.ofNat 16 (cur + 11)) (BitVec.ofNat 16 (cur + 12)) (BitVec.ofNat 16 (cur + 13)) (BitVec.ofNat 16 (cur + 14)) (BitVec.ofNat 16 (cur + 15)) y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value hv2_eq rfl]
          have addc (k : Nat) : cur + 8 + k = cur + (8 + k) := by omega
          have add1 (a b : Nat) : a + b + 1 = a + (b + 1) := by omega
          conv at hpt16_join =>
            lhs; dsimp only [PolyEncoder.enumeratePts, GF16.new]; simp only [addc, add1, Nat.reduceAdd]
          sep_rw [hpt16_join]
          have hnil_pts : ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 16))) .full (ptListLeBytes (PolyEncoder.enumeratePts (cur + 16) [])) = emp := ptsTo_nil _ _
          have hpt_full_nil : ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
              (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])) =
              ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) := by
            have h := hpt_full_join; rw [hnil_pts, sepConj_emp] at h; exact h
          sep_rw [hpt_full_nil]
          have hys_split_nil := hys_split
          simp only [gf16ListLeBytes_nil, ptsTo_nil, sepConj_emp] at hys_split_nil
          sep_rw [hys_split_nil.symm]; sep_perm
        · have hne_nn16 : n ≠ n16 := by intro heq; subst heq; simp at hbr_exact
          let tailFrame : SepProp :=
            ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
              (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])) ∗
            ptsToU128 (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (pack8h y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value) ∗
            ptsToU128 ((ysPtr + BitVec.ofNat 64 (2 * cur)) + 16#64) .full (pack8h y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value) ∗ frameR
          sym_branch hbr_lt4
          · have htail_ne : tail ≠ [] := by rintro rfl; simp only [List.length_nil] at htail_sum; omega
            refine reaches_perm_from_2nd
              (enum_scalar_from_534 hcode ptVecPtr ysPtr tail n16 n tailFrame _ postGoal hn hpt_bnd hys_bnd htail_ne (by omega) rfl rfl rfl rfl
                (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd => ?_))
              (by simp only [BitVec.sub_eq_add_neg] at hv2_eq
                  rw [st2_8h_mregs_0_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1)) (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)) (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5)) (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)) y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value rfl rfl,
                      st2_8h_mregs_2_eq (BitVec.ofNat 16 (cur + 8)) (BitVec.ofNat 16 (cur + 9)) (BitVec.ofNat 16 (cur + 10)) (BitVec.ofNat 16 (cur + 11)) (BitVec.ofNat 16 (cur + 12)) (BitVec.ofNat 16 (cur + 13)) (BitVec.ofNat 16 (cur + 14)) (BitVec.ofNat 16 (cur + 15)) y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value hv2_eq rfl]
                  have addc (k : Nat) : cur + 8 + k = cur + (8 + k) := by omega
                  have add1 (a b : Nat) : a + b + 1 = a + (b + 1) := by omega
                  conv at hpt16_join =>
                    lhs; dsimp only [PolyEncoder.enumeratePts, GF16.new]; simp only [addc, add1, Nat.reduceAdd]
                  dsimp only [tailFrame]; sep_rw [hpt16_join]; rw [hn16_cur]; sep_perm)
            refine reaches_perm_from_2nd
              (hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 (by rw [hsimd]) (by rw [hsimd]; exact hv9) (by rw [hsimd]; exact hv10) (by simp only [d11To15, hsimd]))
              (by dsimp only [tailFrame]; rw [hn16_cur]; sep_rw [hpt_full_join]; sep_rw [hys_split.symm]; sep_perm)
          · have hge4_rem : 4 ≤ n % 16 := by
              have hnot : ¬(BitVec.ofNat 64 n &&& 0xc#64 = 0#64) := by simpa using hbr_lt4
              rw [bv_and_0xc_eq_zero_iff] at hnot; omega
            refine reaches_perm_from_2nd
              (enum_neon4_from_10b0 hcode ptVecPtr ysPtr tail n16 n tailFrame _ postGoal hn hpt_bnd hys_bnd (by omega) (by omega) (by omega) rfl rfl rfl rfl hv9 hv10
                (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4_o hv9_o hv10_o hd11 => ?_))
              (by simp only [BitVec.sub_eq_add_neg] at hv2_eq
                  rw [st2_8h_mregs_0_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1)) (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)) (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 5)) (BitVec.ofNat 16 (cur + 6)) (BitVec.ofNat 16 (cur + 7)) y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value rfl rfl,
                      st2_8h_mregs_2_eq (BitVec.ofNat 16 (cur + 8)) (BitVec.ofNat 16 (cur + 9)) (BitVec.ofNat 16 (cur + 10)) (BitVec.ofNat 16 (cur + 11)) (BitVec.ofNat 16 (cur + 12)) (BitVec.ofNat 16 (cur + 13)) (BitVec.ofNat 16 (cur + 14)) (BitVec.ofNat 16 (cur + 15)) y8.value y9.value y10.value y11.value y12.value y13.value y14.value y15.value hv2_eq rfl]
                  have addc (k : Nat) : cur + 8 + k = cur + (8 + k) := by omega
                  have add1 (a b : Nat) : a + b + 1 = a + (b + 1) := by omega
                  conv at hpt16_join =>
                    lhs; dsimp only [PolyEncoder.enumeratePts, GF16.new]; simp only [addc, add1, Nat.reduceAdd]
                  dsimp only [tailFrame]; sep_rw [hpt16_join]; rw [hn16_cur]; sep_perm)
            refine reaches_perm_from_2nd
              (hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4_o hv9_o hv10_o hd11)
              (by dsimp only [tailFrame]; rw [hn16_cur]; sep_rw [hpt_full_join]; sep_rw [hys_split.symm]; sep_perm)
      · exfalso
        have h16_lt : 16 * (b2 + 1 + 1) < 2 ^ 64 := by
          have : 16 * (b2 + 1 + 1) ≤ n16 := by omega
          omega
        have hne_x12 : BitVec.ofNat 64 (16 * (b2 + 1 + 1)) ≠ 16#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16_lt] at ht
          change 16 * (b2 + 2) = 16 at ht; omega
        simp [hne_x12] at hbr_more

end Neon16Loop

/-! ## 2. Top-Level `0x04ac .. 0x0584` Enumeration & `checkCompletePoints` Block Contract -/

section EnumTop
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  (m : MallocngIface onExit pl)

private theorem reaches_pull_alloc_enum {pc : BitVec 64}
    {A B C rest : SepProp} {ptr : BitVec 64} {Q : Prop} {post : BitVec 64 → SepProp}
    (hk : ∀ p : BitVec 64, ptr = p → (p ≠ 0#64 ∧ Q) → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜ptr ≠ 0#64 ∧ Q⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Carbon.Reaches.pure_left fun h => hk ptr rfl h)

@[expose] def checkNoRelocInstr (atom : Carbon.ObjLink.CodeAtom) (off : Nat) (inst : Instr) : Bool :=
  (off % 4 == 0) && decide (off + 4 ≤ atom.bytes.length) &&
  (Carbon.ObjLink.relocSiteAt atom.relocs off == none) &&
  (Nat.max atom.align 4 % 4 == 0) &&
  (Arm64.decode (word32OfBytesLE atom.bytes off) == some inst)

set_option maxRecDepth 65536 in
private theorem ccmp_518_ok :
    checkNoRelocInstr polyEncoderNextChunkAtom 0x518
      (.condCompareReg .W64 true (.gpr 19#5) (.gpr 9#5) 2#4 .CC) = true := rfl

private theorem step_ccmp [SepPersistent ctx] {atom : Carbon.ObjLink.CodeAtom} {off : Nat} {R : SepProp}
    {w : RegWidth} {isSub : Bool} {rn rm : Reg} {nzcv : BitVec 4} {cond : CondCode}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hok : checkNoRelocInstr atom off (.condCompareReg w isSub rn rm nzcv cond) = true)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : ∀ ps', Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with pstate := ps' } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post := by
  simp only [checkNoRelocInstr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hcont' : ∀ ps', Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn { rb with pstate := ps' } ∗ R) post := by
    intro ps'; rw [Carbon.atomAddr_add_off_add4]; exact hcont ps'
  cases hc : ConditionHolds cond rb.pstate
  · have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (.condCompareReg w isSub rn rm nzcv cond) rb =
        some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
          { rb with pstate := PState.ofBits4 nzcv }) := by
      change some (evalCondComparePure _ _ _ _ _ _ _ _ _ _) = _
      simp only [evalCondComparePure, hc, Bool.false_eq_true, ↓reduceIte]; rfl
    exact step_atom_pure_noReloc hcode h1 h2 h3 h4 h5 heval (hcont' (PState.ofBits4 nzcv))
  · cases hopt : (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
      (rb.readReg w rn) (rb.readReg w rm)).2 with
    | none =>
      have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.condCompareReg w isSub rn rm nzcv cond) rb =
          some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
            { rb with pstate := rb.pstate }) := by
        change some (evalCondComparePure _ _ _ _ _ _ _ _ _ _) = _
        simp only [evalCondComparePure, hc, ↓reduceIte, Bool.false_eq_true, hopt]; rfl
      exact step_atom_pure_noReloc hcode h1 h2 h3 h4 h5 heval (hcont' rb.pstate)
    | some ps' =>
      have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.condCompareReg w isSub rn rm nzcv cond) rb =
          some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
            { rb with pstate := ps' }) := by
        change some (evalCondComparePure _ _ _ _ _ _ _ _ _ _) = _
        simp only [evalCondComparePure, hc, ↓reduceIte, Bool.false_eq_true, hopt]; rfl
      exact step_atom_pure_noReloc hcode h1 h2 h3 h4 h5 heval (hcont' ps')

set_option maxHeartbeats 400000 in
/-- Top-level block contract for `0x04ac .. 0x0584` (`enumeratePts` + `checkCompletePoints` on slot `j`). -/
theorem next_chunk_enum_and_check [SepPersistent ctx] {allocSN deallocSN reallocSN : Nat}
    (sp' selfPtr : BitVec 64) (pts : List Point) (j : Nat)
    (physAvail slotsAvail : Nat)
    (frameR : SepProp) (rb_in : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hsp_align : sp'.toNat % 16 = 0) (_hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hj : j < pts.length) (hn_max : pts[j].value.length ≤ 65536)
    (hphys : mallocPhysCost (4 * pts[j].value.length) ≤ physAvail)
    (hslots : mallocSlotsCost (4 * pts[j].value.length) ≤ slotsAvail)
    (hsp_c : rb_in.sp = sp') (hx14 : rb_in.x14 = BitVec.ofNat 64 j)
    (hx19 : rb_in.x19 = selfPtr + 8#64) (hx25 : rb_in.x25 = 0x7ffffffffffffffe#64)
    (hx27 : rb_in.x27 = 24#64)
    (hv4 : rb_in.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16)
    (hv9 : rb_in.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb_in.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hk : ∀ (ptVecPtr : BitVec 64) (rb_out : MachineRegs),
      ptVecPtr.toNat + 4 * pts[j].value.length ≤ 2 ^ 64 →
      rb_out.sp = sp' → rb_out.x29 = rb_in.x29 →
      rb_out.x14 = BitVec.ofNat 64 j →
      rb_out.x24 = BitVec.ofNat 64 pts[j].value.length →
      rb_out.x25 = 0x7ffffffffffffffe#64 →
      rb_out.x26 = BitVec.ofNat 64 (4 * pts[j].value.length) →
      rb_out.x27 = 24#64 →
      rb_out.x28 = ptVecPtr →
      rb_out.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
      rb_out.simd.v9.truncate 64 = 0x0003000200010000#64 →
      rb_out.simd.v10.truncate 64 = 0x0004000400040004#64 →
      d11To15 rb_out = d11To15 rb_in →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x584)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
         ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
         ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 pts[j].value.length) ∗
         PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
         ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 pts[j].value)) ∗
         OptPtVecBlock m.Block ptVecPtr pts[j].value.length ∗
         m.Heap (physAvail - mallocPhysCost (4 * pts[j].value.length))
                (slotsAvail - mallocSlotsCost (4 * pts[j].value.length)) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x4ac)
      (ctx ∗ regsOwn rb_in ∗ StackBelow sp' allocSN ∗
       ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
       ptsToUninit (sp' + 0x50#64) 16 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       m.Heap physAvail slotsAvail ∗ frameR) postGoal := by
  let ys := pts[j].value
  let n := ys.length
  let slotPtr := (selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)
  have h50_split : ptsToUninit (sp' + 0x50#64) 16 =
      (ptsToUninit (sp' + 0x50#64) 8 ∗ ptsToUninit (sp' + 0x58#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
        bv_add_ofNat_add sp' 0x50 8]
  rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hj, h50_split]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ PointOwn m.Block slotPtr .full pts[j] ∗
    (ctx ∗ regsOwn rb_in ∗ StackBelow sp' allocSN ∗
     ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
     ptsToUninit (sp' + 0x50#64) 8 ∗ ptsToUninit (sp' + 0x58#64) 8 ∗
     PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
     PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1)) ∗
     m.Heap physAvail slotsAvail ∗ frameR)) ?_
  unfold PointOwn SpqrFlatVecOwn
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ysCap
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ysPtr
  dsimp only
  rw [gf16ListLeBytes_length, show n * 2 / 2 = n by omega]
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hslot24, _, hlen_cap, hcap63, hcap2_63, hys_ne, hys_al2, hys_cap_bnd⟩ => ?_
  let ysTail : SepProp :=
    if ysCap = 0 then emp
    else ptsToUninit (ysPtr + BitVec.ofNat 64 (n * 2)) ((ysCap - n) * 2) ∗ m.Block ysPtr (ysCap * 2)
  have hys_unpack :
      (if ysCap = 0 then emp
       else ptsTo ysPtr .full (gf16ListLeBytes ys) ∗
         (if Dfrac.full = .full then
            ptsToUninit (ysPtr + BitVec.ofNat 64 (n * 2)) ((ysCap - n) * 2) ∗ m.Block ysPtr (ysCap * 2)
          else emp)) =
      (ptsTo ysPtr .full (gf16ListLeBytes ys) ∗ ysTail) := by
    by_cases hc0 : ysCap = 0
    · subst hc0
      have hnil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [ysTail, hnil, gf16ListLeBytes_nil, ptsTo_nil]
    · simp [ysTail, hc0]
  rw [hys_unpack]
  have hrepack_pt :
      (ptsToU64 slotPtr .full (BitVec.ofNat 64 ysCap) ∗
       ptsToU64 (slotPtr + 8#64) .full ysPtr ∗
       ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
       ptsTo ysPtr .full (gf16ListLeBytes ys) ∗ ysTail ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
       PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1))) ⊢
      PointSliceOwn m.Block (selfPtr + 8#64) .full pts := by
    rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hj]
    have hp1 :
        (ptsToU64 slotPtr .full (BitVec.ofNat 64 ysCap) ∗
         ptsToU64 (slotPtr + 8#64) .full ysPtr ∗
         ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo ysPtr .full (gf16ListLeBytes ys) ∗ ysTail) ⊢
        PointOwn m.Block slotPtr .full pts[j] := by
      unfold PointOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ ysCap)
      refine Entails.trans ?_ (sepExists_intro _ ysPtr)
      dsimp only
      rw [gf16ListLeBytes_length, show n * 2 / 2 = n by omega, hys_unpack]
      exact pure_sepConj_intro_left
        ⟨hslot24, rfl, hlen_cap, hcap63, hcap2_63, hys_ne, hys_al2, hys_cap_bnd⟩
        (by sep_cancel)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hp1))
  have hn_le : n ≤ 65536 := hn_max
  have hys_bnd : ysPtr.toNat + 2 * n ≤ 2 ^ 64 := by omega
  have hrb : rb_in = { rb_in with
      sp := sp', x14 := BitVec.ofNat 64 j, x19 := selfPtr + 8#64,
      x25 := 0x7ffffffffffffffe#64, x27 := 24#64,
      simd := { rb_in.simd with v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 } } := by
    clear hv9 hv10; cases rb_in; rename_i simd; cases simd; simp_all
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb_in ∗
    ptsToU64 slotPtr .full (BitVec.ofNat 64 ysCap) ∗
    ptsToU64 (slotPtr + 8#64) .full ysPtr ∗
    ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
    ptsTo ysPtr .full (gf16ListLeBytes ys) ∗
    ptsToUninit (sp' + 0x50#64) 8 ∗ ptsToUninit (sp' + 0x58#64) 8 ∗
    ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
    StackBelow sp' allocSN ∗ m.Heap physAvail slotsAvail ∗
    ysTail ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
    PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1)) ∗
    frameR) ?_
  rw [hrb]; clear hrb hsp_c hx14 hx19 hx25 hx27 hv4
  have hmul24 : BitVec.ofNat 64 j * 24#64 = BitVec.ofNat 64 (24 * j) := by
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have hmadd1 : (selfPtr + 8#64) + BitVec.ofNat 64 j * 24#64 = slotPtr := by rw [hmul24]
  have hlsl2 : (BitVec.ofNat 64 n) <<< 2 = BitVec.ofNat 64 (4 * n) := lsl2_ofNat_eq (by omega)
  sym_steps to 0x4b0
  simp only [hmadd1]
  sym_steps to 0x4bc
  rw [hlsl2]
  sym_branch hbr_ovf
  · exfalso
    have h4n_lt : 4 * n < 2 ^ 64 := by omega
    simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hbr_ovf
    rw [Nat.mod_eq_of_lt h4n_lt] at hbr_ovf
    change 0x7ffffffffffffffe < 4 * n at hbr_ovf; omega
  · sym_steps
    sym_branch hbr_n0
    · have hn0 : n = 0 := by
        simp at hbr_n0
        have ht := congrArg BitVec.toNat hbr_n0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * n < 2 ^ 64)] at ht
        change 4 * n = 0 at ht; omega
      have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero hn0
      sym_steps
      sym_branch hbr_z2
      · sym_steps to 0x564
        have ha_j1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) :=
          (@BitVec.ofNat_add 64 j 1).symm
        have hpt0 : ptsTo 2#64 .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) = emp := by
          rw [hys_nil]; exact ptsTo_nil _ _
        refine reaches_perm_from_2nd
          (check_complete_loop hcode 2#64 ys n
            (StackBelow sp' allocSN ∗
             ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
             ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
             ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
             PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
             OptPtVecBlock m.Block 2#64 n ∗
             m.Heap (physAvail - mallocPhysCost (4 * n)) (slotsAvail - mallocSlotsCost (4 * n)) ∗
             frameR)
            postGoal rfl hn_le (by rw [hn0]; decide) n 0 _ (Nat.zero_add n)
            rfl rfl rfl rfl
            (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd => ?_))
          (by sep_rw [hrepack_pt]
              have h50_j1 : ptsTo (sp' + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 j + 1#64)) =
                  ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) := by
                rw [ha_j1]; rfl
              have h58_z : ptsTo (sp' + 0x58#64) .full (leBytes64 0#64) =
                  ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) := by
                rw [hn0]; rfl
              have hopt_z : OptPtVecBlock m.Block 2#64 n = emp := by
                simp only [OptPtVecBlock, hn0, ↓reduceIte]
              rw [h50_j1, h58_z, hopt_z, hpt0]
              simp only [emp_sepConj]
              sep_rw [m.Heap_mono (Nat.sub_le physAvail (mallocPhysCost (4 * n)))
                                  (Nat.sub_le slotsAvail (mallocSlotsCost (4 * n)))]
              sep_perm)
        refine reaches_perm_from_2nd
          (hk 2#64 rb_out (by change (2#64).toNat + 4 * n ≤ 2 ^ 64; rw [hn0]; decide)
            hsp h29 h14 h24 h25 h26 h27 h28
            (by rw [hsimd]) (by rw [hsimd]; exact hv9) (by rw [hsimd]; exact hv10)
            (by simp only [d11To15, hsimd]))
          (by sep_perm)
      · exfalso; simp [hn0] at hbr_z2
    · have hn_pos : 1 ≤ n := by
        by_contra h0; have hz : n = 0 := by omega
        rw [hz] at hbr_n0; simp at hbr_n0
      sym_steps
      have hv4cc := hpl.ven_next_chunk 0x4cc (by decide)
      have hv4d8 := hpl.ven_next_chunk 0x4d8 (by decide)
      sym_call hdeps.shim_ok
      have hcs_s := ‹CalleeSavedPreserved _ _›
      sym_steps
      have _hpure_a :
          1 ≤ (BitVec.ofNat 64 (4 * n)).toNat ∧ (BitVec.ofNat 64 (4 * n)).toNat ≤ MAX_MALLOC_REQ ∧
            (2#64 : BitVec 64).toNat ≤ 16 ∧
            (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (4 * n)).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 (4 * n)).toNat ≤ physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 (4 * n)).toNat ≤ slotsAvail := by
        have hto : (BitVec.ofNat 64 (4 * n)).toNat = 4 * n := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hto, show (2#64 : BitVec 64).toNat = 2 from rfl]
        exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega, hphys, hslots⟩
      have hall := hdeps.alloc_ok physAvail slotsAvail
      sym_call hall
      have hcs_a := ‹CalleeSavedPreserved _ _›
      have hsimd_step {a b : MachineRegs} (hcs : CalleeSavedPreserved a b) :
          b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
          b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
          d11To15 b = d11To15 a := ⟨hcs.d9_eq, hcs.d10_eq, d11To15_of_cs hcs⟩
      have hv9_a := (hsimd_step hcs_a).1.trans ((hsimd_step hcs_s).1.trans hv9)
      have hv10_a := (hsimd_step hcs_a).2.1.trans ((hsimd_step hcs_s).2.1.trans hv10)
      have hd11_a := (hsimd_step hcs_a).2.2.trans (hsimd_step hcs_s).2.2
      refine reaches_pull_alloc_enum fun ptVecPtr hpt_eq ⟨hpt_ne, hpt_al16, _, hpt_bnd_raw⟩ => ?_
      have hto4n : (BitVec.ofNat 64 (4 * n)).toNat = 4 * n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hpt_eq] at hpt_al16 hpt_bnd_raw ⊢; rw [hto4n] at hpt_bnd_raw ⊢; clear hpt_eq
      have hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64 := hpt_bnd_raw
      sym_steps
      sym_branch hbr_oom
      · exfalso; simp at hbr_oom; exact hpt_ne hbr_oom
      · sym_branch hbr_nz
        · let loopFrame : SepProp :=
            ptsToUninit (sp' + 0x50#64) 8 ∗ ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
            ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
            ptsToU64 slotPtr .full (BitVec.ofNat 64 ysCap) ∗ ptsToU64 (slotPtr + 8#64) .full ysPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗ ysTail ∗
            PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
            PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1)) ∗
            OptPtVecBlock m.Block ptVecPtr n ∗ StackBelow sp' allocSN ∗
            m.Heap (physAvail - mallocPhysCost (4 * n)) (slotsAvail - mallocSlotsCost (4 * n)) ∗ frameR
          have hjoin_554 : ∀ rb_mid : MachineRegs,
              rb_mid.sp = sp' → rb_mid.x29 = rb_in.x29 → rb_mid.x14 = BitVec.ofNat 64 j →
              rb_mid.x24 = BitVec.ofNat 64 n → rb_mid.x25 = 0x7ffffffffffffffe#64 →
              rb_mid.x26 = BitVec.ofNat 64 (4 * n) → rb_mid.x27 = 24#64 → rb_mid.x28 = ptVecPtr →
              rb_mid.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
              rb_mid.simd.v9.truncate 64 = 0x0003000200010000#64 →
              rb_mid.simd.v10.truncate 64 = 0x0004000400040004#64 →
              d11To15 rb_mid = d11To15 rb_in →
              Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x554)
                (ctx ∗ regsOwn rb_mid ∗ ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
                 ptsTo ysPtr .full (gf16ListLeBytes ys) ∗ loopFrame) postGoal := by
            intro rb_mid hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m hv4_m hv9_m hv10_m hd11_m
            have hrb_m : rb_mid = { rb_mid with
                sp := sp', x14 := BitVec.ofNat 64 j, x24 := BitVec.ofNat 64 n,
                x25 := 0x7ffffffffffffffe#64, x26 := BitVec.ofNat 64 (4 * n),
                x27 := 24#64, x28 := ptVecPtr } := by
              cases rb_mid; dsimp only at hsp_m h14_m h24_m h25_m h26_m h27_m h28_m
              subst hsp_m h14_m h24_m h25_m h26_m h27_m h28_m; rfl
            rw [hrb_m]; clear hrb_m
            dsimp only [loopFrame]
            sym_steps to 0x564
            have h50_j1 : ptsTo (sp' + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 j + 1#64)) =
                ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) := by
              rw [(@BitVec.ofNat_add 64 j 1).symm]; rfl
            refine reaches_perm_from_2nd
              (check_complete_loop hcode ptVecPtr ys n
                (StackBelow sp' allocSN ∗
                 ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
                 ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
                 ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
                 PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗ OptPtVecBlock m.Block ptVecPtr n ∗
                 m.Heap (physAvail - mallocPhysCost (4 * n)) (slotsAvail - mallocSlotsCost (4 * n)) ∗ frameR)
                postGoal rfl hn_max hpt_bnd n 0 _ (Nat.zero_add n) rfl rfl rfl rfl
                (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd => ?_))
              (by rw [h50_j1]; sep_rw [hrepack_pt]; sep_perm)
            refine reaches_perm_from_2nd
              (hk ptVecPtr rb_out hpt_bnd hsp (h29.trans h29_m) h14 h24 h25 h26 h27 h28
                (by rw [hsimd]; exact hv4_m) (by rw [hsimd]; exact hv9_m)
                (by rw [hsimd]; exact hv10_m) (by simp only [d11To15, hsimd]; exact hd11_m))
              (by sep_perm)
          have hopt_pack : m.Block ptVecPtr (4 * n) ⊢ OptPtVecBlock m.Block ptVecPtr n := by
            unfold OptPtVecBlock; simp only [show n ≠ 0 by omega, ↓reduceIte]
            exact pure_sepConj_intro_left ⟨hpt_ne, by omega⟩ Entails.rfl
          have hu64_58 : ptsTo (sp' + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 n)) =
              ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) := rfl
          have hys_ne_nil : ys ≠ [] := by
            intro hnil; dsimp only [n] at hn_pos; rw [hnil] at hn_pos; simp at hn_pos
          have hv4_pack : (0x00080008000800080008000800080008#128 : BitVec 128) =
              pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 := by decide
          sym_steps
          sym_branch hbr_lt4
          · sym_steps to 0x534
            refine reaches_perm_from_2nd
              (enum_scalar_from_534 hcode ptVecPtr ysPtr ys 0 n loopFrame _ postGoal
                hn_max hpt_bnd hys_bnd hys_ne_nil (Nat.zero_add n) rfl rfl rfl rfl
                (fun rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m hsimd_m => ?_))
              (by rw [hu64_58]; sep_rw [hopt_pack]; dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
            refine reaches_perm_from_2nd
              (hjoin_554 rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m
                (by rw [hsimd_m]; exact hv4_pack) (by rw [hsimd_m]; exact hv9_a)
                (by rw [hsimd_m]; exact hv10_a) (by simp only [d11To15, hsimd_m]; exact hd11_a))
              (by dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
          · have hge4 : 4 ≤ n := by
              simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at hbr_lt4
              omega
            sym_steps to 0x518
            refine step_ccmp hcode ccmp_518_ok fun _ => ?_
            sym_branch hbr_alias
            · sym_steps to 0x534
              refine reaches_perm_from_2nd
                (enum_scalar_from_534 hcode ptVecPtr ysPtr ys 0 n loopFrame _ postGoal
                  hn_max hpt_bnd hys_bnd hys_ne_nil (Nat.zero_add n) rfl rfl rfl rfl
                  (fun rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m hsimd_m => ?_))
                (by rw [hu64_58]; sep_rw [hopt_pack]; dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
              refine reaches_perm_from_2nd
                (hjoin_554 rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m
                  (by rw [hsimd_m]; exact hv4_pack) (by rw [hsimd_m]; exact hv9_a)
                  (by rw [hsimd_m]; exact hv10_a) (by simp only [d11To15, hsimd_m]; exact hd11_a))
                (by dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
            · sym_steps
              sym_branch hbr_ge16
              · have hge16 : 16 ≤ n := by
                  simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at hbr_ge16
                  omega
                sym_steps to 0x107c
                let n16 := n / 16 * 16
                let blocks16 := n / 16
                have hand16 : BitVec.ofNat 64 n &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 n16 :=
                  bv_and_mask16_eq hn_max
                have hv5_pack : (0x00100010001000100010001000100010#128 : BitVec 128) =
                    pack8h 16#16 16#16 16#16 16#16 16#16 16#16 16#16 16#16 := by decide
                refine reaches_perm_from_2nd
                  (enum_neon16_loop hcode ptVecPtr ysPtr n n16 loopFrame postGoal
                    hn_max rfl hpt_bnd hys_bnd blocks16 0 ys _
                    (by omega) (by dsimp [n16, blocks16]; omega) (Nat.zero_add n)
                    hand16 rfl (by simp) (by simp)
                    (by rw [hand16]; dsimp [n16, blocks16]; rw [Nat.mul_comm])
                    rfl rfl rfl rfl hv4_pack hv5_pack hv9_a hv10_a
                    (fun rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m hv4_m hv9_m hv10_m hd11_m => ?_))
                  (by rw [hu64_58]; sep_rw [hopt_pack]; dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
                refine reaches_perm_from_2nd
                  (hjoin_554 rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m
                    hv4_m hv9_m hv10_m (hd11_m.trans hd11_a))
                  (by dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
              · sym_steps to 0x10b0
                refine reaches_perm_from_2nd
                  (enum_neon4_from_10b0 hcode ptVecPtr ysPtr ys 0 n loopFrame _ postGoal
                    hn_max hpt_bnd hys_bnd (by decide) (by omega) (Nat.zero_add n)
                    rfl rfl rfl rfl hv9_a hv10_a
                    (fun rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m hv4_m hv9_m hv10_m hd11_m => ?_))
                  (by rw [hu64_58]; sep_rw [hopt_pack]; dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
                refine reaches_perm_from_2nd
                  (hjoin_554 rb_m hsp_m h29_m h14_m h24_m h25_m h26_m h27_m h28_m
                    (hv4_m.trans hv4_pack) hv9_m hv10_m (hd11_m.trans hd11_a))
                  (by dsimp only [loopFrame]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
        · exfalso
          have hne0 : BitVec.ofNat 64 n ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
            change n = 0 at ht; omega
          simp [hne0] at hbr_nz

end EnumTop

end LibsignalBinary.Proofs.Spqr.PolyNextChunkEnum
