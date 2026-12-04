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
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesLoops -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` 16-Wide Loop & `ones` Block (`PolyNextChunkBasisOnes`)

Verifies the 16-wide NEON gather/interleave loop (`0x1118 .. 0x119c`) and top-level
`next_chunk_build_ones` (`0x0820 .. 0x1258`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnes

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left
  bupd_mono bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  simdStoreRegsBytes encodeSimdSizedPure
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (ptListLeBytes ptListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom SpqrPolyExtDeps ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  enumeratePts_length SpqrPolyNextChunkPlacement d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add pack4h pack8h st2_8h_bytes_eq
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (
  enumeratePts_append list_split16 reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  reaches_bupd_from_2nd reaches_pull_alloc4 X29SimdPres reaches_x29SimdPres
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (
  completeOnes completeOnes_length completeOnes_append OnesSimdSlots ptsTo_u128_pair
  gather8h_eq_pack8h pt8_ptsTo_split
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesLoops (
  ones_scalar_from_1200 ones_neon4_from_11a8
)

section Neon16Loop
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem st2_8h_mregs_16_eq {r : MachineRegs}
    (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 16)
    (hv16 : r.simd.v16 = pack8h x0 x1 x2 x3 x4 x5 x6 x7)
    (hv17 : r.simd.v17 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) :
    leBytes128 (simdInterleaveChunk true 1#2 2 16#5 r.readVReg128 16#5) ++
      leBytes128 (simdInterleaveChunk true 1#2 2 16#5 r.readVReg128 17#5) =
      ptListLeBytes
        [ { x := ⟨x0⟩, y := ⟨1#16⟩ }, { x := ⟨x1⟩, y := ⟨1#16⟩ },
          { x := ⟨x2⟩, y := ⟨1#16⟩ }, { x := ⟨x3⟩, y := ⟨1#16⟩ },
          { x := ⟨x4⟩, y := ⟨1#16⟩ }, { x := ⟨x5⟩, y := ⟨1#16⟩ },
          { x := ⟨x6⟩, y := ⟨1#16⟩ }, { x := ⟨x7⟩, y := ⟨1#16⟩ } ] := by
  have h := st2_8h_bytes_eq 16#5 r.readVReg128 x0 x1 x2 x3 x4 x5 x6 x7
    1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 hv16 hv17
  simpa only [simdStoreRegsBytes, encodeSimdSizedPure, List.append_nil,
    show (16#5 : BitVec 5) + 1#5 = 17#5 from rfl] using h

private theorem st2_8h_mregs_2_ones_eq {r : MachineRegs}
    (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 16)
    (hv2 : r.simd.v2 = pack8h x0 x1 x2 x3 x4 x5 x6 x7)
    (hv3 : r.simd.v3 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) :
    leBytes128 (simdInterleaveChunk true 1#2 2 2#5 r.readVReg128 2#5) ++
      leBytes128 (simdInterleaveChunk true 1#2 2 2#5 r.readVReg128 3#5) =
      ptListLeBytes
        [ { x := ⟨x0⟩, y := ⟨1#16⟩ }, { x := ⟨x1⟩, y := ⟨1#16⟩ },
          { x := ⟨x2⟩, y := ⟨1#16⟩ }, { x := ⟨x3⟩, y := ⟨1#16⟩ },
          { x := ⟨x4⟩, y := ⟨1#16⟩ }, { x := ⟨x5⟩, y := ⟨1#16⟩ },
          { x := ⟨x6⟩, y := ⟨1#16⟩ }, { x := ⟨x7⟩, y := ⟨1#16⟩ } ] := by
  have h := st2_8h_bytes_eq 2#5 r.readVReg128 x0 x1 x2 x3 x4 x5 x6 x7
    1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 hv2 hv3
  simpa only [simdStoreRegsBytes, encodeSimdSizedPure, List.append_nil,
    show (2#5 : BitVec 5) + 1#5 = 3#5 from rfl] using h

set_option maxHeartbeats 1200000 in
/-- 16-wide NEON `ones` loop (`0x1118 .. 0x119c -> 0x11a0`). -/
private theorem ones_neon16_loop
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr onesPtr : BitVec 64) (n n16' : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hn16_le : n16' ≤ n)
    (_hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (_ho_bnd : onesPtr.toNat + 4 * n ≤ 2 ^ 64) :
    ∀ (blocks16 cur : Nat) (ysRem : List GF16) (frameR : SepProp) (rb : MachineRegs),
      1 ≤ blocks16 → cur + 16 * blocks16 = n16' → cur + ysRem.length = n →
      rb.x10 = (ptVecPtr + BitVec.ofNat 64 (4 * cur)) + 0x20#64 →
      rb.x11 = (onesPtr + BitVec.ofNat 64 (4 * cur)) + 0x20#64 →
      rb.x12 = BitVec.ofNat 64 (16 * blocks16) →
      rb.simd.v17 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 →
        rb_out.x8 = rb.x8 → rb_out.x9 = rb.x9 → rb_out.x15 = rb.x15 →
        rb_out.x24 = rb.x24 → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = rb.x28 →
        rb_out.simd.v6 = rb.simd.v6 →
        rb_out.simd.v8 = rb.simd.v8 → rb_out.simd.v9 = rb.simd.v9 →
        rb_out.simd.v10 = rb.simd.v10 → rb_out.simd.v11 = rb.simd.v11 →
        rb_out.simd.v12 = rb.simd.v12 → rb_out.simd.v13 = rb.simd.v13 →
        rb_out.simd.v14 = rb.simd.v14 → rb_out.simd.v15 = rb.simd.v15 →
        rb_out.simd.v17 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x11a0)
          (ctx ∗ regsOwn rb_out ∗
           ptsTo (onesPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (completeOnes cur (n16' - cur))) ∗
           ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * n16')) (4 * (n - n16')) ∗
           ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1118)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * cur)) (4 * (n - cur)) ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
         frameR) postGoal := by
  intro blocks16
  induction blocks16 with
  | zero => intro _ _ _ _ h1; omega
  | succ b' ih =>
    intro cur ysRem frameR rb _ hb_sum hys_sum hx10 hx11 hx12 hv17 hk
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, tail, hys_eq⟩ :=
      list_split16 ysRem (by omega)
    subst hys_eq
    simp only [List.cons_append, List.nil_append] at hys_sum ⊢
    simp only [List.length_cons] at hys_sum
    have hys_decomp : (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 ::
        y8 :: y9 :: y10 :: y11 :: y12 :: y13 :: y14 :: y15 :: tail) =
        ([y0, y1, y2, y3, y4, y5, y6, y7] ++ [y8, y9, y10, y11, y12, y13, y14, y15] ++ tail) := rfl
    let ptLo := ptVecPtr + BitVec.ofNat 64 (4 * cur)
    let ptHi := ptLo + 0x20#64
    let oLo := onesPtr + BitVec.ofNat 64 (4 * cur)
    let oHi := oLo + 0x20#64
    have hpt_split16 :
        ptsTo ptLo .full
          (ptListLeBytes (PolyEncoder.enumeratePts cur
            (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 ::
             y8 :: y9 :: y10 :: y11 :: y12 :: y13 :: y14 :: y15 :: tail))) =
        (ptsToU128 ptLo .full
           (pack8h (BitVec.ofNat 16 cur) y0.value (BitVec.ofNat 16 (cur + 1)) y1.value
                   (BitVec.ofNat 16 (cur + 2)) y2.value (BitVec.ofNat 16 (cur + 3)) y3.value) ∗
         ptsToU64 (ptLo + 16#64) .full
           ((pack4h (BitVec.ofNat 16 (cur + 4)) y4.value (BitVec.ofNat 16 (cur + 5)) y5.value).truncate 64) ∗
         ptsToU32 (ptLo + 24#64) .full (y6.value ++ BitVec.ofNat 16 (cur + 6)) ∗
         ptsToU16 (ptLo + 28#64) .full (BitVec.ofNat 16 (cur + 7)) ∗
         ptsToU16 (ptLo + 30#64) .full y7.value ∗
         ptsToU128 ptHi .full
           (pack8h (BitVec.ofNat 16 (cur + 8)) y8.value (BitVec.ofNat 16 (cur + 9)) y9.value
                   (BitVec.ofNat 16 (cur + 10)) y10.value (BitVec.ofNat 16 (cur + 11)) y11.value) ∗
         ptsToU64 (ptHi + 16#64) .full
           ((pack4h (BitVec.ofNat 16 (cur + 12)) y12.value (BitVec.ofNat 16 (cur + 13)) y13.value).truncate 64) ∗
         ptsToU32 (ptHi + 24#64) .full (y14.value ++ BitVec.ofNat 16 (cur + 14)) ∗
         ptsToU16 (ptHi + 28#64) .full (BitVec.ofNat 16 (cur + 15)) ∗
         ptsToU16 (ptHi + 30#64) .full y15.value ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 16))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (cur + 16) tail))) := by
      rw [hys_decomp, enumeratePts_append, enumeratePts_append]
      have hl32a : (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7])).length = 32 := rfl
      have hl32b : (ptListLeBytes (PolyEncoder.enumeratePts (cur + 8) [y8, y9, y10, y11, y12, y13, y14, y15])).length = 32 := rfl
      rw [show ([y0, y1, y2, y3, y4, y5, y6, y7] : List GF16).length = 8 from rfl,
          show ([y0, y1, y2, y3, y4, y5, y6, y7] ++ [y8, y9, y10, y11, y12, y13, y14, y15] : List GF16).length = 16 from rfl,
          ptListLeBytes_append, ptListLeBytes_append]
      have ha0 := ptsTo_append (addr := ptLo) (dq := .full)
        (bs1 := ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7]) ++
               ptListLeBytes (PolyEncoder.enumeratePts (cur + 8) [y8, y9, y10, y11, y12, y13, y14, y15]))
        (bs2 := ptListLeBytes (PolyEncoder.enumeratePts (cur + 16) tail))
        (by rw [List.length_append, hl32a, hl32b, ptListLeBytes_length, enumeratePts_length]; omega)
      have ha1 := ptsTo_append (addr := ptLo) (dq := .full)
        (bs1 := ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7]))
        (bs2 := ptListLeBytes (PolyEncoder.enumeratePts (cur + 8) [y8, y9, y10, y11, y12, y13, y14, y15]))
        (by rw [hl32a, hl32b]; decide)
      have he1 : PolyEncoder.enumeratePts cur [y0, y1, y2, y3, y4, y5, y6, y7] =
          [ { x := ⟨BitVec.ofNat 16 cur⟩, y := y0 }, { x := ⟨BitVec.ofNat 16 (cur + 1)⟩, y := y1 },
            { x := ⟨BitVec.ofNat 16 (cur + 2)⟩, y := y2 }, { x := ⟨BitVec.ofNat 16 (cur + 3)⟩, y := y3 },
            { x := ⟨BitVec.ofNat 16 (cur + 4)⟩, y := y4 }, { x := ⟨BitVec.ofNat 16 (cur + 5)⟩, y := y5 },
            { x := ⟨BitVec.ofNat 16 (cur + 6)⟩, y := y6 }, { x := ⟨BitVec.ofNat 16 (cur + 7)⟩, y := y7 } ] := rfl
      have he2 : PolyEncoder.enumeratePts (cur + 8) [y8, y9, y10, y11, y12, y13, y14, y15] =
          [ { x := ⟨BitVec.ofNat 16 (cur + 8)⟩, y := y8 }, { x := ⟨BitVec.ofNat 16 (cur + 9)⟩, y := y9 },
            { x := ⟨BitVec.ofNat 16 (cur + 10)⟩, y := y10 }, { x := ⟨BitVec.ofNat 16 (cur + 11)⟩, y := y11 },
            { x := ⟨BitVec.ofNat 16 (cur + 12)⟩, y := y12 }, { x := ⟨BitVec.ofNat 16 (cur + 13)⟩, y := y13 },
            { x := ⟨BitVec.ofNat 16 (cur + 14)⟩, y := y14 }, { x := ⟨BitVec.ofNat 16 (cur + 15)⟩, y := y15 } ] := rfl
      rw [ha0, List.length_append, hl32a, hl32b, show (32 + 32 : Nat) = 64 from rfl,
          show ptLo + BitVec.ofNat 64 64 = ptVecPtr + BitVec.ofNat 64 (4 * (cur + 16)) by
            dsimp [ptLo]; rw [bv_add_ofNat_add]; exact congrArg (fun k => ptVecPtr + BitVec.ofNat 64 k) (by omega),
          ha1, hl32a, show ptLo + BitVec.ofNat 64 32 = ptHi from rfl,
          he1, he2, pt8_ptsTo_split ptLo, pt8_ptsTo_split ptHi]
      simp only [sepConj_assoc]
    have ho_split16 :
        ptsToUninit oLo (4 * (n - cur)) =
        (ptsToUninit oLo 32 ∗ ptsToUninit oHi 32 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (cur + 16))) (4 * (n - (cur + 16)))) := by
      dsimp only [oLo, oHi]
      rw [show 4 * (n - cur) = 32 + (32 + 4 * (n - (cur + 16))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          bv_add_ofNat_add, bv_add_ofNat_add, show 4 * cur + 32 + 32 = 4 * (cur + 16) by omega]
    change Reaches _ _ (ctx ∗ regsOwn rb ∗ ptsToUninit oLo (4 * (n - cur)) ∗ ptsTo ptLo .full _ ∗ frameR) _
    rw [hpt_split16, ho_split16]
    have hrb : rb = { rb with
        x10 := ptHi, x11 := oHi, x12 := BitVec.ofNat 64 (16 * (b' + 1)),
        simd := { rb.simd with v17 := pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 } } := by
      cases rb; rename_i simd; cases simd
      dsimp only [ptHi, ptLo, oHi, oLo] at hx10 hx11 hx12 hv17 ⊢
      subst hx10 hx11 hx12 hv17; rfl
    rw [hrb]; clear hrb hx10 hx11 hx12 hv17
    generalize hptL : ptLo = pL; generalize hoL : oLo = oBase
    have hpHi : ptHi = pL + 0x20#64 := by dsimp [ptHi]; rw [hptL]
    have hoHi : oHi = oBase + 0x20#64 := by dsimp [oHi]; rw [hoL]
    rw [hpHi, hoHi]
    dsimp only [ptsToU32]
    sym_steps
    simp only [BitVec.or_self]
    rw [← hptL, ← hoL]; clear hptL hoL hpHi hoHi pL oBase
    have hv16_g := gather8h_eq_pack8h
      (BitVec.ofNat 16 cur) y0.value (BitVec.ofNat 16 (cur + 1)) y1.value
      (BitVec.ofNat 16 (cur + 2)) y2.value (BitVec.ofNat 16 (cur + 3)) y3.value
      (BitVec.ofNat 16 (cur + 4)) y4.value (BitVec.ofNat 16 (cur + 5)) y5.value
      (BitVec.ofNat 16 (cur + 6)) y6.value (BitVec.ofNat 16 (cur + 7))
    have hv2_g := gather8h_eq_pack8h
      (BitVec.ofNat 16 (cur + 8)) y8.value (BitVec.ofNat 16 (cur + 9)) y9.value
      (BitVec.ofNat 16 (cur + 10)) y10.value (BitVec.ofNat 16 (cur + 11)) y11.value
      (BitVec.ofNat 16 (cur + 12)) y12.value (BitVec.ofNat 16 (cur + 13)) y13.value
      (BitVec.ofNat 16 (cur + 14)) y14.value (BitVec.ofNat 16 (cur + 15))
    dsimp only at hv16_g hv2_g
    have hx12_sub : BitVec.ofNat 64 (16 * (b' + 1)) - 0x10#64 = BitVec.ofNat 64 (16 * b') := by
      rw [show 16 * (b' + 1) = 16 * b' + 16 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have ho16_join :
        (ptsTo oLo .full
           (ptListLeBytes [ { x := ⟨BitVec.ofNat 16 cur⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 1)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 2)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 3)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 4)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 5)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 6)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 7)⟩, y := ⟨1#16⟩ } ]) ∗
         ptsTo (oLo + 0x20#64) .full
           (ptListLeBytes [ { x := ⟨BitVec.ofNat 16 (cur + 8)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 9)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 10)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 11)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 12)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 13)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 14)⟩, y := ⟨1#16⟩ },
                            { x := ⟨BitVec.ofNat 16 (cur + 15)⟩, y := ⟨1#16⟩ } ])) =
        ptsTo oLo .full (ptListLeBytes (completeOnes cur 16)) := by
      have hc0 : [ { x := ⟨BitVec.ofNat 16 cur⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 1)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 2)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 3)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 4)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 5)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 6)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 7)⟩, y := ⟨1#16⟩ } ] = completeOnes cur 8 := rfl
      have hc1 : [ { x := ⟨BitVec.ofNat 16 (cur + 8)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 9)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 10)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 11)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 12)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 13)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 14)⟩, y := ⟨1#16⟩ },
                   { x := ⟨BitVec.ofNat 16 (cur + 15)⟩, y := ⟨1#16⟩ } ] = completeOnes (cur + 8) 8 := rfl
      rw [hc0, hc1, show (16 : Nat) = 8 + 8 from rfl, completeOnes_append, ptListLeBytes_append]
      have happ := ptsTo_append (addr := oLo) (dq := .full)
        (bs1 := ptListLeBytes (completeOnes cur 8))
        (bs2 := ptListLeBytes (completeOnes (cur + 8) 8))
        (by rw [ptListLeBytes_length, completeOnes_length, ptListLeBytes_length, completeOnes_length]; decide)
      rw [happ]; rfl
    have ho_full_join :
        (ptsTo oLo .full (ptListLeBytes (completeOnes cur 16)) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * (cur + 16))) .full
           (ptListLeBytes (completeOnes (cur + 16) (n16' - (cur + 16))))) =
        ptsTo oLo .full (ptListLeBytes (completeOnes cur (n16' - cur))) := by
      dsimp only [oLo]
      have hl64 : (ptListLeBytes (completeOnes cur 16)).length = 64 := rfl
      have happ := ptsTo_append (addr := onesPtr + BitVec.ofNat 64 (4 * cur)) (dq := .full)
        (bs1 := ptListLeBytes (completeOnes cur 16))
        (bs2 := ptListLeBytes (completeOnes (cur + 16) (n16' - (cur + 16))))
        (by rw [hl64, ptListLeBytes_length, completeOnes_length]; omega)
      rw [show n16' - cur = 16 + (n16' - (cur + 16)) by omega,
          completeOnes_append, ptListLeBytes_append, happ, hl64,
          bv_add_ofNat_add, show 4 * cur + 64 = 4 * (cur + 16) by omega]
    sym_branch hbr_more
    · rcases b' with _ | b2
      · exfalso; simp at hbr_more
      · refine reaches_perm_from_2nd
          (ih (cur + 16) tail
            (ptsTo oLo .full (ptListLeBytes (completeOnes cur 16)) ∗
             ptsToU128 ptLo .full
               (pack8h (BitVec.ofNat 16 cur) y0.value (BitVec.ofNat 16 (cur + 1)) y1.value
                       (BitVec.ofNat 16 (cur + 2)) y2.value (BitVec.ofNat 16 (cur + 3)) y3.value) ∗
             ptsToU64 (ptLo + 16#64) .full
               ((pack4h (BitVec.ofNat 16 (cur + 4)) y4.value (BitVec.ofNat 16 (cur + 5)) y5.value).truncate 64) ∗
             ptsToU32 (ptLo + 24#64) .full (y6.value ++ BitVec.ofNat 16 (cur + 6)) ∗
             ptsToU16 (ptLo + 28#64) .full (BitVec.ofNat 16 (cur + 7)) ∗
             ptsToU16 (ptLo + 30#64) .full y7.value ∗
             ptsToU128 ptHi .full
               (pack8h (BitVec.ofNat 16 (cur + 8)) y8.value (BitVec.ofNat 16 (cur + 9)) y9.value
                       (BitVec.ofNat 16 (cur + 10)) y10.value (BitVec.ofNat 16 (cur + 11)) y11.value) ∗
             ptsToU64 (ptHi + 16#64) .full
               ((pack4h (BitVec.ofNat 16 (cur + 12)) y12.value (BitVec.ofNat 16 (cur + 13)) y13.value).truncate 64) ∗
             ptsToU32 (ptHi + 24#64) .full (y14.value ++ BitVec.ofNat 16 (cur + 14)) ∗
             ptsToU16 (ptHi + 28#64) .full (BitVec.ofNat 16 (cur + 15)) ∗
             ptsToU16 (ptHi + 30#64) .full y15.value ∗ frameR) _
            (by omega) (by omega) (by omega)
            (by dsimp only [ptLo]
                rw [bv_add_ofNat_add ptVecPtr (4 * cur) (32 + 64),
                    bv_add_ofNat_add ptVecPtr (4 * (cur + 16)) 32]
                exact congrArg (fun k => ptVecPtr + BitVec.ofNat 64 k) (by omega))
            (by dsimp only [oLo]
                rw [bv_add_ofNat_add onesPtr (4 * cur) (32 + 64),
                    bv_add_ofNat_add onesPtr (4 * (cur + 16)) 32]
                exact congrArg (fun k => onesPtr + BitVec.ofNat 64 k) (by omega))
            hx12_sub rfl
            (fun rb_o hsp h29 hx8 hx9 hx15 h24 h25 h26 h27 h28 hv6 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv17_o => ?_))
          (by rw [st2_8h_mregs_16_eq _ _ _ _ _ _ _ _ hv16_g rfl,
                  st2_8h_mregs_2_ones_eq _ _ _ _ _ _ _ _ hv2_g rfl]
              dsimp only [ptsToU32, ptHi]; sep_rw [ho16_join]; sep_perm)
        refine reaches_perm_from_2nd
          (hk rb_o hsp h29 hx8 hx9 hx15 h24 h25 h26 h27 h28 hv6 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv17_o)
          (by dsimp only [ptsToU32] at hpt_split16; sep_rw [ho_full_join]; sep_rw [hpt_split16.symm]; dsimp only [List.cons_append, List.nil_append]; sep_perm)
    · rcases b' with _ | b2
      · have hc16 : n16' = cur + 16 := by omega
        refine reaches_perm_from_2nd
          (hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        rw [st2_8h_mregs_16_eq _ _ _ _ _ _ _ _ hv16_g rfl,
            st2_8h_mregs_2_ones_eq _ _ _ _ _ _ _ _ hv2_g rfl]
        dsimp only [ptsToU32] at hpt_split16 ⊢
        sep_rw [ho16_join]
        rw [show n16' - cur = 16 by omega, hc16]
        sep_rw [hpt_split16.symm]; dsimp only [List.cons_append, List.nil_append]; sep_perm
      · exfalso
        have h16_lt : 16 * (b2 + 1 + 1) < 2 ^ 64 := by omega
        have hne16 : BitVec.ofNat 64 (16 * (b2 + 1 + 1)) ≠ 16#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16_lt] at ht
          change 16 * (b2 + 2) = 16 at ht; omega
        simp [hne16] at hbr_more

end Neon16Loop

/-! ## 4. Top-Level `0x0820 .. 0x1258` `ones` Construction Block Contract -/

section BuildOnes
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  (m : MallocngIface onExit pl)

private theorem onesSimdSlots_intro (sp' : BitVec 64) (q_d0 q_f0 : BitVec 128) :
    (ptsToU128 (sp' + 0xd0#64) .full q_d0 ∗
     ptsToU128 (sp' + 0xe0#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
     ptsToU128 (sp' + 0xf0#64) .full q_f0 ∗
     ptsToU128 (sp' + 0x100#64) .full (pack4h 1#16 1#16 1#16 1#16)) ⊢ OnesSimdSlots sp' :=
  sepConj_mono (sepExists_intro _ q_d0) (sepConj_mono Entails.rfl
    (sepConj_mono (sepExists_intro _ q_f0) Entails.rfl))

private theorem reaches_unpack_onesSimdSlots {pc sp' : BitVec 64}
    {A B C D rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ q_d0 q_f0 : BitVec 128,
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗
        ptsTo (sp' + 0xd0#64) .full
          (leBytes128 q_d0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
        ptsTo (sp' + 0xf0#64) .full
          (leBytes128 q_f0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)) ∗
        rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ OnesSimdSlots sp' ∗ rest) post := by
  unfold OnesSimdSlots
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    (∃ₛ q_d0 : BitVec 128, ptsToU128 (sp' + 0xd0#64) .full q_d0) ∗
    (A ∗ B ∗ C ∗ D ∗ ptsToU128 (sp' + 0xe0#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
     (∃ₛ q_f0 : BitVec 128, ptsToU128 (sp' + 0xf0#64) .full q_f0) ∗
     ptsToU128 (sp' + 0x100#64) .full (pack4h 1#16 1#16 1#16 1#16) ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro q_d0
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    (∃ₛ q_f0 : BitVec 128, ptsToU128 (sp' + 0xf0#64) .full q_f0) ∗
    (A ∗ B ∗ C ∗ D ∗
     (ptsToU128 (sp' + 0xd0#64) .full q_d0 ∗
      ptsToU128 (sp' + 0xe0#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
     ptsToU128 (sp' + 0x100#64) .full (pack4h 1#16 1#16 1#16 1#16) ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro q_f0
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    A ∗ B ∗ C ∗ D ∗
    (ptsToU128 (sp' + 0xd0#64) .full q_d0 ∗
     ptsToU128 (sp' + 0xe0#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
    (ptsToU128 (sp' + 0xf0#64) .full q_f0 ∗
     ptsToU128 (sp' + 0x100#64) .full (pack4h 1#16 1#16 1#16 1#16)) ∗ rest) ?_
  rw [← bv_add_ofNat_add sp' 0xd0 16, ← ptsTo_u128_pair,
      ← bv_add_ofNat_add sp' 0xf0 16, ← ptsTo_u128_pair]
  exact Reaches.mono_pre (by sep_perm) (hk q_d0 q_f0)

private theorem ite_elim_any {α : Type _} {P : Prop} (d : Decidable P) (t e v : α)
    (ht : P → t = v) (hf : ¬ P → e = v) :
    @ite α P d t e = v := by
  cases d with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact hf hnp

set_option maxHeartbeats 1200000 in
/-- Allocates and populates `onesPtr` (`0x0820 .. 0x1258`), preserving `OnesSimdSlots sp'`. -/
theorem next_chunk_build_ones [SepPersistent ctx]
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (physCur slotsCur : Nat) (rb0 rb : MachineRegs)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ ys.length) (hn_max : ys.length ≤ 65536)
    (hsp_align : sp'.toNat % 16 = 0)
    (hpt_bnd : ptVecPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hphys : mallocPhysCost (4 * ys.length) ≤ physCur)
    (hslots : mallocSlotsCost (4 * ys.length) ≤ slotsCur)
    (hsp_c : rb.sp = sp')
    (hx25 : rb.x25 = 0x7ffffffffffffffe#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (4 * ys.length))
    (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hpres : X29SimdPres rb0 rb)
    (hk : ∀ (onesPtr : BitVec 64) (rb_out : MachineRegs),
      onesPtr ≠ 0#64 → onesPtr.toNat % 2 = 0 → onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64 →
      rb_out.sp = sp' →
      rb_out.x1 = BitVec.ofNat 64 (24 * ys.length) →
      rb_out.x24 = onesPtr →
      rb_out.x25 = 0x7ffffffffffffffe#64 →
      rb_out.x26 = BitVec.ofNat 64 (4 * ys.length) →
      rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
      X29SimdPres rb0 rb_out →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1258)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
         OnesSimdSlots sp' ∗
         ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 ys.length)) ∗
         m.Block onesPtr (4 * ys.length) ∗
         m.Heap (physCur - mallocPhysCost (4 * ys.length))
                (slotsCur - mallocSlotsCost (4 * ys.length)) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x820)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       OnesSimdSlots sp' ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physCur slotsCur ∗
       frameR) postGoal := by
  let n := ys.length
  refine reaches_unpack_onesSimdSlots fun q_d0 q_f0 => ?_
  have hrb : rb = { rb with
      sp := sp', x25 := 0x7ffffffffffffffe#64,
      x26 := BitVec.ofNat 64 (4 * n), x27 := 24#64, x28 := ptVecPtr } := by
    cases rb; dsimp only [n] at hsp_c hx25 hx26 hx27 hx28
    subst hsp_c hx25 hx26 hx27 hx28; rfl
  rw [hrb]; clear hrb hsp_c hx25 hx26 hx27 hx28
  have _v1 := hpl.ven_next_chunk 0x820 (by decide)
  have _v2 := hpl.ven_next_chunk 0x82c (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  have hto4n : (BitVec.ofNat 64 (4 * n)).toNat = 4 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have _hpure_a :
      1 ≤ (BitVec.ofNat 64 (4 * n)).toNat ∧ (BitVec.ofNat 64 (4 * n)).toNat ≤ MAX_MALLOC_REQ ∧
        (2#64 : BitVec 64).toNat ≤ 16 ∧
        (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (4 * n)).toNat ∧
        mallocPhysCost (BitVec.ofNat 64 (4 * n)).toNat ≤ physCur ∧
        mallocSlotsCost (BitVec.ofNat 64 (4 * n)).toNat ≤ slotsCur := by
    rw [hto4n, show (2#64 : BitVec 64).toNat = 2 from rfl]
    exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega, hphys, hslots⟩
  have hall := hdeps.alloc_ok physCur slotsCur
  sym_call hall
  refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun onesPtr ho_eq ⟨ho_ne, ho_al16, _, ho_bnd_raw⟩ => ?_
  rw [ho_eq] at ho_al16 ho_bnd_raw ⊢; rw [hto4n] at ho_bnd_raw ⊢; clear ho_eq
  have ho_bnd : onesPtr.toNat + 4 * n ≤ 2 ^ 64 := ho_bnd_raw; clear ho_bnd_raw
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact ho_ne hbr_oom
  · sym_steps to 0x850
    have hsimd_uninit :
        (ptsTo (sp' + 0xf0#64) .full (leBytes128 q_f0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)) ∗
         ptsTo (sp' + 0xd0#64) .full
           (leBytes128 q_d0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16))) ⊢
        |==> (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) := by
      refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) ?_
      exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by
        change (ptsToUninit (sp' + 0xf0#64) 32 ∗ ptsToUninit (sp' + 0xd0#64) 32) ⊢ _
        sep_perm))
    refine reaches_bupd_from_2nd
      (Q_rest := (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) ∗
        (StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsToUninit onesPtr (4 * n) ∗ m.Block onesPtr (4 * n) ∗
         m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗ frameR))
      ?_ ?_
    · have hjoin_122c : ∀ rb_m : MachineRegs,
          rb_m.sp = sp' →
          rb_m.x24 = onesPtr →
          rb_m.x25 = 0x7ffffffffffffffe#64 →
          rb_m.x26 = BitVec.ofNat 64 (4 * n) →
          rb_m.x27 = 24#64 →
          rb_m.x28 = ptVecPtr →
          rb_m.simd.v6 = pack4h 1#16 1#16 1#16 1#16 →
          rb_m.simd.v17 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 →
          X29SimdPres rb0 rb_m →
          Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x122c)
            (ctx ∗ regsOwn rb_m ∗ StackBelow sp' allocSN ∗
             ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
             ptsToUninit (sp' + 0xd0#64) 32 ∗
             ptsToUninit (sp' + 0xf0#64) 32 ∗
             ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
             ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n)) ∗
             m.Block onesPtr (4 * n) ∗
             m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗
             frameR) postGoal := by
        intro rb_m hsp_m h24_m h25_m h26_m h27_m h28_m hv6_m hv17_m hpres_m
        have hrb_m : rb_m = { rb_m with
            sp := sp', x24 := onesPtr, x25 := 0x7ffffffffffffffe#64,
            x26 := BitVec.ofNat 64 (4 * n), x27 := 24#64, x28 := ptVecPtr,
            simd := { rb_m.simd with
              v6 := pack4h 1#16 1#16 1#16 1#16,
              v17 := pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 } } := by
          cases rb_m; rename_i simd; cases simd
          dsimp only at hsp_m h24_m h25_m h26_m h27_m h28_m hv6_m hv17_m
          subst hsp_m h24_m h25_m h26_m h27_m h28_m hv6_m hv17_m; rfl
        rw [hrb_m]; clear hrb_m
        sym_steps
        sym_branch hbr_ovf24
        · exfalso
          simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at hbr_ovf24
          change 0x0555555555555555 < n at hbr_ovf24; omega
        · sym_steps to 0x1258
          have hx1_24n : ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) =
              BitVec.ofNat 64 (24 * n) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          refine reaches_perm_from_2nd
            (hk onesPtr _ ho_ne (by omega) ho_bnd rfl (by dsimp only; exact hx1_24n) rfl rfl rfl rfl rfl hpres_m.congr) ?_
          rw [ptsTo_u128_pair (sp' + 0xd0#64), bv_add_ofNat_add sp' 0xd0 16,
              ptsTo_u128_pair (sp' + 0xf0#64), bv_add_ofNat_add sp' 0xf0 16]
          have hpack_slots := onesSimdSlots_intro sp' rb_m.simd.v16 rb_m.simd.v5
          sep_rw [hpack_slots]; sep_perm
      have hys_ne : ys ≠ [] := by
        intro hnil; rw [hnil] at hn1; simp at hn1
      sym_steps
      sym_branch hbr_ge5
      · have hge5 : 5 ≤ n := by
          simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hbr_ge5; omega
        sym_steps
        sym_branch hbr_ge17
        · have hge17 : 17 ≤ n := by
            simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hbr_ge17; omega
          let tail16 := if n % 16 = 0 then 16 else n % 16
          let n16' := n - tail16
          let blocks16 := n16' / 16
          have htail16_bnd : 1 ≤ tail16 ∧ tail16 ≤ 16 := by dsimp [tail16]; split <;> omega
          have hb16_pos : 1 ≤ blocks16 ∧ 16 * blocks16 = n16' ∧ n16' % 4 = 0 := by
            dsimp [blocks16, n16', tail16]; split <;> omega
          have hand15 : BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)]
            exact Nat.and_two_pow_sub_one_eq_mod n 4
          have hcsel16_t (hc : (BitVec.ofNat 64 n &&& 0xf#64 == 0#64) = true) :
              BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = BitVec.ofNat 64 tail16 := by
            rw [hand15] at hc
            have hm0 : n % 16 = 0 := by
              rw [beq_iff_eq] at hc
              have ht := congrArg BitVec.toNat hc
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
              exact ht
            dsimp only [tail16]; rw [ite_eq_left_iff.mpr fun h => absurd hm0 h]; rfl
          have hcsel16_f (hc : ¬ (BitVec.ofNat 64 n &&& 0xf#64 == 0#64) = true) :
              BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 tail16 := by
            rw [hand15] at hc ⊢
            have hm0 : n % 16 ≠ 0 := by
              intro h0; apply hc; rw [h0]; rfl
            dsimp only [tail16]; rw [ite_eq_right_iff.mpr fun h => absurd h hm0]
          have hsub16 : BitVec.ofNat 64 n - BitVec.ofNat 64 tail16 = BitVec.ofNat 64 n16' := by
            have hle : tail16 ≤ n := by omega
            dsimp only [n16']
            conv_lhs => rw [← Nat.sub_add_cancel hle]
            rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
          sym_steps to 0x1118
          refine reaches_perm_from_2nd
            (ones_neon16_loop hcode ptVecPtr onesPtr n n16' postGoal hn_max (by omega) hpt_bnd ho_bnd
              blocks16 0 ys
              (StackBelow sp' allocSN ∗
               ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
               ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
               m.Block onesPtr (4 * n) ∗
               m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗
               frameR) _
              hb16_pos.1 (by omega) (Nat.zero_add n)
              (by simp) (by simp)
              (by dsimp only
                  exact (congrArg (fun x => BitVec.ofNat 64 n - x)
                    (ite_elim_any _ _ _ _ hcsel16_t hcsel16_f)).trans
                    (hsub16.trans (congrArg (BitVec.ofNat 64) hb16_pos.2.1.symm)))
              rfl
              (fun rb_16 hsp_16 h29_16 hx8_16 hx9_16 hx15_16 h24_16 h25_16 h26_16 h27_16 h28_16
                   hv6_16 hv8_16 hv9_16 hv10_16 hv11_16 hv12_16 hv13_16 hv14_16 hv15_16 hv17_16 => ?_))
            (by simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; sep_perm)
          have hpres_16 : X29SimdPres rb0 rb_16 := by
            refine ⟨h29_16.trans hpres2.x29, ?_, ?_, ?_⟩
            · rw [hv9_16]; exact hpres2.d9
            · rw [hv10_16]; exact hpres2.d10
            · simp only [d11To15, hv8_16, hv11_16, hv12_16, hv13_16, hv14_16, hv15_16]
              exact hpres2.d11
          have hys_split_16 :
              ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
              (ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take n16'))) ∗
               ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * n16')) .full
                 (ptListLeBytes (PolyEncoder.enumeratePts n16' (ys.drop n16')))) := by
            conv_lhs => rw [← List.take_append_drop n16' ys]
            have hlt : (ys.take n16').length = n16' := List.length_take_of_le (by omega)
            have hl1 : (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take n16'))).length = 4 * n16' := by
              rw [ptListLeBytes_length, enumeratePts_length, hlt]; omega
            rw [enumeratePts_append, hlt, Nat.zero_add, ptListLeBytes_append]
            have happ := ptsTo_append (addr := ptVecPtr) (dq := .full)
              (bs1 := ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take n16')))
              (bs2 := ptListLeBytes (PolyEncoder.enumeratePts n16' (ys.drop n16')))
              (by rw [hl1, ptListLeBytes_length, enumeratePts_length, List.length_drop]; omega)
            rw [happ, hl1]
          have ho_join_16 :
              (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n16')) ∗
               ptsTo (onesPtr + BitVec.ofNat 64 (4 * n16')) .full
                 (ptListLeBytes (completeOnes n16' (ys.drop n16').length))) =
              ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n)) := by
            have hld : (ys.drop n16').length = n - n16' := by dsimp [n]; rw [List.length_drop]
            have hl1 : (ptListLeBytes (completeOnes 0 n16')).length = 4 * n16' := by
              rw [ptListLeBytes_length, completeOnes_length]; omega
            have happ := ptsTo_append (addr := onesPtr) (dq := .full)
              (bs1 := ptListLeBytes (completeOnes 0 n16'))
              (bs2 := ptListLeBytes (completeOnes n16' (n - n16')))
              (by rw [hl1, ptListLeBytes_length, completeOnes_length]; omega)
            rw [hld]
            conv_rhs =>
              rw [show n = n16' + (n - n16') by omega, completeOnes_append, Nat.zero_add,
                  ptListLeBytes_append]
            rw [happ, hl1]
          have hrb_16_eq : rb_16 = { rb_16 with
              sp := sp', x8 := BitVec.ofNat 64 n16', x9 := BitVec.ofNat 64 tail16,
              x24 := onesPtr, x28 := ptVecPtr } := by
            have hx8' : rb_16.x8 = BitVec.ofNat 64 n16' :=
              hx8_16.trans ((congrArg (fun x => BitVec.ofNat 64 n - x)
                (ite_elim_any _ _ _ _ hcsel16_t hcsel16_f)).trans hsub16)
            have hx9' : rb_16.x9 = BitVec.ofNat 64 tail16 :=
              hx9_16.trans (ite_elim_any _ _ _ _ hcsel16_t hcsel16_f)
            cases rb_16; dsimp only at hsp_16 hx8' hx9' h24_16 h28_16
            subst hsp_16 hx8' hx9' h24_16 h28_16; rfl
          rw [hrb_16_eq]
          sym_steps
          sym_branch hbr_le4
          · have hdrop_ne : ys.drop n16' ≠ [] := by
              intro hnil; have := congrArg List.length hnil; rw [List.length_drop] at this; simp at this; omega
            refine reaches_perm_from_2nd
              (ones_scalar_from_1200 hcode sp' ptVecPtr onesPtr (ys.drop n16') n16' n
                (StackBelow sp' allocSN ∗
                 ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
                 ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n16')) ∗
                 ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take n16'))) ∗
                 m.Block onesPtr (4 * n) ∗
                 m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗
                 frameR) _ postGoal hn_max hsp_align hpt_bnd ho_bnd hdrop_ne
                (by rw [List.length_drop]; omega)
                rfl rfl (by dsimp only; rw [hx15_16]; rfl) rfl rfl
                (fun rb_o hsp_o h29_o h24_o h25_o h26_o h27_o h28_o hsimd_o => ?_))
              (by simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                  rw [show (ys.drop n16').length = n - n16' by dsimp [n]; rw [List.length_drop]]
                  sep_rw [hys_split_16]; sep_perm)
            have hpres_o : X29SimdPres rb0 rb_o := by
              refine ⟨h29_o.trans hpres_16.x29, ?_, ?_, ?_⟩
              · rw [hsimd_o]; exact hpres_16.d9
              · rw [hsimd_o]; exact hpres_16.d10
              · simp only [d11To15, hsimd_o]; exact hpres_16.d11
            refine reaches_perm_from_2nd
              (hjoin_122c rb_o hsp_o h24_o (h25_o.trans h25_16) (h26_o.trans h26_16)
                (h27_o.trans h27_16) h28_o
                (by rw [hsimd_o, hv6_16])
                (by rw [hsimd_o]; exact hv17_16) hpres_o)
              (by sep_rw [ho_join_16]; sep_rw [hys_split_16.symm]; sep_perm)
          · have hgt4 : 5 ≤ tail16 := by
              simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : tail16 < 2 ^ 64)] at hbr_le4; omega
            refine reaches_perm_from_2nd
              (ones_neon4_from_11a8 hcode sp' ptVecPtr onesPtr (ys.drop n16') n16' n
                (StackBelow sp' allocSN ∗
                 ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
                 ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n16')) ∗
                 ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take n16'))) ∗
                 m.Block onesPtr (4 * n) ∗
                 m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗
                 frameR) _ postGoal hn_max hsp_align hpt_bnd ho_bnd
                hb16_pos.2.2 (by omega) (by rw [List.length_drop]; omega)
                rfl rfl (by dsimp only; rw [hx15_16]; rfl) rfl rfl
                (by dsimp only; rw [hv6_16])
                hv17_16 hpres_16.congr
                (fun rb_o hsp_o h24_o h25_o h26_o h27_o h28_o hv6_o hv17_o hpres_o => ?_))
              (by simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                  sep_rw [hys_split_16]; sep_perm)
            refine reaches_perm_from_2nd
              (hjoin_122c rb_o hsp_o h24_o (h25_o.trans h25_16) (h26_o.trans h26_16)
                (h27_o.trans h27_16) h28_o hv6_o hv17_o hpres_o)
              (by sep_rw [ho_join_16]; sep_rw [hys_split_16.symm]; sep_perm)
        · sym_steps to 0x11a8
          refine reaches_perm_from_2nd
            (ones_neon4_from_11a8 hcode sp' ptVecPtr onesPtr ys 0 n
              (StackBelow sp' allocSN ∗
               ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
               m.Block onesPtr (4 * n) ∗
               m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗
               frameR) _ postGoal hn_max hsp_align hpt_bnd ho_bnd
              (by decide) (by omega) (Nat.zero_add n)
              rfl rfl rfl rfl rfl rfl rfl hpres2.congr
              (fun rb_o hsp_o h24_o h25_o h26_o h27_o h28_o hv6_o hv17_o hpres_o => ?_))
            (by simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; sep_perm)
          refine reaches_perm_from_2nd
            (hjoin_122c rb_o hsp_o h24_o h25_o h26_o h27_o h28_o hv6_o hv17_o hpres_o)
            (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
      · sym_steps to 0x1200
        refine reaches_perm_from_2nd
          (ones_scalar_from_1200 hcode sp' ptVecPtr onesPtr ys 0 n
            (StackBelow sp' allocSN ∗
             ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
             m.Block onesPtr (4 * n) ∗
             m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗
             frameR) _ postGoal hn_max hsp_align hpt_bnd ho_bnd hys_ne (Nat.zero_add n)
            rfl rfl rfl rfl rfl
            (fun rb_o hsp_o h29_o h24_o h25_o h26_o h27_o h28_o hsimd_o => ?_))
          (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
        have hpres_o : X29SimdPres rb0 rb_o := by
          refine ⟨h29_o.trans hpres2.x29, ?_, ?_, ?_⟩
          · rw [hsimd_o]; exact hpres2.d9
          · rw [hsimd_o]; exact hpres2.d10
          · simp only [d11To15, hsimd_o]; exact hpres2.d11
        refine reaches_perm_from_2nd
          (hjoin_122c rb_o hsp_o h24_o h25_o h26_o h27_o h28_o
            (by rw [hsimd_o]) (by rw [hsimd_o]) hpres_o)
          (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm)
    · let rest_simd : SepProp :=
        StackBelow sp' allocSN ∗
        ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
        ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
        ptsToUninit onesPtr (4 * n) ∗ m.Block onesPtr (4 * n) ∗
        m.Heap (physCur - mallocPhysCost (4 * n)) (slotsCur - mallocSlotsCost (4 * n)) ∗ frameR
      refine Entails.trans (by dsimp only [rest_simd]; sep_perm : _ ⊢
        (ptsTo (sp' + 0xf0#64) .full (leBytes128 q_f0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)) ∗
         ptsTo (sp' + 0xd0#64) .full
           (leBytes128 q_d0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16))) ∗ rest_simd) ?_
      exact Entails.trans (sepConj_mono_left _ hsimd_uninit)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [rest_simd]; sep_perm)))

end BuildOnes

end LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnes
