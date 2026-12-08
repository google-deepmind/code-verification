/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLetSimp

/-!
# Kyber-1024 `v` & `w` `InvNTT` Exports and Post-Loops (`Ntt1024InvV`)

Re-exports the unrolled `v` `InvNTT` specifications (`Ntt1024InvV0`, `Ntt1024InvV1`,
`Ntt1024InvV2`) and proves:
1. The byte-identical 16-iteration encrypt `v` post-loop (`subAtom 4230`,
   `kyberEncapsNeonAtom +0xa9b4..+0xaa40` = `kyberDecapsNeonAtom +0xe310..+0xe39c`:
   `Mont1441 + e2 + mPoly + Barrett`), establishing `PolyBounded16 1664 vOut ∧ PolyRepresents vOut
   (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec)`;
2. The 16-iteration decrypt `w` post-loop (`subAtom 4231`, `kyberDecapsNeonAtom +0x3824..+0x38a4`:
   `v - Mont1441(s^T u) + Barrett`), establishing `PolyBounded16 1664 wOut ∧ PolyRepresents wOut
   (polySub vSpec (polyInvNtt (vecDotNtt 4 sHat uHat)))` for Round-3 Kyber-1024
   (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Reaches MachineRegs regsOwn ptsToU128 sepConj sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 polyAdd polySub polyInvNtt vecDotNtt neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  vecDotNtt_canonical simdBarrett8h simdBarrett8h_eq_mla
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots loopPairInv
  polyPairRange_split polyPairRange_snoc polyPairRange_uncons
  loopPairInv_zero loopPairInv_sixteen
  simdAdd8h_comm simdMontMul8h_1441_precomp
  simdNegMontMul8h_1441_add_right simdNegMontMul8h_1441_add_left
  vEncPostPoly16 wDecPostPoly16
  polyVec128_vEncPostPoly16 polyVec128_wDecPostPoly16
  vEncPostPoly16_spec wDecPostPoly16_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (reaches_cps_subslice_noRelocs)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0 (
  EncVUnrolledRegsPreserved encVUnrolledVec32_spec encVUnrolled_spec
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV1 (
  DecVUnrolledRegsPreserved decVUnrolledVec32_spec decVUnrolled_spec
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2 (
  Dec1VUnrolledRegsPreserved dec1VUnrolledVec32_spec dec1VUnrolled_spec
)

private theorem apply_seg_hnext {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp} {rb1 : MachineRegs} {MR1 MR2 : SepProp}
    {post : BitVec 64 → SepProp}
    (heq : MR1 = MR2)
    (hcont : Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR2) post) :
    Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR1) post := by
  rw [heq]; exact hcont

private theorem polyVecSlots_split_at (base : BitVec 64) (dq : Dfrac) (p : Poly16)
    {iter : Nat} (hiter : iter < 16) :
    polyVecSlots base dq p =
      (polyPairRange base dq p 0 iter ∗
       ptsToU128 (base + BitVec.ofNat 64 (32 * iter)) dq
         (PolyVec128 p ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩) ∗
       ptsToU128 (base + BitVec.ofNat 64 (32 * iter + 16)) dq
         (PolyVec128 p ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
       polyPairRange base dq p (iter + 1) (15 - iter)) := by
  have h16 : (16 : Nat) = iter + (16 - iter) := by omega
  conv => lhs; unfold polyVecSlots; rw [h16]
  rw [polyPairRange_split base dq p 0 iter (16 - iter)]
  have hz : 0 + iter = iter := by omega
  rw [hz, polyPairRange_uncons hiter]

private theorem vEncPost_lo_eq (inv e2 mPoly : Poly16) (vIdx : Fin 32) :
    simdBarrett8h
      (simdAdd8h (simdAdd8h (PolyVec128 e2 vIdx) (PolyVec128 mPoly vIdx))
        (simdMontMul8h (PolyVec128 inv vIdx) (dup8x16 1441#16))) =
    PolyVec128 (vEncPostPoly16 inv e2 mPoly) vIdx := by
  rw [simdAdd8h_comm (PolyVec128 e2 vIdx) (PolyVec128 mPoly vIdx), polyVec128_vEncPostPoly16]

private theorem vEncPost_hi_eq (inv e2 mPoly : Poly16) (vIdx : Fin 32) :
    simdBarrett8h
      (simdAdd8h (simdMontMul8h (PolyVec128 inv vIdx) (dup8x16 1441#16))
        (simdAdd8h (PolyVec128 e2 vIdx) (PolyVec128 mPoly vIdx))) =
    PolyVec128 (vEncPostPoly16 inv e2 mPoly) vIdx := by
  rw [simdAdd8h_comm _ (simdAdd8h _ _),
      simdAdd8h_comm (PolyVec128 e2 vIdx) (PolyVec128 mPoly vIdx),
      polyVec128_vEncPostPoly16]

/-! ## 1. Shared Encrypt `v` Post-Loop (`subAtom 4230`, `enc +0xa9b4` = `dec +0xe310`) -/

@[expose] def vEncPostAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4230 (lit_slice_bytes% kyberEncapsNeonAtom 0xa9b4 0x8c)
theorem vEncPostAtom_len : vEncPostAtom.bytes.length = 0x8c := by decide +kernel
theorem vEncPostAtom_norel : vEncPostAtom.relocs = [] := rfl
theorem vEncPostAtom_align : Nat.max vEncPostAtom.align 4 % 4 = 0 := rfl

/-- Registers preserved across `vEncPostAtom` (clobbers `x8..x11` and `v0..v7`). -/
@[expose] def VEncPostRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧
  rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧
  rb.x14 = rb0.x14 ∧ rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧
  rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧
  rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧
  rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧
  rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧
  rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧
  rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31

theorem VEncPostRegsPreserved_refl (rb : MachineRegs) : VEncPostRegsPreserved rb rb := by
  simp [VEncPostRegsPreserved]

theorem VEncPostRegsPreserved_trans {a b c : MachineRegs}
    (h1 : VEncPostRegsPreserved a b) (h2 : VEncPostRegsPreserved b c) :
    VEncPostRegsPreserved a c := by
  simp only [VEncPostRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem vEncPostAtom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (vBase e2Base mBase : BitVec 64) (dqE dqM : Dfrac) (inv e2 mPoly : Poly16)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = vBase + BitVec.ofNat 64 (32 * iter + 16))
    (hx9 : rb.x9 = mBase + BitVec.ofNat 64 (32 * iter + 16))
    (hx10 : rb.x10 = e2Base + BitVec.ofNat 64 (32 * iter + 16))
    (hx11 : rb.x11 = BitVec.ofNat 64 (16 - iter))
    (hw12 : rb.x12.truncate 16 = 1441#16)
    (hw13 : rb.x13.truncate 16 = 55457#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 1024#16)
    (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', VEncPostRegsPreserved rb rb' →
      rb'.x8 = vBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x9 = mBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x10 = e2Base + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x11 = BitVec.ofNat 64 (16 - (iter + 1)) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr vEncPostAtom.id
         else plCode.atomAddr vEncPostAtom.id + 0x8c#64)
        (CodeAtomLoaded vEncPostAtom plCode ∗ regsOwn rb' ∗
          loopPairInv vBase .full inv (vEncPostPoly16 inv e2 mPoly) (iter + 1) ∗
          polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post) :
    Reaches onExit (plCode.atomAddr vEncPostAtom.id)
      (CodeAtomLoaded vEncPostAtom plCode ∗ regsOwn rb ∗
        loopPairInv vBase .full inv (vEncPostPoly16 inv e2 mPoly) iter ∗
        polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr vEncPostAtom.id)).symm]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hv16_a : vBase + BitVec.ofNat 64 (32 * iter + 16) =
      (vBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have he16_a : e2Base + BitVec.ofNat 64 (32 * iter + 16) =
      (e2Base + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm16_a : mBase + BitVec.ofNat 64 (32 * iter + 16) =
      (mBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter,
      polyVecSlots_split_at e2Base dqE e2 hiter,
      polyVecSlots_split_at mBase dqM mPoly hiter,
      hv16_a, he16_a, hm16_a, ← hneg16]
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at hx8 hx9 hx10 hx11 hw12 hw13 hv16 hv17 hv18 hv19 ⊢
  subst rx8; subst rx9; subst rx10; subst rx11; subst rv16; subst rv17; subst rv18; subst rv19
  sym_inv_seg vEncPostAtom vEncPostAtom_len vEncPostAtom_norel vEncPostAtom_align to 0x88
  have hx8_a : (vBase + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      vBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx8_b : BitVec.ofNat 64 (32 * iter + 16 + 32) =
      BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx9_a : (mBase + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      mBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx10_a : (e2Base + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      e2Base + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx11_a : BitVec.ofNat 64 (16 - iter) - 1#64 = BitVec.ofNat 64 (16 - (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hx11_b : BitVec.ofNat 64 (16 - iter + 18446744073709551615) =
      BitVec.ofNat 64 (16 - (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hx11_c : BitVec.ofNat 64 (15 - iter) = BitVec.ofNat 64 (16 - (iter + 1)) := by
    rw [show 15 - iter = 16 - (iter + 1) by omega]
  simp_inv_lets [
    hw12, hw13, simdMontMul8h_1441_precomp, simdBarrett8h_eq_mla,
    vEncPost_lo_eq inv e2 mPoly ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩,
    vEncPost_hi_eq inv e2 mPoly ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩,
    hx8_a, hx9_a, hx10_a, hx8_b, hx11_a, hx11_b, hx11_c
  ]
  rw [hneg16, ← hv16_a, ← he16_a, ← hm16_a]
  refine apply_seg_hnext
    (MR2 := loopPairInv vBase .full inv (vEncPostPoly16 inv e2 mPoly) (iter + 1) ∗
      polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R)
    (by
      dsimp only [loopPairInv]
      rw [polyVecSlots_split_at e2Base dqE e2 hiter,
          polyVecSlots_split_at mBase dqM mPoly hiter,
          show 16 - (iter + 1) = 15 - iter by omega,
          ← polyPairRange_snoc vBase .full (vEncPostPoly16 inv e2 mPoly) iter]
      dsimp only [ptsToU128]; sep_perm) ?_
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [VEncPostRegsPreserved]) rfl rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [VEncPostRegsPreserved]) rfl rfl rfl rfl

private theorem vEncPostAtom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
      (vBase e2Base mBase : BitVec 64) (dqE dqM : Dfrac) (inv e2 mPoly : Poly16)
      (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      VEncPostRegsPreserved rb0 rb →
      rb.x8 = vBase + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x9 = mBase + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x10 = e2Base + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x11 = BitVec.ofNat 64 (16 - iter) →
      rb0.x12.truncate 16 = 1441#16 →
      rb0.x13.truncate 16 = 55457#16 →
      rb0.simd.v16 = dup8x16 3329#16 →
      rb0.simd.v17 = dup8x16 20159#16 →
      rb0.simd.v18 = dup8x16 1024#16 →
      rb0.simd.v19 = dup8x16 0xf2ff#16 →
      (∀ rb', VEncPostRegsPreserved rb0 rb' →
        rb'.x8 = vBase + 528#64 →
        rb'.x9 = mBase + 528#64 →
        rb'.x10 = e2Base + 528#64 →
        rb'.x11 = 0#64 →
        Reaches onExit (plCode.atomAddr vEncPostAtom.id + 0x8c#64)
          (CodeAtomLoaded vEncPostAtom plCode ∗ regsOwn rb' ∗
            loopPairInv vBase .full inv (vEncPostPoly16 inv e2 mPoly) 16 ∗
            polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post) →
      Reaches onExit (plCode.atomAddr vEncPostAtom.id)
        (CodeAtomLoaded vEncPostAtom plCode ∗ regsOwn rb ∗
          loopPairInv vBase .full inv (vEncPostPoly16 inv e2 mPoly) iter ∗
          polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode vBase e2Base mBase dqE dqM inv e2 mPoly rb0 rb R post hpres0
      hx8 hx9 hx10 hx11 hw12 hw13 hv16 hv17 hv18 hv19 hnext
    have hp0 := hpres0; simp only [VEncPostRegsPreserved] at hp0
    refine vEncPostAtom_iter_step onExit plCode vBase e2Base mBase dqE dqM inv e2 mPoly
      iter (by omega) rb R post hx8 hx9 hx10 hx11
      (by simp [hp0, hw12]) (by simp [hp0, hw13])
      (by simp [hp0, hv16]) (by simp [hp0, hv17]) (by simp [hp0, hv18]) (by simp [hp0, hv19])
      (fun rb1 hp1 hx8_1 hx9_1 hx10_1 hx11_1 => ?_)
    have hpres1 := VEncPostRegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx8_1 hx9_1 hx10_1 hx11_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      exact ih (iter + 1) (by omega) hpos' onExit plCode vBase e2Base mBase dqE dqM inv e2 mPoly
        rb0 rb1 R post hpres1 hx8_1 hx9_1 hx10_1 hx11_1 hw12 hw13 hv16 hv17 hv18 hv19 hnext

theorem vEncPostAtom_spec
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (vBase e2Base mBase : BitVec 64) (dqE dqM : Dfrac) (inv e2 mPoly : Poly16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = vBase + 16#64)
    (hx9 : rb.x9 = mBase + 16#64)
    (hx10 : rb.x10 = e2Base + 16#64)
    (hx11 : rb.x11 = 16#64)
    (hw12 : rb.x12.truncate 16 = 1441#16)
    (hw13 : rb.x13.truncate 16 = 55457#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 1024#16)
    (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', VEncPostRegsPreserved rb rb' →
      rb'.x8 = vBase + 528#64 →
      rb'.x9 = mBase + 528#64 →
      rb'.x10 = e2Base + 528#64 →
      rb'.x11 = 0#64 →
      Reaches onExit (plCode.atomAddr vEncPostAtom.id + 0x8c#64)
        (CodeAtomLoaded vEncPostAtom plCode ∗ regsOwn rb' ∗
          polyVecSlots vBase .full (vEncPostPoly16 inv e2 mPoly) ∗
          polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post) :
    Reaches onExit (plCode.atomAddr vEncPostAtom.id)
      (CodeAtomLoaded vEncPostAtom plCode ∗ regsOwn rb ∗
        polyVecSlots vBase .full inv ∗
        polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post := by
  rw [← loopPairInv_zero vBase .full inv (vEncPostPoly16 inv e2 mPoly)]
  refine vEncPostAtom_loop_from 16 0 rfl (by decide) onExit plCode vBase e2Base mBase dqE dqM
    inv e2 mPoly rb rb R post (VEncPostRegsPreserved_refl rb)
    hx8 hx9 hx10 hx11 hw12 hw13 hv16 hv17 hv18 hv19 (fun rb' hpres hx8' hx9' hx10' hx11' => ?_)
  rw [loopPairInv_sixteen]
  exact hnext rb' hpres hx8' hx9' hx10' hx11'

/-- Lift of `vEncPostAtom_spec` to `kyberEncapsNeonAtom +0xa9b4..+0xaa40` with pure
    `PolyBounded16 1664` and `PolyRepresents` soundness on `vecDotNtt 4 tHat rHat`. -/
theorem encVPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vBase e2Base mBase : BitVec 64) (dqE dqM : Dfrac)
    (dot e2 mPoly : Poly16) (tHat rHat : Array Poly) (e2Spec mSpec : Poly)
    (hbnd : PolyBounded16 8704 dot)
    (hrep : PolyRepresentsMontInv dot (vecDotNtt 4 tHat rHat))
    (he2_b : PolyBounded16 2 e2) (he2_r : PolyRepresents e2 e2Spec)
    (hm_b : PolyBounded16 1665 mPoly) (hm_r : PolyRepresents mPoly mSpec)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = vBase + 16#64)
    (hx9 : rb.x9 = mBase + 16#64)
    (hx10 : rb.x10 = e2Base + 16#64)
    (hx11 : rb.x11 = 16#64)
    (hw12 : rb.x12.truncate 16 = 1441#16)
    (hw13 : rb.x13.truncate 16 = 55457#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 1024#16)
    (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', VEncPostRegsPreserved rb rb' →
      rb'.x8 = vBase + 528#64 →
      rb'.x9 = mBase + 528#64 →
      rb'.x10 = e2Base + 528#64 →
      rb'.x11 = 0#64 →
      let vOut := vEncPostPoly16 (neonInvNttMontgomery16 dot) e2 mPoly
      PolyBounded16 1664 vOut →
      PolyRepresents vOut (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa40#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots vBase .full vOut ∗
          polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xa9b4#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots vBase .full (neonInvNttMontgomery16 dot) ∗
        polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post := by
  have hpure := vEncPostPoly16_spec hbnd hrep (vecDotNtt_canonical 4 tHat rHat)
    he2_b he2_r hm_b hm_r
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := vEncPostAtom.bytes)
    (idx := 4230) (start := 0xa9b4) (len := 0x8c) (endOff := 0xaa40)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hsub : subAtom 4230 vEncPostAtom.bytes = vEncPostAtom := rfl
  rw [hsub] at hback ⊢
  rw [sepConj_assoc (regsOwn rb), sepConj_assoc (polyVecSlots vBase .full _),
      sepConj_assoc (polyVecSlots e2Base dqE e2), sepConj_assoc (polyVecSlots mBase dqM mPoly)]
  refine vEncPostAtom_spec onExit plCode vBase e2Base mBase dqE dqM
    (neonInvNttMontgomery16 dot) e2 mPoly rb _ post
    hx8 hx9 hx10 hx11 hw12 hw13 hv16 hv17 hv18 hv19 (fun rb' hpres hx8' hx9' hx10' hx11' => ?_)
  rw [← sepConj_assoc (polyVecSlots mBase dqM mPoly),
      ← sepConj_assoc (polyVecSlots e2Base dqE e2),
      ← sepConj_assoc (polyVecSlots vBase .full _),
      ← sepConj_assoc (regsOwn rb')]
  exact hback _ (hnext rb' hpres hx8' hx9' hx10' hx11' hpure.1 hpure.2)

/-- Lift of `vEncPostAtom_spec` to `kyberDecapsNeonAtom +0xe310..+0xe39c` (`0` byte diffs with
    `enc +0xa9b4..+0xaa40`) with pure `PolyBounded16 1664` and `PolyRepresents` soundness. -/
theorem decVPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vBase e2Base mBase : BitVec 64) (dqE dqM : Dfrac)
    (dot e2 mPoly : Poly16) (tHat rHat : Array Poly) (e2Spec mSpec : Poly)
    (hbnd : PolyBounded16 8704 dot)
    (hrep : PolyRepresentsMontInv dot (vecDotNtt 4 tHat rHat))
    (he2_b : PolyBounded16 2 e2) (he2_r : PolyRepresents e2 e2Spec)
    (hm_b : PolyBounded16 1665 mPoly) (hm_r : PolyRepresents mPoly mSpec)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = vBase + 16#64)
    (hx9 : rb.x9 = mBase + 16#64)
    (hx10 : rb.x10 = e2Base + 16#64)
    (hx11 : rb.x11 = 16#64)
    (hw12 : rb.x12.truncate 16 = 1441#16)
    (hw13 : rb.x13.truncate 16 = 55457#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 1024#16)
    (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', VEncPostRegsPreserved rb rb' →
      rb'.x8 = vBase + 528#64 →
      rb'.x9 = mBase + 528#64 →
      rb'.x10 = e2Base + 528#64 →
      rb'.x11 = 0#64 →
      let vOut := vEncPostPoly16 (neonInvNttMontgomery16 dot) e2 mPoly
      PolyBounded16 1664 vOut →
      PolyRepresents vOut (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 tHat rHat)) e2Spec) mSpec) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe39c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots vBase .full vOut ∗
          polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe310#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots vBase .full (neonInvNttMontgomery16 dot) ∗
        polyVecSlots e2Base dqE e2 ∗ polyVecSlots mBase dqM mPoly ∗ R) post := by
  have hpure := vEncPostPoly16_spec hbnd hrep (vecDotNtt_canonical 4 tHat rHat)
    he2_b he2_r hm_b hm_r
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := vEncPostAtom.bytes)
    (idx := 4230) (start := 0xe310) (len := 0x8c) (endOff := 0xe39c)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hsub : subAtom 4230 vEncPostAtom.bytes = vEncPostAtom := rfl
  rw [hsub] at hback ⊢
  rw [sepConj_assoc (regsOwn rb), sepConj_assoc (polyVecSlots vBase .full _),
      sepConj_assoc (polyVecSlots e2Base dqE e2), sepConj_assoc (polyVecSlots mBase dqM mPoly)]
  refine vEncPostAtom_spec onExit plCode vBase e2Base mBase dqE dqM
    (neonInvNttMontgomery16 dot) e2 mPoly rb _ post
    hx8 hx9 hx10 hx11 hw12 hw13 hv16 hv17 hv18 hv19 (fun rb' hpres hx8' hx9' hx10' hx11' => ?_)
  rw [← sepConj_assoc (polyVecSlots mBase dqM mPoly),
      ← sepConj_assoc (polyVecSlots e2Base dqE e2),
      ← sepConj_assoc (polyVecSlots vBase .full _),
      ← sepConj_assoc (regsOwn rb')]
  exact hback _ (hnext rb' hpres hx8' hx9' hx10' hx11' hpure.1 hpure.2)

/-! ## 2. Decrypt `w` Post-Loop (`subAtom 4231`, `kyberDecapsNeonAtom +0x3824..+0x38a4`) -/

@[expose] def wDecPostAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4231 (lit_slice_bytes% kyberDecapsNeonAtom 0x3824 0x80)
theorem wDecPostAtom_len : wDecPostAtom.bytes.length = 0x80 := by decide +kernel
theorem wDecPostAtom_norel : wDecPostAtom.relocs = [] := rfl
theorem wDecPostAtom_align : Nat.max wDecPostAtom.align 4 % 4 = 0 := rfl

/-- Registers preserved across `wDecPostAtom` (clobbers `x8, x12, x13` and `v0..v4`). -/
@[expose] def WDecPostRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧
  rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x9 = rb0.x9 ∧ rb.x10 = rb0.x10 ∧
  rb.x11 = rb0.x11 ∧ rb.x14 = rb0.x14 ∧ rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧
  rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
  rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v5 = rb0.simd.v5 ∧ rb.simd.v6 = rb0.simd.v6 ∧ rb.simd.v7 = rb0.simd.v7 ∧
  rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧
  rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧
  rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧
  rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧
  rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧
  rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31

theorem WDecPostRegsPreserved_refl (rb : MachineRegs) : WDecPostRegsPreserved rb rb := by
  simp [WDecPostRegsPreserved]

theorem WDecPostRegsPreserved_trans {a b c : MachineRegs}
    (h1 : WDecPostRegsPreserved a b) (h2 : WDecPostRegsPreserved b c) :
    WDecPostRegsPreserved a c := by
  simp only [WDecPostRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem wDecPostAtom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (wBase vBase : BitVec 64) (dqV : Dfrac) (vPoly inv : Poly16)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * iter))
    (hw9 : rb.x9.truncate 16 = 1441#16)
    (hw10 : rb.x10.truncate 16 = 55457#16)
    (hx11 : rb.x11 = vBase)
    (hx19 : rb.x19 = wBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = dup8x16 20159#16)
    (hv7 : rb.simd.v7 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', WDecPostRegsPreserved rb rb' →
      rb'.x8 = BitVec.ofNat 64 (32 * (iter + 1)) →
      rb'.x12 = wBase + BitVec.ofNat 64 (32 * iter) →
      rb'.x13 = vBase + BitVec.ofNat 64 (32 * iter) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr wDecPostAtom.id
         else plCode.atomAddr wDecPostAtom.id + 0x80#64)
        (CodeAtomLoaded wDecPostAtom plCode ∗ regsOwn rb' ∗
          loopPairInv wBase .full inv (wDecPostPoly16 vPoly inv) (iter + 1) ∗
          polyVecSlots vBase dqV vPoly ∗ R) post) :
    Reaches onExit (plCode.atomAddr wDecPostAtom.id)
      (CodeAtomLoaded wDecPostAtom plCode ∗ regsOwn rb ∗
        loopPairInv wBase .full inv (wDecPostPoly16 vPoly inv) iter ∗
        polyVecSlots vBase dqV vPoly ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr wDecPostAtom.id)).symm]
  have hw16 : wBase + BitVec.ofNat 64 (32 * iter + 16) =
      (wBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hv16_a : vBase + BitVec.ofNat 64 (32 * iter + 16) =
      (vBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, polyVecSlots_split_at vBase dqV vPoly hiter, hw16, hv16_a]
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at hx8 hw9 hw10 hx11 hx19 hv5 hv6 hv7 hv16 ⊢
  subst rx8; subst rx11; subst rx19; subst rv5; subst rv6; subst rv7; subst rv16
  sym_inv_seg wDecPostAtom wDecPostAtom_len wDecPostAtom_norel wDecPostAtom_align to 0x7c
  have hx8_a : BitVec.ofNat 64 (32 * iter) + 32#64 = BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [← BitVec.ofNat_add, show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx8_b : BitVec.ofNat 64 (32 * iter + 32) = BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [show 32 * iter + 32 = 32 * (iter + 1) by omega]
  simp_inv_lets [
    hw9, hw10, simdNegMontMul8h_1441_add_right, simdNegMontMul8h_1441_add_left,
    simdBarrett8h_eq_mla,
    (polyVec128_wDecPostPoly16 vPoly inv ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩).symm,
    (polyVec128_wDecPostPoly16 vPoly inv ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩).symm,
    hx8_a, hx8_b
  ]
  rw [← hw16, ← hv16_a]
  refine apply_seg_hnext
    (MR2 := loopPairInv wBase .full inv (wDecPostPoly16 vPoly inv) (iter + 1) ∗
      polyVecSlots vBase dqV vPoly ∗ R)
    (by
      dsimp only [loopPairInv]
      rw [polyVecSlots_split_at vBase dqV vPoly hiter,
          show 16 - (iter + 1) = 15 - iter by omega,
          ← polyPairRange_snoc wBase .full (wDecPostPoly16 vPoly inv) iter]
      dsimp only [ptsToU128]; sep_perm) ?_
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [WDecPostRegsPreserved]) rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [WDecPostRegsPreserved]) rfl rfl rfl

private theorem wDecPostAtom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
      (wBase vBase : BitVec 64) (dqV : Dfrac) (vPoly inv : Poly16)
      (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      WDecPostRegsPreserved rb0 rb →
      rb.x8 = BitVec.ofNat 64 (32 * iter) →
      rb0.x9.truncate 16 = 1441#16 →
      rb0.x10.truncate 16 = 55457#16 →
      rb0.x11 = vBase →
      rb0.x19 = wBase →
      rb0.simd.v5 = dup8x16 3329#16 →
      rb0.simd.v6 = dup8x16 20159#16 →
      rb0.simd.v7 = dup8x16 1024#16 →
      rb0.simd.v16 = dup8x16 0xf2ff#16 →
      (∀ rb', WDecPostRegsPreserved rb0 rb' →
        rb'.x8 = 512#64 →
        rb'.x12 = wBase + 480#64 →
        rb'.x13 = vBase + 480#64 →
        Reaches onExit (plCode.atomAddr wDecPostAtom.id + 0x80#64)
          (CodeAtomLoaded wDecPostAtom plCode ∗ regsOwn rb' ∗
            loopPairInv wBase .full inv (wDecPostPoly16 vPoly inv) 16 ∗
            polyVecSlots vBase dqV vPoly ∗ R) post) →
      Reaches onExit (plCode.atomAddr wDecPostAtom.id)
        (CodeAtomLoaded wDecPostAtom plCode ∗ regsOwn rb ∗
          loopPairInv wBase .full inv (wDecPostPoly16 vPoly inv) iter ∗
          polyVecSlots vBase dqV vPoly ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode wBase vBase dqV vPoly inv rb0 rb R post hpres0
      hx8 hw9 hw10 hx11 hx19 hv5 hv6 hv7 hv16 hnext
    have hp0 := hpres0; simp only [WDecPostRegsPreserved] at hp0
    refine wDecPostAtom_iter_step onExit plCode wBase vBase dqV vPoly inv iter (by omega)
      rb R post hx8 (by simp [hp0, hw9]) (by simp [hp0, hw10])
      (by simp [hp0, hx11]) (by simp [hp0, hx19])
      (by simp [hp0, hv5]) (by simp [hp0, hv6]) (by simp [hp0, hv7]) (by simp [hp0, hv16])
      (fun rb1 hp1 hx8_1 hx12_1 hx13_1 => ?_)
    have hpres1 := WDecPostRegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx8_1 hx12_1 hx13_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      exact ih (iter + 1) (by omega) hpos' onExit plCode wBase vBase dqV vPoly inv
        rb0 rb1 R post hpres1 hx8_1 hw9 hw10 hx11 hx19 hv5 hv6 hv7 hv16 hnext

/-- 16-iteration decrypt `w` post-loop (`kyberDecapsNeonAtom +0x3824..+0x38a4`:
    `v - Mont1441(s^T u) + Barrett`) with pure `PolyBounded16 1664` and `PolyRepresents`
    soundness on `vecDotNtt 4 sHat uHat`. -/
theorem dec1WPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (wBase vBase : BitVec 64) (dqV : Dfrac)
    (vPoly dot : Poly16) (sHat uHat : Array Poly) (vSpec : Poly)
    (hbnd : PolyBounded16 8704 dot)
    (hrep : PolyRepresentsMontInv dot (vecDotNtt 4 sHat uHat))
    (hv_b : PolyBounded16 3328 vPoly) (hv_r : PolyRepresents vPoly vSpec)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64)
    (hw9 : rb.x9.truncate 16 = 1441#16)
    (hw10 : rb.x10.truncate 16 = 55457#16)
    (hx11 : rb.x11 = vBase)
    (hx19 : rb.x19 = wBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = dup8x16 20159#16)
    (hv7 : rb.simd.v7 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', WDecPostRegsPreserved rb rb' →
      rb'.x8 = 512#64 →
      rb'.x12 = wBase + 480#64 →
      rb'.x13 = vBase + 480#64 →
      let wOut := wDecPostPoly16 vPoly (neonInvNttMontgomery16 dot)
      PolyBounded16 1664 wOut →
      PolyRepresents wOut (polySub vSpec (polyInvNtt (vecDotNtt 4 sHat uHat))) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x38a4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots wBase .full wOut ∗
          polyVecSlots vBase dqV vPoly ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3824#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots wBase .full (neonInvNttMontgomery16 dot) ∗
        polyVecSlots vBase dqV vPoly ∗ R) post := by
  have hpure := wDecPostPoly16_spec hbnd hrep (vecDotNtt_canonical 4 sHat uHat) hv_b hv_r
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := wDecPostAtom.bytes)
    (idx := 4231) (start := 0x3824) (len := 0x80) (endOff := 0x38a4)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hsub : subAtom 4231 wDecPostAtom.bytes = wDecPostAtom := rfl
  rw [hsub] at hback ⊢
  rw [← loopPairInv_zero wBase .full (neonInvNttMontgomery16 dot)
        (wDecPostPoly16 vPoly (neonInvNttMontgomery16 dot)),
      sepConj_assoc (regsOwn rb), sepConj_assoc (loopPairInv _ _ _ _ _),
      sepConj_assoc (polyVecSlots vBase dqV vPoly)]
  refine wDecPostAtom_loop_from 16 0 rfl (by decide) onExit plCode wBase vBase dqV
    vPoly (neonInvNttMontgomery16 dot) rb rb _ post (WDecPostRegsPreserved_refl rb)
    hx8 hw9 hw10 hx11 hx19 hv5 hv6 hv7 hv16 (fun rb' hpres hx8' hx12' hx13' => ?_)
  rw [loopPairInv_sixteen, ← sepConj_assoc (polyVecSlots vBase dqV vPoly),
      ← sepConj_assoc (polyVecSlots wBase .full _), ← sepConj_assoc (regsOwn rb')]
  exact hback _ (hnext rb' hpres hx8' hx12' hx13' hpure.1 hpure.2)

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV
