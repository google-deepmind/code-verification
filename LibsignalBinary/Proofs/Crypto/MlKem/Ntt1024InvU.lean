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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1 -- proof-setup: allow-public-import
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
# Kyber-1024 `u` & `u'` `InvNTT` + `Mont1441 + e1 + Barrett` Post-Loops (`Ntt1024InvU`)

Proves:
1. The 16-iteration `Mont1441 + e1 + Barrett` post-loops for `u` (`subAtom 4120`,
   `kyberEncapsNeonAtom +0x8258..+0x82d8`) and `u'` (`subAtom 4121`,
   `kyberDecapsNeonAtom +0xbbbc..+0xbc3c`);
2. Composed `len = 8..128 + Barrett + post-loop` contracts (`+0x6c94..+0x82d8` and
   `+0xa604..+0xbc3c`) establishing `PolyBounded16 1664 uOut ∧ PolyRepresents uOut
   (polyAdd (polyInvNtt (vecDotNtt 4 aRow rHat)) e1Spec)` for Round-3 Kyber-1024
   (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Reaches MachineRegs regsOwn ptsToU128 ptsToUninit sepConj sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  vecDotNtt_canonical simdBarrett8h_eq_mla
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots loopPairInv
  polyPairRange_split polyPairRange_snoc polyPairRange_uncons
  loopPairInv_zero loopPairInv_sixteen
  simdMontMul8h_1441_precomp
  uPostPoly16 polyVec128_uPostPoly16 uPostPoly16_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (reaches_cps_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU0 (
  EncUUnrolledRegsPreserved encUUnrolled_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU1 (
  DecUUnrolledRegsPreserved decUUnrolled_spec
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

/-! ## 1. `enc u` Post-Loop (`subAtom 4120`, `kyberEncapsNeonAtom +0x8258..+0x82d8`) -/

@[expose] def encUPostAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4120 (lit_slice_bytes% kyberEncapsNeonAtom 0x8258 0x80)
theorem encUPostAtom_len : encUPostAtom.bytes.length = 0x80 := by decide +kernel
theorem encUPostAtom_norel : encUPostAtom.relocs = [] := rfl
theorem encUPostAtom_align : Nat.max encUPostAtom.align 4 % 4 = 0 := rfl

/-- Registers preserved across `encUPostAtom` (clobbers `x3, x4, x9, x15` and `v1..v5`). -/
@[expose] def EncUPostRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧
  rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧
  rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v6 = rb0.simd.v6 ∧ rb.simd.v7 = rb0.simd.v7 ∧
  rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧
  rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧
  rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧
  rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧
  rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧
  rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31

theorem EncUPostRegsPreserved_refl (rb : MachineRegs) : EncUPostRegsPreserved rb rb := by
  simp [EncUPostRegsPreserved]

theorem EncUPostRegsPreserved_trans {a b c : MachineRegs}
    (h1 : EncUPostRegsPreserved a b) (h2 : EncUPostRegsPreserved b c) :
    EncUPostRegsPreserved a c := by
  simp only [EncUPostRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem encUPostAtom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase e1Base x15Init : BitVec 64) (dqE : Dfrac) (inv e1 : Poly16)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx3 : rb.x3 = BitVec.ofNat 64 (16 - iter))
    (hx9 : rb.x9 = e1Base + BitVec.ofNat 64 (32 * iter + 16))
    (hx15 : rb.x15 = x15Init + BitVec.ofNat 64 (32 * iter))
    (hx21_15 : rb.x21 + x15Init = uBase + 16#64)
    (hw22 : rb.x22.truncate 16 = 1441#16)
    (hw23 : rb.x23.truncate 16 = 55457#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', EncUPostRegsPreserved rb rb' →
      rb'.x3 = BitVec.ofNat 64 (16 - (iter + 1)) →
      rb'.x9 = e1Base + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x15 = x15Init + BitVec.ofNat 64 (32 * (iter + 1)) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr encUPostAtom.id
         else plCode.atomAddr encUPostAtom.id + 0x80#64)
        (CodeAtomLoaded encUPostAtom plCode ∗ regsOwn rb' ∗
          loopPairInv uBase .full inv (uPostPoly16 inv e1) (iter + 1) ∗
          polyVecSlots e1Base dqE e1 ∗ R) post) :
    Reaches onExit (plCode.atomAddr encUPostAtom.id)
      (CodeAtomLoaded encUPostAtom plCode ∗ regsOwn rb ∗
        loopPairInv uBase .full inv (uPostPoly16 inv e1) iter ∗
        polyVecSlots e1Base dqE e1 ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr encUPostAtom.id)).symm]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hu16 : uBase + BitVec.ofNat 64 (32 * iter + 16) =
      (uBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have he16 : e1Base + BitVec.ofNat 64 (32 * iter + 16) =
      (e1Base + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, polyVecSlots_split_at e1Base dqE e1 hiter,
      hu16, he16, ← hneg16]
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at hx3 hx9 hx15 hx21_15 hw22 hw23 hv11 hv16 hv17 hv23 ⊢
  subst rx3; subst rx9; subst rx15; subst rv11; subst rv16; subst rv17; subst rv23
  have hx4_eq : rx21 + (x15Init + BitVec.ofNat 64 (32 * iter)) =
      uBase + BitVec.ofNat 64 (32 * iter + 16) := by
    rw [← BitVec.add_assoc rx21 x15Init, hx21_15, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 16 + 32 * iter = 32 * iter + 16 by omega]
  sym_step
  rw [hx4_eq]
  sym_inv_seg encUPostAtom encUPostAtom_len encUPostAtom_norel encUPostAtom_align to 0x7c
  have hx3_a : BitVec.ofNat 64 (16 - iter) - 1#64 = BitVec.ofNat 64 (16 - (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hx3_b : BitVec.ofNat 64 (16 - iter + 18446744073709551615) =
      BitVec.ofNat 64 (16 - (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hx9_a : (e1Base + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      e1Base + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx9_b : BitVec.ofNat 64 (32 * iter + 16 + 32) =
      BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx15_a : (x15Init + BitVec.ofNat 64 (32 * iter)) + 32#64 =
      x15Init + BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx15_b : BitVec.ofNat 64 (32 * iter + 32) = BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx3_c : BitVec.ofNat 64 (15 - iter) = BitVec.ofNat 64 (16 - (iter + 1)) := by
    rw [show 15 - iter = 16 - (iter + 1) by omega]
  simp_inv_lets [
    hw22, hw23, simdMontMul8h_1441_precomp, simdBarrett8h_eq_mla,
    (polyVec128_uPostPoly16 inv e1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩).symm,
    (polyVec128_uPostPoly16 inv e1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩).symm,
    hx3_a, hx3_b, hx3_c, hx9_a, hx9_b, hx15_a, hx15_b
  ]
  rw [hneg16, ← hu16, ← he16]
  refine apply_seg_hnext
    (MR2 := loopPairInv uBase .full inv (uPostPoly16 inv e1) (iter + 1) ∗
      polyVecSlots e1Base dqE e1 ∗ R)
    (by
      dsimp only [loopPairInv]
      rw [polyVecSlots_split_at e1Base dqE e1 hiter,
          show 16 - (iter + 1) = 15 - iter by omega,
          ← polyPairRange_snoc uBase .full (uPostPoly16 inv e1) iter]
      dsimp only [ptsToU128]; sep_perm) ?_
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [EncUPostRegsPreserved]) rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [EncUPostRegsPreserved]) rfl rfl rfl

private theorem encUPostAtom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
      (uBase e1Base x15Init : BitVec 64) (dqE : Dfrac) (inv e1 : Poly16)
      (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      EncUPostRegsPreserved rb0 rb →
      rb.x3 = BitVec.ofNat 64 (16 - iter) →
      rb.x9 = e1Base + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x15 = x15Init + BitVec.ofNat 64 (32 * iter) →
      rb0.x21 + x15Init = uBase + 16#64 →
      rb0.x22.truncate 16 = 1441#16 →
      rb0.x23.truncate 16 = 55457#16 →
      rb0.simd.v11 = dup8x16 1024#16 →
      rb0.simd.v16 = dup8x16 3329#16 →
      rb0.simd.v17 = dup8x16 20159#16 →
      rb0.simd.v23 = dup8x16 0xf2ff#16 →
      (∀ rb', EncUPostRegsPreserved rb0 rb' →
        rb'.x3 = 0#64 →
        rb'.x9 = e1Base + 528#64 →
        rb'.x15 = x15Init + 512#64 →
        Reaches onExit (plCode.atomAddr encUPostAtom.id + 0x80#64)
          (CodeAtomLoaded encUPostAtom plCode ∗ regsOwn rb' ∗
            loopPairInv uBase .full inv (uPostPoly16 inv e1) 16 ∗
            polyVecSlots e1Base dqE e1 ∗ R) post) →
      Reaches onExit (plCode.atomAddr encUPostAtom.id)
        (CodeAtomLoaded encUPostAtom plCode ∗ regsOwn rb ∗
          loopPairInv uBase .full inv (uPostPoly16 inv e1) iter ∗
          polyVecSlots e1Base dqE e1 ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode uBase e1Base x15Init dqE inv e1 rb0 rb R post hpres0
      hx3 hx9 hx15 hx21_15 hw22 hw23 hv11 hv16 hv17 hv23 hnext
    have hp0 := hpres0; simp only [EncUPostRegsPreserved] at hp0
    refine encUPostAtom_iter_step onExit plCode uBase e1Base x15Init dqE inv e1 iter (by omega)
      rb R post hx3 hx9 hx15 (by simp [hp0, hx21_15]) (by simp [hp0, hw22]) (by simp [hp0, hw23])
      (by simp [hp0, hv11]) (by simp [hp0, hv16]) (by simp [hp0, hv17]) (by simp [hp0, hv23])
      (fun rb1 hp1 hx3_1 hx9_1 hx15_1 => ?_)
    have hpres1 := EncUPostRegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx3_1 hx9_1 hx15_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      exact ih (iter + 1) (by omega) hpos' onExit plCode uBase e1Base x15Init dqE inv e1 rb0 rb1 R post
        hpres1 hx3_1 hx9_1 hx15_1 hx21_15 hw22 hw23 hv11 hv16 hv17 hv23 hnext

/-- 16-iteration `enc u` post-loop (`kyberEncapsNeonAtom +0x8258..+0x82d8`). -/
theorem encUPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase e1Base : BitVec 64) (dqE : Dfrac) (inv e1 : Poly16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx3 : rb.x3 = 16#64)
    (hx9 : rb.x9 = e1Base + 16#64)
    (hx21_15 : rb.x21 + rb.x15 = uBase + 16#64)
    (hw22 : rb.x22.truncate 16 = 1441#16)
    (hw23 : rb.x23.truncate 16 = 55457#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', EncUPostRegsPreserved rb rb' →
      rb'.x3 = 0#64 →
      rb'.x9 = e1Base + 528#64 →
      rb'.x15 = rb.x15 + 512#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82d8#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full (uPostPoly16 inv e1) ∗
          polyVecSlots e1Base dqE e1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8258#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full inv ∗
        polyVecSlots e1Base dqE e1 ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUPostAtom.bytes)
    (idx := 4120) (start := 0x8258) (len := 0x80) (endOff := 0x82d8)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hsub : subAtom 4120 encUPostAtom.bytes = encUPostAtom := rfl
  rw [hsub] at hback ⊢
  rw [← loopPairInv_zero uBase .full inv (uPostPoly16 inv e1),
      sepConj_assoc (regsOwn rb), sepConj_assoc (loopPairInv _ _ _ _ _),
      sepConj_assoc (polyVecSlots e1Base dqE e1)]
  refine encUPostAtom_loop_from 16 0 rfl (by decide) onExit plCode uBase e1Base rb.x15 dqE inv e1
    rb rb _ post (EncUPostRegsPreserved_refl rb) hx3 hx9 (BitVec.add_zero rb.x15).symm hx21_15
    hw22 hw23 hv11 hv16 hv17 hv23 (fun rb' hpres hx3' hx9' hx15' => ?_)
  rw [loopPairInv_sixteen, ← sepConj_assoc (polyVecSlots e1Base dqE e1),
      ← sepConj_assoc (polyVecSlots uBase .full _), ← sepConj_assoc (regsOwn rb')]
  exact hback _ (hnext rb' hpres hx3' hx9' hx15')

/-- Composed `enc u` `len = 8..128 + Barrett + post-loop` (`kyberEncapsNeonAtom +0x6c94..+0x82d8`)
    with pure `PolyBounded16 1664` and `PolyRepresents` soundness on `vecDotNtt 4 aRow rHat`. -/
theorem encUInvNttPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase e1Base : BitVec 64) (dqE : Dfrac)
    (dot e1 : Poly16) (aRow rHat : Array Poly) (e1Spec : Poly)
    (hbnd : PolyBounded16 8704 dot)
    (hrep : PolyRepresentsMontInv dot (vecDotNtt 4 aRow rHat))
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 e1Spec)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx11 : rb.x11 = e1Base + 16#64)
    (hx21_12 : rb.x21 + rb.x12 = uBase + 16#64)
    (hx24 : rb.x24 = uBase)
    (hw22 : rb.x22.truncate 16 = 1441#16)
    (hw23 : rb.x23.truncate 16 = 55457#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb',
      (rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧
       rb'.x7 = rb.x7 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
       rb'.x14 = rb.x14 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
       rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
       rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧
       rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd.v0 = rb.simd.v0 ∧
       rb'.simd.v11 = dup8x16 1024#16 ∧ rb'.simd.v16 = dup8x16 3329#16 ∧
       rb'.simd.v17 = dup8x16 20159#16 ∧ rb'.simd.v23 = dup8x16 0xf2ff#16) →
      rb'.x3 = 0#64 →
      rb'.x9 = e1Base + 528#64 →
      rb'.x15 = rb.x12 + 512#64 →
      let uOut := uPostPoly16 (neonInvNttMontgomery16 dot) e1
      PolyBounded16 1664 uOut →
      PolyRepresents uOut (polyAdd (polyInvNtt (vecDotNtt 4 aRow rHat)) e1Spec) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82d8#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full uOut ∗
          polyVecSlots e1Base dqE e1 ∗
          ptsToU128 (rb.sp + 0x7f0#64) .full rb.simd.v2 ∗
          uninitSlots rb.sp 0x810 16 25 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        polyVecSlots e1Base dqE e1 ∗
        ptsToUninit (rb.sp + 0x7f0#64) 16 ∗
        uninitSlots rb.sp 0x810 16 25 ∗ R) post := by
  have hpure := uPostPoly16_spec hbnd hrep (vecDotNtt_canonical 4 aRow rHat) he1_b he1_r
  refine Reaches.mono_pre ?_ (encUUnrolled_spec onExit pl uBase dot hbnd.1 rb
    (polyVecSlots e1Base dqE e1 ∗ R) post hsp hx24 hv11 hv16 hv17
    (fun rb1 hpres1 hx3_1 hx9_1 hx15_1 hv0_1 hv11_1 hv16_1 hv17_1 hv23_1 => ?_))
  · exact AtomSep.Entails.of_eq (by sep_perm)
  · have hp1 := hpres1; simp only [EncUUnrolledRegsPreserved] at hp1
    refine Reaches.mono_pre ?_ (encUPost_spec onExit pl uBase e1Base dqE
      (neonInvNttMontgomery16 dot) e1 rb1
      (ptsToU128 (rb.sp + 0x7f0#64) .full rb.simd.v2 ∗ uninitSlots rb.sp 0x810 16 25 ∗ R) post
      hx3_1 (hx9_1.trans hx11) (by simp [hp1, hx15_1, hx21_12])
      (by simp [hp1, hw22]) (by simp [hp1, hw23]) hv11_1 hv16_1 hv17_1 hv23_1
      (fun rb2 hpres2 hx3_2 hx9_2 hx15_2 => ?_))
    · exact AtomSep.Entails.of_eq (by sep_perm)
    · have hp2 := hpres2; simp only [EncUPostRegsPreserved] at hp2
      refine Reaches.mono_pre ?_ (hnext rb2
        (by simp [hp2, hp1, hv0_1, hv11_1, hv16_1, hv17_1, hv23_1])
        hx3_2 hx9_2 (by rw [hx15_2, hx15_1]) hpure.1 hpure.2)
      exact AtomSep.Entails.of_eq (by sep_perm)

/-! ## 2. `dec u'` Post-Loop (`subAtom 4121`, `kyberDecapsNeonAtom +0xbbbc..+0xbc3c`) -/

@[expose] def decUPostAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4121 (lit_slice_bytes% kyberDecapsNeonAtom 0xbbbc 0x80)
theorem decUPostAtom_len : decUPostAtom.bytes.length = 0x80 := by decide +kernel
theorem decUPostAtom_norel : decUPostAtom.relocs = [] := rfl
theorem decUPostAtom_align : Nat.max decUPostAtom.align 4 % 4 = 0 := rfl

/-- Registers preserved across `decUPostAtom` (clobbers `x1, x3, x9, x15` and `v1..v5`). -/
@[expose] def DecUPostRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x2 = rb0.x2 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧
  rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧
  rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v6 = rb0.simd.v6 ∧ rb.simd.v7 = rb0.simd.v7 ∧
  rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧
  rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧
  rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧
  rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧
  rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧
  rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31

theorem DecUPostRegsPreserved_refl (rb : MachineRegs) : DecUPostRegsPreserved rb rb := by
  simp [DecUPostRegsPreserved]

theorem DecUPostRegsPreserved_trans {a b c : MachineRegs}
    (h1 : DecUPostRegsPreserved a b) (h2 : DecUPostRegsPreserved b c) :
    DecUPostRegsPreserved a c := by
  simp only [DecUPostRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem decUPostAtom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
    (uBase e1Base x15Init : BitVec 64) (dqE : Dfrac) (inv e1 : Poly16)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx1 : rb.x1 = BitVec.ofNat 64 (16 - iter))
    (hx9 : rb.x9 = e1Base + BitVec.ofNat 64 (32 * iter + 16))
    (hx15 : rb.x15 = x15Init + BitVec.ofNat 64 (32 * iter))
    (hx20_15 : rb.x20 + x15Init = uBase + 16#64)
    (hw27 : rb.x27.truncate 16 = 1441#16)
    (hw28 : rb.x28.truncate 16 = 55457#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', DecUPostRegsPreserved rb rb' →
      rb'.x1 = BitVec.ofNat 64 (16 - (iter + 1)) →
      rb'.x9 = e1Base + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x15 = x15Init + BitVec.ofNat 64 (32 * (iter + 1)) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr decUPostAtom.id
         else plCode.atomAddr decUPostAtom.id + 0x80#64)
        (CodeAtomLoaded decUPostAtom plCode ∗ regsOwn rb' ∗
          loopPairInv uBase .full inv (uPostPoly16 inv e1) (iter + 1) ∗
          polyVecSlots e1Base dqE e1 ∗ R) post) :
    Reaches onExit (plCode.atomAddr decUPostAtom.id)
      (CodeAtomLoaded decUPostAtom plCode ∗ regsOwn rb ∗
        loopPairInv uBase .full inv (uPostPoly16 inv e1) iter ∗
        polyVecSlots e1Base dqE e1 ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr decUPostAtom.id)).symm]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hu16 : uBase + BitVec.ofNat 64 (32 * iter + 16) =
      (uBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have he16 : e1Base + BitVec.ofNat 64 (32 * iter + 16) =
      (e1Base + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, polyVecSlots_split_at e1Base dqE e1 hiter,
      hu16, he16, ← hneg16]
  cases rb with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at hx1 hx9 hx15 hx20_15 hw27 hw28 hv11 hv16 hv17 hv23 ⊢
  subst rx1; subst rx9; subst rx15; subst rv11; subst rv16; subst rv17; subst rv23
  have hx3_eq : rx20 + (x15Init + BitVec.ofNat 64 (32 * iter)) =
      uBase + BitVec.ofNat 64 (32 * iter + 16) := by
    rw [← BitVec.add_assoc rx20 x15Init, hx20_15, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 16 + 32 * iter = 32 * iter + 16 by omega]
  sym_step
  rw [hx3_eq]
  sym_inv_seg decUPostAtom decUPostAtom_len decUPostAtom_norel decUPostAtom_align to 0x7c
  have hx1_a : BitVec.ofNat 64 (16 - iter) - 1#64 = BitVec.ofNat 64 (16 - (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hx1_b : BitVec.ofNat 64 (16 - iter + 18446744073709551615) =
      BitVec.ofNat 64 (16 - (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hx9_a : (e1Base + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      e1Base + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx9_b : BitVec.ofNat 64 (32 * iter + 16 + 32) =
      BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx15_a : (x15Init + BitVec.ofNat 64 (32 * iter)) + 32#64 =
      x15Init + BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx15_b : BitVec.ofNat 64 (32 * iter + 32) = BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx1_c : BitVec.ofNat 64 (15 - iter) = BitVec.ofNat 64 (16 - (iter + 1)) := by
    rw [show 15 - iter = 16 - (iter + 1) by omega]
  simp_inv_lets [
    hw27, hw28, simdMontMul8h_1441_precomp, simdBarrett8h_eq_mla,
    (polyVec128_uPostPoly16 inv e1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩).symm,
    (polyVec128_uPostPoly16 inv e1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩).symm,
    hx1_a, hx1_b, hx1_c, hx9_a, hx9_b, hx15_a, hx15_b
  ]
  rw [hneg16, ← hu16, ← he16]
  refine apply_seg_hnext
    (MR2 := loopPairInv uBase .full inv (uPostPoly16 inv e1) (iter + 1) ∗
      polyVecSlots e1Base dqE e1 ∗ R)
    (by
      dsimp only [loopPairInv]
      rw [polyVecSlots_split_at e1Base dqE e1 hiter,
          show 16 - (iter + 1) = 15 - iter by omega,
          ← polyPairRange_snoc uBase .full (uPostPoly16 inv e1) iter]
      dsimp only [ptsToU128]; sep_perm) ?_
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [DecUPostRegsPreserved]) rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [DecUPostRegsPreserved]) rfl rfl rfl

private theorem decUPostAtom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode : LinkPlacement)
      (uBase e1Base x15Init : BitVec 64) (dqE : Dfrac) (inv e1 : Poly16)
      (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      DecUPostRegsPreserved rb0 rb →
      rb.x1 = BitVec.ofNat 64 (16 - iter) →
      rb.x9 = e1Base + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x15 = x15Init + BitVec.ofNat 64 (32 * iter) →
      rb0.x20 + x15Init = uBase + 16#64 →
      rb0.x27.truncate 16 = 1441#16 →
      rb0.x28.truncate 16 = 55457#16 →
      rb0.simd.v11 = dup8x16 1024#16 →
      rb0.simd.v16 = dup8x16 3329#16 →
      rb0.simd.v17 = dup8x16 20159#16 →
      rb0.simd.v23 = dup8x16 0xf2ff#16 →
      (∀ rb', DecUPostRegsPreserved rb0 rb' →
        rb'.x1 = 0#64 →
        rb'.x9 = e1Base + 528#64 →
        rb'.x15 = x15Init + 512#64 →
        Reaches onExit (plCode.atomAddr decUPostAtom.id + 0x80#64)
          (CodeAtomLoaded decUPostAtom plCode ∗ regsOwn rb' ∗
            loopPairInv uBase .full inv (uPostPoly16 inv e1) 16 ∗
            polyVecSlots e1Base dqE e1 ∗ R) post) →
      Reaches onExit (plCode.atomAddr decUPostAtom.id)
        (CodeAtomLoaded decUPostAtom plCode ∗ regsOwn rb ∗
          loopPairInv uBase .full inv (uPostPoly16 inv e1) iter ∗
          polyVecSlots e1Base dqE e1 ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode uBase e1Base x15Init dqE inv e1 rb0 rb R post hpres0
      hx1 hx9 hx15 hx20_15 hw27 hw28 hv11 hv16 hv17 hv23 hnext
    have hp0 := hpres0; simp only [DecUPostRegsPreserved] at hp0
    refine decUPostAtom_iter_step onExit plCode uBase e1Base x15Init dqE inv e1 iter (by omega)
      rb R post hx1 hx9 hx15 (by simp [hp0, hx20_15]) (by simp [hp0, hw27]) (by simp [hp0, hw28])
      (by simp [hp0, hv11]) (by simp [hp0, hv16]) (by simp [hp0, hv17]) (by simp [hp0, hv23])
      (fun rb1 hp1 hx1_1 hx9_1 hx15_1 => ?_)
    have hpres1 := DecUPostRegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx1_1 hx9_1 hx15_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      exact ih (iter + 1) (by omega) hpos' onExit plCode uBase e1Base x15Init dqE inv e1 rb0 rb1 R post
        hpres1 hx1_1 hx9_1 hx15_1 hx20_15 hw27 hw28 hv11 hv16 hv17 hv23 hnext

/-- 16-iteration `dec u'` post-loop (`kyberDecapsNeonAtom +0xbbbc..+0xbc3c`). -/
theorem decUPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase e1Base : BitVec 64) (dqE : Dfrac) (inv e1 : Poly16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx1 : rb.x1 = 16#64)
    (hx9 : rb.x9 = e1Base + 16#64)
    (hx20_15 : rb.x20 + rb.x15 = uBase + 16#64)
    (hw27 : rb.x27.truncate 16 = 1441#16)
    (hw28 : rb.x28.truncate 16 = 55457#16)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', DecUPostRegsPreserved rb rb' →
      rb'.x1 = 0#64 →
      rb'.x9 = e1Base + 528#64 →
      rb'.x15 = rb.x15 + 512#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc3c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full (uPostPoly16 inv e1) ∗
          polyVecSlots e1Base dqE e1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbbbc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full inv ∗
        polyVecSlots e1Base dqE e1 ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := decUPostAtom.bytes)
    (idx := 4121) (start := 0xbbbc) (len := 0x80) (endOff := 0xbc3c)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hsub : subAtom 4121 decUPostAtom.bytes = decUPostAtom := rfl
  rw [hsub] at hback ⊢
  rw [← loopPairInv_zero uBase .full inv (uPostPoly16 inv e1),
      sepConj_assoc (regsOwn rb), sepConj_assoc (loopPairInv _ _ _ _ _),
      sepConj_assoc (polyVecSlots e1Base dqE e1)]
  refine decUPostAtom_loop_from 16 0 rfl (by decide) onExit plCode uBase e1Base rb.x15 dqE inv e1
    rb rb _ post (DecUPostRegsPreserved_refl rb) hx1 hx9 (BitVec.add_zero rb.x15).symm hx20_15
    hw27 hw28 hv11 hv16 hv17 hv23 (fun rb' hpres hx1' hx9' hx15' => ?_)
  rw [loopPairInv_sixteen, ← sepConj_assoc (polyVecSlots e1Base dqE e1),
      ← sepConj_assoc (polyVecSlots uBase .full _), ← sepConj_assoc (regsOwn rb')]
  exact hback _ (hnext rb' hpres hx1' hx9' hx15')

/-- Composed `dec u'` `len = 8..128 + Barrett + post-loop` (`kyberDecapsNeonAtom +0xa604..+0xbc3c`)
    with pure `PolyBounded16 1664` and `PolyRepresents` soundness on `vecDotNtt 4 aRow rHat`. -/
theorem decUInvNttPost_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase e1Base : BitVec 64) (dqE : Dfrac)
    (dot e1 : Poly16) (aRow rHat : Array Poly) (e1Spec : Poly)
    (hbnd : PolyBounded16 8704 dot)
    (hrep : PolyRepresentsMontInv dot (vecDotNtt 4 aRow rHat))
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 e1Spec)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx11 : rb.x11 = e1Base + 16#64)
    (hx20_13 : rb.x20 + rb.x13 = uBase + 16#64)
    (hw25 : rb.x25.truncate 16 = 0xfd0a#16)
    (hw26 : rb.x26.truncate 16 = 0x7b0a#16)
    (hw27 : rb.x27.truncate 16 = 1441#16)
    (hw28 : rb.x28.truncate 16 = 55457#16)
    (hx30 : rb.x30 = uBase)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hnext : ∀ rb',
      (rb'.x0 = rb.x0 ∧ rb'.x2 = rb.x2 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧
       rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
       rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧
       rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
       rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
       rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd.v0 = rb.simd.v0 ∧
       rb'.simd.v11 = dup8x16 1024#16 ∧ rb'.simd.v16 = dup8x16 3329#16 ∧
       rb'.simd.v17 = dup8x16 20159#16 ∧ rb'.simd.v23 = dup8x16 0xf2ff#16) →
      rb'.x1 = 0#64 →
      rb'.x9 = e1Base + 528#64 →
      rb'.x15 = rb.x13 + 512#64 →
      let uOut := uPostPoly16 (neonInvNttMontgomery16 dot) e1
      PolyBounded16 1664 uOut →
      PolyRepresents uOut (polyAdd (polyInvNtt (vecDotNtt 4 aRow rHat)) e1Spec) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc3c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots uBase .full uOut ∗
          polyVecSlots e1Base dqE e1 ∗
          uninitSlots rb.sp 0x870 16 25 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots uBase .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        polyVecSlots e1Base dqE e1 ∗
        uninitSlots rb.sp 0x870 16 25 ∗ R) post := by
  have hpure := uPostPoly16_spec hbnd hrep (vecDotNtt_canonical 4 aRow rHat) he1_b he1_r
  refine Reaches.mono_pre ?_ (decUUnrolled_spec onExit pl uBase dot hbnd.1 rb
    (polyVecSlots e1Base dqE e1 ∗ R) post hsp hx30 hw25 hw26 hv11 hv16 hv17
    (fun rb1 hpres1 hx1_1 hx9_1 hx15_1 hv0_1 hv11_1 hv16_1 hv17_1 hv23_1 => ?_))
  · exact AtomSep.Entails.of_eq (by sep_perm)
  · have hp1 := hpres1; simp only [DecUUnrolledRegsPreserved] at hp1
    refine Reaches.mono_pre ?_ (decUPost_spec onExit pl uBase e1Base dqE
      (neonInvNttMontgomery16 dot) e1 rb1
      (uninitSlots rb.sp 0x870 16 25 ∗ R) post
      hx1_1 (hx9_1.trans hx11) (by simp [hp1, hx15_1, hx20_13])
      (by simp [hp1, hw27]) (by simp [hp1, hw28]) hv11_1 hv16_1 hv17_1 hv23_1
      (fun rb2 hpres2 hx1_2 hx9_2 hx15_2 => ?_))
    · exact AtomSep.Entails.of_eq (by sep_perm)
    · have hp2 := hpres2; simp only [DecUPostRegsPreserved] at hp2
      refine Reaches.mono_pre ?_ (hnext rb2
        (by simp [hp2, hp1, hv0_1, hv11_1, hv16_1, hv17_1, hv23_1])
        hx1_2 hx9_2 (by rw [hx15_2, hx15_1]) hpure.1 hpure.2)
      exact AtomSep.Entails.of_eq (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvU
