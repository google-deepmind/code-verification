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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

/-!
# Kyber-1024 `InvNTT` Loops (`len = 2`, `len = 4`) Across All 5 Sites (`Ntt1024InvLoops`)

Re-exports the shared `v` (`Ntt1024InvLoopsV`) and `dec u'` (`Ntt1024InvLoopsDecU`) loops and
proves the `enc u` `len = 2` (`+0x6bc0..+0x6c2c`) and `len = 4` (`+0x6c38..+0x6c94`)
`invert_ntt_montgomery` NEON loops (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoops

open Arm64 (word32OfBytesLE word64OfBytesLE leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Reaches MachineRegs regsOwn ptsToU32 ptsToU64 ptsToU128 sepConj sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16)
open LibsignalBinary.Generated.Crypto (cst16_off2720Atom cst16_off2730Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots loopPairInv polyPairRange_snoc polyPairRange_uncons
  loopPairInv_zero loopPairInv_sixteen
  tbl_zetaAtom_layer2 tbl_zetaAtom_layer4
  invNttLayer2VecPair_eq_asm invNttLayer4VecPair_eq_asm
  polyVec128_neonInvNttStage16_len2 polyVec128_neonInvNttStage16_len4
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  zetaAtom_ptsToU64 zetaAtom_ptsToU32 reaches_cps_subslice_noRelocs
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  encVL2_spec decVL2_spec dec1VL2_spec
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  encVL4_spec decVL4_spec dec1VL4_spec
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU (
  decUL2_spec decUL4_spec
)

private theorem cst16_off2720_ptsToU128 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off2720Atom pl ⊢
      ptsToU128 (pl.atomAddr cst16_off2720Atom.id) .discarded
        0x01000100050405040302030207060706#128 := by
  have h := Carbon.ObjLink.roDataAtomLoaded_noRelocs (atom := cst16_off2720Atom) (pl := pl)
    rfl (by decide +kernel)
  have hb : cst16_off2720Atom.bytes = leBytes128 0x01000100050405040302030207060706#128 := by
    decide +kernel
  rw [hb] at h; exact h

private theorem cst16_off2730_ptsToU128 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off2730Atom pl ⊢
      ptsToU128 (pl.atomAddr cst16_off2730Atom.id) .discarded
        0x01000100010001000302030203020302#128 := by
  have h := Carbon.ObjLink.roDataAtomLoaded_noRelocs (atom := cst16_off2730Atom) (pl := pl)
    rfl (by decide +kernel)
  have hb : cst16_off2730Atom.bytes = leBytes128 0x01000100010001000302030203020302#128 := by
    decide +kernel
  rw [hb] at h; exact h

private theorem apply_hback_regs {onExit : ProcessOutcome → Prop}
    {pc1 pc2 : BitVec 64} {C K : SepProp} {rbMid : MachineRegs} {rest : SepProp}
    (Q : SepProp) {post : BitVec 64 → SepProp}
    (hback : ∀ S, Reaches onExit pc2 (K ∗ S) post → Reaches onExit pc1 (C ∗ S ∗ K) post)
    (heq : rest = Q ∗ K)
    (hcont : Reaches onExit pc2 (K ∗ regsOwn rbMid ∗ Q) post) :
    Reaches onExit pc1 (C ∗ regsOwn rbMid ∗ rest) post := by
  rw [heq, ← sepConj_assoc (regsOwn rbMid) Q K]
  exact hback (regsOwn rbMid ∗ Q) hcont

/-! ## 1. `enc u` `len = 2` (`+0x6bc0..+0x6c2c`) & `len = 4` (`+0x6c38..+0x6c94`) -/

@[expose] def encUL2LdrAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4006 (lit_slice_bytes% kyberEncapsNeonAtom 0x6bc0 0x4)
theorem encUL2LdrAtom_len : encUL2LdrAtom.bytes.length = 0x4 := by decide +kernel
theorem encUL2LdrAtom_norel : encUL2LdrAtom.relocs = [] := rfl
theorem encUL2LdrAtom_align : Nat.max encUL2LdrAtom.align 4 % 4 = 0 := rfl

@[expose] def encUL2BodyAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4002 (lit_slice_bytes% kyberEncapsNeonAtom 0x6bc8 0x60)
theorem encUL2BodyAtom_len : encUL2BodyAtom.bytes.length = 0x60 := by decide +kernel
theorem encUL2BodyAtom_norel : encUL2BodyAtom.relocs = [] := rfl
theorem encUL2BodyAtom_align : Nat.max encUL2BodyAtom.align 4 % 4 = 0 := rfl

private theorem enc_w6bc4 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6bc4 = 0x3dc00002#32 := by
  decide +kernel
private theorem enc_rel6bc4 :
    Carbon.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6bc4 =
      some { offset := 0x6bc4, kind := .ldst128Lo12,
             target := .atom cst16_off2720Atom.id 0, addend := 0 } := by
  decide +kernel
private theorem enc_w6c28 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6c28 = 0x54fffcc1#32 := by
  decide +kernel
private theorem enc_rel6c28 :
    Carbon.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6c28 = none := by
  decide +kernel

@[expose] def InvEncUL2RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
  rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v18 = rb0.simd.v18 ∧
  rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧
  rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧
  rb.simd.v31 = rb0.simd.v31
theorem InvEncUL2RegsPreserved_refl (rb : MachineRegs) : InvEncUL2RegsPreserved rb rb := by simp [InvEncUL2RegsPreserved]
theorem InvEncUL2RegsPreserved_trans {a b c : MachineRegs} (h1 : InvEncUL2RegsPreserved a b) (h2 : InvEncUL2RegsPreserved b c) :
    InvEncUL2RegsPreserved a c := by simp only [InvEncUL2RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem encUL2_iter_step
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (dot : Poly16) (hdot : dot.size = 256)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx0 : rb.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id))
    (hw1 : rb.x1.truncate 16 = 20159#16)
    (hx9 : rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16))
    (hx15 : rb.x15 = BitVec.ofNat 64 (248 - 8 * iter))
    (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv18 : rb.simd.v18 = dup8x16 62209#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', InvEncUL2RegsPreserved rb rb' →
      rb'.x9 = uBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x15 = BitVec.ofNat 64 (248 - 8 * (iter + 1)) →
      rb'.simd.v2 = 0x01000100050405040302030207060706#128 →
      rb'.simd.v17 = dup8x16 20159#16 →
      Reaches onExit
        (if iter + 1 < 16 then pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64
         else pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
          loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
        loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 iter ∗ R) post := by
  dsimp only [loopPairInv]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have haddr16 : uBase + BitVec.ofNat 64 (32 * iter + 16) =
      (uBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [polyPairRange_uncons hiter, haddr16, ← hneg16,
      Carbon.extract_pers_eq (zetaAtom_ptsToU64 pl hiter),
      Carbon.extract_pers_eq (cst16_off2720_ptsToU128 pl)]
  cases rb with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd =>
  cases simd
  dsimp only at hx0 hw1 hx9 hx15 hx20 hv11 hv16 hv18 hv23 ⊢
  subst hx0; subst hx9; subst hx15; subst hx20; subst hv11; subst hv16; subst hv18; subst hv23
  -- Step 1 (+0x6bc0): `ldr d1, [x20, x15]` via 4-byte `subAtom 4006`
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL2LdrAtom.bytes)
    (idx := 4006) (start := 0x6bc0) (len := 0x4) (endOff := 0x6bc4)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode0 hback0 => ?_)
  have hldr0 : subAtom 4006 encUL2LdrAtom.bytes = encUL2LdrAtom := rfl
  rw [hldr0] at hback0 ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode0.atomAddr encUL2LdrAtom.id)).symm]
  sym_inv_seg encUL2LdrAtom encUL2LdrAtom_len encUL2LdrAtom_norel encUL2LdrAtom_align to 0x4
  refine apply_hback_regs
    (ptsToU128 (pl.atomAddr cst16_off2720Atom.id) .discarded
        0x01000100050405040302030207060706#128 ∗
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
        (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) ∗
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
      polyPairRange uBase .full (neonInvNttStage16 2 127 true dot).1 0 iter ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600)) .full
        (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) + 16#64) .full
        (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      polyPairRange uBase .full dot (iter + 1) (15 - iter) ∗ R)
    hback0 (by sep_perm) ?_
  -- Step 2 (+0x6bc4): `ldr q2, [x0]` via `step_atom_ldstLo12_memRead`
  dsimp only [ptsToU128]
  refine Carbon.step_atom_ldstLo12_memRead (atom := kyberEncapsNeonAtom) (pl := pl)
    (off := 0x6bc4) (scale := 4) (width := 16)
    (inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 0#5) (pl.atomAddr cst16_off2720Atom.id &&& 0xfff#64)))
    Carbon.Entails.rfl enc_rel6bc4 rfl (by decide)
    (by
      rw [enc_w6bc4]; dsimp only
      simp only [Carbon.ObjLink.LinkPlacement.resolveTarget_zero,
        Carbon.ObjLink.LinkPlacement.targetBase_atom_zero]
      rfl) rfl ?_ (by decide) rfl ?_
  · exact congrArg (fun a => some (a, 16))
      (Carbon.Pure.pageOf_add_lo12Of (pl.atomAddr cst16_off2720Atom.id))
  change Reaches onExit _ (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn _ ∗
    ptsToU128 (pl.atomAddr cst16_off2720Atom.id) .discarded
      0x01000100050405040302030207060706#128 ∗ _) post
  rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc4#64) + 4#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc8#64 by rw [BitVec.add_assoc]; rfl]
  -- Step 3 (+0x6bc8..+0x6c28): `encUL2BodyAtom`
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL2BodyAtom.bytes)
    (idx := 4002) (start := 0x6bc8) (len := 0x60) (endOff := 0x6c28)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hbody : subAtom 4002 encUL2BodyAtom.bytes = encUL2BodyAtom := rfl
  rw [hbody] at hback ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode.atomAddr encUL2BodyAtom.id)).symm]
  sym_inv_seg encUL2BodyAtom encUL2BodyAtom_len encUL2BodyAtom_norel encUL2BodyAtom_align to 0x60
  have hx9_a : (uBase + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      uBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx9_b : BitVec.ofNat 64 (32 * iter + 16 + 32) =
      BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx15_a : BitVec.ofNat 64 (248 - 8 * iter) - 8#64 =
      BitVec.ofNat 64 (248 - 8 * (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hx15_b : BitVec.ofNat 64 (248 - 8 * iter + 18446744073709551608) =
      BitVec.ofNat 64 (248 - 8 * (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hasm := invNttLayer2VecPair_eq_asm
    (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (127 - 4 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len2 hdot hiter; dsimp only at hpv
  simp only [hw1, tbl_zetaAtom_layer2 hiter]
  try rw [hx9_a]
  try rw [hx9_b]
  try rw [hx15_a]
  try rw [hx15_b]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, hneg16, ← haddr16]
  refine apply_hback_regs
    (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
      loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R)
    hback ?_ ?_
  · have hdropZ := (Carbon.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)).symm
    have hdropC := (Carbon.extract_pers_eq (cst16_off2720_ptsToU128 pl)).symm
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc, ← hdropZ, ← hdropC]
    sep_perm
  -- Step 4 (+0x6c28): `b.ne 0x6bc0` via `step_atom_pure_noReloc`
  · refine Carbon.ObjLink.step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x6c28)
      (inst := .bCond .NE (-104#64))
      Carbon.Entails.rfl (by decide) (kyberEncapsNeonAtom_bytes_len ▸ by decide)
      enc_rel6c28 (by decide) (by rw [enc_w6c28]; rfl) rfl ?_
    dsimp only [Carbon.evalPureInstr?]
    rcases (show (iter < 15 ∧ iter + 1 < 16) ∨ iter = 15 by omega) with ⟨hlt15, h15⟩ | rfl
    · have hcnd : (Arm64.ConditionHolds .NE
          (Carbon.subPState (BitVec.ofNat 64 (248 - 8 * (iter + 1))) 120#64)) = true := by
        rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
            iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
            by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl
      rw [hcnd]
      simp only [↓reduceIte, h15] at hnext ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c28#64) + (-104#64) =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64 by rw [BitVec.add_assoc]; rfl]
      exact hnext _ (by simp [InvEncUL2RegsPreserved]) rfl rfl rfl rfl
    · have hcnd : (Arm64.ConditionHolds .NE
          (Carbon.subPState (BitVec.ofNat 64 (248 - 8 * (15 + 1))) 120#64)) = false := rfl
      rw [hcnd]
      have h15 : ¬ (15 + 1 < 16) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, h15] at hnext ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c28#64) + 4#64 =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64 by rw [BitVec.add_assoc]; rfl]
      exact hnext _ (by simp [InvEncUL2RegsPreserved]) rfl rfl rfl rfl

private theorem encUL2_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
      (uBase : BitVec 64) (dot : Poly16), dot.size = 256 →
    ∀ (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      InvEncUL2RegsPreserved rb0 rb →
      rb.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id) →
      rb.x1.truncate 16 = 20159#16 →
      rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x15 = BitVec.ofNat 64 (248 - 8 * iter) →
      rb.x20 = pl.atomAddr zetaAtom.id →
      rb.simd.v11 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 3329#16 →
      rb.simd.v18 = dup8x16 62209#16 → rb.simd.v23 = dup8x16 0xf2ff#16 →
      (∀ rb', InvEncUL2RegsPreserved rb0 rb' →
        rb'.x9 = uBase + 528#64 → rb'.x15 = 120#64 →
        rb'.simd.v2 = 0x01000100050405040302030207060706#128 →
        rb'.simd.v17 = dup8x16 20159#16 →
        Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64)
          (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
            RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
            loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 16 ∗ R) post) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
          loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit pl uBase dot hdot rb0 rb R post hpres0
      hx0 hw1 hx9 hx15 hx20 hv11 hv16 hv18 hv23 hnext
    refine encUL2_iter_step onExit pl uBase dot hdot iter (by omega) rb R post
      hx0 hw1 hx9 hx15 hx20 hv11 hv16 hv18 hv23 (fun rb1 hp1 hx9_1 hx15_1 hv2_1 hv17_1 => ?_)
    have hpres1 := InvEncUL2RegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx9_1 hx15_1 hv2_1 hv17_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      have hpf := hp1; simp only [InvEncUL2RegsPreserved] at hpf
      exact ih (iter + 1) (by omega) hpos' onExit pl uBase dot hdot rb0 rb1 R post hpres1
        (by simp [hpf, hx0]) (by simp [hpf, hw1]) hx9_1 hx15_1 (by simp [hpf, hx20])
        (by simp [hpf, hv11]) (by simp [hpf, hv16]) (by simp [hpf, hv18]) (by simp [hpf, hv23])
        hnext

theorem encUL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx0 : rb.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id))
    (hw1 : rb.x1.truncate 16 = 20159#16)
    (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 248#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv18 : rb.simd.v18 = dup8x16 62209#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', InvEncUL2RegsPreserved rb rb' →
      rb'.x9 = uBase + 528#64 → rb'.x15 = 120#64 →
      rb'.simd.v2 = 0x01000100050405040302030207060706#128 →
      rb'.simd.v17 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
        polyVecSlots uBase .full dot ∗ R) post := by
  rw [← loopPairInv_zero uBase .full dot (neonInvNttStage16 2 127 true dot).1]
  refine encUL2_loop_from 16 0 rfl (by decide) onExit pl uBase dot hdot rb rb R post
    (InvEncUL2RegsPreserved_refl rb) hx0 hw1 hx9 hx15 hx20 hv11 hv16 hv18 hv23
    (fun rb' hp hx9' hx15' hv2' hv17' => ?_)
  rw [loopPairInv_sixteen]; exact hnext rb' hp hx9' hx15' hv2' hv17'

@[expose] def encUL4LdrAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4007 (lit_slice_bytes% kyberEncapsNeonAtom 0x6c38 0x4)
theorem encUL4LdrAtom_len : encUL4LdrAtom.bytes.length = 0x4 := by decide +kernel
theorem encUL4LdrAtom_norel : encUL4LdrAtom.relocs = [] := rfl
theorem encUL4LdrAtom_align : Nat.max encUL4LdrAtom.align 4 % 4 = 0 := rfl

@[expose] def encUL4BodyAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 4003 (lit_slice_bytes% kyberEncapsNeonAtom 0x6c40 0x50)
theorem encUL4BodyAtom_len : encUL4BodyAtom.bytes.length = 0x50 := by decide +kernel
theorem encUL4BodyAtom_norel : encUL4BodyAtom.relocs = [] := rfl
theorem encUL4BodyAtom_align : Nat.max encUL4BodyAtom.align 4 % 4 = 0 := rfl

private theorem enc_w6c3c : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6c3c = 0x3dc00042#32 := by
  decide +kernel
private theorem enc_rel6c3c :
    Carbon.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6c3c =
      some { offset := 0x6c3c, kind := .ldst128Lo12,
             target := .atom cst16_off2730Atom.id 0, addend := 0 } := by
  decide +kernel
private theorem enc_w6c90 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6c90 = 0x54fffd41#32 := by
  decide +kernel
private theorem enc_rel6c90 :
    Carbon.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6c90 = none := by
  decide +kernel

@[expose] def InvEncUL4RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
  rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v17 = rb0.simd.v17 ∧
  rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧
  rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧
  rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvEncUL4RegsPreserved_refl (rb : MachineRegs) : InvEncUL4RegsPreserved rb rb := by simp [InvEncUL4RegsPreserved]
theorem InvEncUL4RegsPreserved_trans {a b c : MachineRegs} (h1 : InvEncUL4RegsPreserved a b) (h2 : InvEncUL4RegsPreserved b c) :
    InvEncUL4RegsPreserved a c := by simp only [InvEncUL4RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem encUL4_iter_step
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (uBase : BitVec 64) (p1 : Poly16) (hp1 : p1.size = 256)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx2 : rb.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id))
    (hx9 : rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16))
    (hx15 : rb.x15 = BitVec.ofNat 64 (124 - 4 * iter))
    (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hnext : ∀ rb', InvEncUL4RegsPreserved rb rb' →
      rb'.x9 = uBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x15 = BitVec.ofNat 64 (124 - 4 * (iter + 1)) →
      rb'.simd.v2 = 0x01000100010001000302030203020302#128 →
      Reaches onExit
        (if iter + 1 < 16 then pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64
         else pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
          loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
        loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 iter ∗ R) post := by
  dsimp only [loopPairInv]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have haddr16 : uBase + BitVec.ofNat 64 (32 * iter + 16) =
      (uBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [polyPairRange_uncons hiter, haddr16, ← hneg16,
      Carbon.extract_pers_eq (zetaAtom_ptsToU32 pl hiter),
      Carbon.extract_pers_eq (cst16_off2730_ptsToU128 pl)]
  cases rb with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd =>
  cases simd
  dsimp only at hx2 hx9 hx15 hx20 hv16 hv18 ⊢
  subst hx2; subst hx9; subst hx15; subst hx20; subst hv16; subst hv18
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL4LdrAtom.bytes)
    (idx := 4007) (start := 0x6c38) (len := 0x4) (endOff := 0x6c3c)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode0 hback0 => ?_)
  have hldr0 : subAtom 4007 encUL4LdrAtom.bytes = encUL4LdrAtom := rfl
  rw [hldr0] at hback0 ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode0.atomAddr encUL4LdrAtom.id)).symm]
  sym_inv_seg encUL4LdrAtom encUL4LdrAtom_len encUL4LdrAtom_norel encUL4LdrAtom_align to 0x4
  refine apply_hback_regs
    (ptsToU128 (pl.atomAddr cst16_off2730Atom.id) .discarded
        0x01000100010001000302030203020302#128 ∗
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
        (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) ∗
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
      polyPairRange uBase .full (neonInvNttStage16 4 63 false p1).1 0 iter ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600)) .full
        (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) + 16#64) .full
        (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      polyPairRange uBase .full p1 (iter + 1) (15 - iter) ∗ R)
    hback0 (by sep_perm) ?_
  dsimp only [ptsToU128]
  refine Carbon.step_atom_ldstLo12_memRead (atom := kyberEncapsNeonAtom) (pl := pl)
    (off := 0x6c3c) (scale := 4) (width := 16)
    (inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 2#5) (pl.atomAddr cst16_off2730Atom.id &&& 0xfff#64)))
    Carbon.Entails.rfl enc_rel6c3c rfl (by decide)
    (by
      rw [enc_w6c3c]; dsimp only
      simp only [Carbon.ObjLink.LinkPlacement.resolveTarget_zero,
        Carbon.ObjLink.LinkPlacement.targetBase_atom_zero]
      rfl) rfl ?_ (by decide) rfl ?_
  · exact congrArg (fun a => some (a, 16))
      (Carbon.Pure.pageOf_add_lo12Of (pl.atomAddr cst16_off2730Atom.id))
  change Reaches onExit _ (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn _ ∗
    ptsToU128 (pl.atomAddr cst16_off2730Atom.id) .discarded
      0x01000100010001000302030203020302#128 ∗ _) post
  rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c3c#64) + 4#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x6c40#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL4BodyAtom.bytes)
    (idx := 4003) (start := 0x6c40) (len := 0x50) (endOff := 0x6c90)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  have hbody : subAtom 4003 encUL4BodyAtom.bytes = encUL4BodyAtom := rfl
  rw [hbody] at hback ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode.atomAddr encUL4BodyAtom.id)).symm]
  sym_inv_seg encUL4BodyAtom encUL4BodyAtom_len encUL4BodyAtom_norel encUL4BodyAtom_align to 0x50
  have hx9_a : (uBase + BitVec.ofNat 64 (32 * iter + 16)) + 32#64 =
      uBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx9_b : BitVec.ofNat 64 (32 * iter + 16 + 32) =
      BitVec.ofNat 64 (32 * (iter + 1) + 16) := by
    rw [show 32 * iter + 16 + 32 = 32 * (iter + 1) + 16 by omega]
  have hx15_a : BitVec.ofNat 64 (124 - 4 * iter) - 4#64 =
      BitVec.ofNat 64 (124 - 4 * (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hx15_b : BitVec.ofNat 64 (124 - 4 * iter + 18446744073709551612) =
      BitVec.ofNat 64 (124 - 4 * (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hasm := invNttLayer4VecPair_eq_asm
    (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (63 - 2 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len4 hp1 hiter; dsimp only at hpv
  simp only [tbl_zetaAtom_layer4 hiter]
  try rw [hx9_a]
  try rw [hx9_b]
  try rw [hx15_a]
  try rw [hx15_b]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, hneg16, ← haddr16]
  refine apply_hback_regs
    (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
      loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R)
    hback ?_ ?_
  · have hdropZ := (Carbon.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)).symm
    have hdropC := (Carbon.extract_pers_eq (cst16_off2730_ptsToU128 pl)).symm
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc, ← hdropZ, ← hdropC]
    sep_perm
  · refine Carbon.ObjLink.step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x6c90)
      (inst := .bCond .NE (-88#64))
      Carbon.Entails.rfl (by decide) (kyberEncapsNeonAtom_bytes_len ▸ by decide)
      enc_rel6c90 (by decide) (by rw [enc_w6c90]; rfl) rfl ?_
    dsimp only [Carbon.evalPureInstr?]
    rcases (show (iter < 15 ∧ iter + 1 < 16) ∨ iter = 15 by omega) with ⟨hlt15, h15⟩ | rfl
    · have hcnd : (Arm64.ConditionHolds .NE
          (Carbon.subPState (BitVec.ofNat 64 (124 - 4 * (iter + 1))) 60#64)) = true := by
        rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
            iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
            by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rfl
      rw [hcnd]
      simp only [↓reduceIte, h15] at hnext ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c90#64) + (-88#64) =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64 by rw [BitVec.add_assoc]; rfl]
      exact hnext _ (by simp [InvEncUL4RegsPreserved]) rfl rfl rfl
    · have hcnd : (Arm64.ConditionHolds .NE
          (Carbon.subPState (BitVec.ofNat 64 (124 - 4 * (15 + 1))) 60#64)) = false := rfl
      rw [hcnd]
      have h15 : ¬ (15 + 1 < 16) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, h15] at hnext ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c90#64) + 4#64 =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64 by rw [BitVec.add_assoc]; rfl]
      exact hnext _ (by simp [InvEncUL4RegsPreserved]) rfl rfl rfl

private theorem encUL4_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
      (uBase : BitVec 64) (p1 : Poly16), p1.size = 256 →
    ∀ (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      InvEncUL4RegsPreserved rb0 rb →
      rb.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id) →
      rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x15 = BitVec.ofNat 64 (124 - 4 * iter) →
      rb.x20 = pl.atomAddr zetaAtom.id →
      rb.simd.v16 = dup8x16 3329#16 → rb.simd.v18 = dup8x16 62209#16 →
      (∀ rb', InvEncUL4RegsPreserved rb0 rb' →
        rb'.x9 = uBase + 528#64 → rb'.x15 = 60#64 →
        rb'.simd.v2 = 0x01000100010001000302030203020302#128 →
        Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)
          (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
            RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
            loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 16 ∗ R) post) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
          loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit pl uBase p1 hp1 rb0 rb R post hpres0
      hx2 hx9 hx15 hx20 hv16 hv18 hnext
    refine encUL4_iter_step onExit pl uBase p1 hp1 iter (by omega) rb R post
      hx2 hx9 hx15 hx20 hv16 hv18 (fun rb1 hp1' hx9_1 hx15_1 hv2_1 => ?_)
    have hpres1 := InvEncUL4RegsPreserved_trans hpres0 hp1'
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx9_1 hx15_1 hv2_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      have hpf := hp1'; simp only [InvEncUL4RegsPreserved] at hpf
      exact ih (iter + 1) (by omega) hpos' onExit pl uBase p1 hp1 rb0 rb1 R post hpres1
        (by simp [hpf, hx2]) hx9_1 hx15_1 (by simp [hpf, hx20])
        (by simp [hpf, hv16]) (by simp [hpf, hv18]) hnext

theorem encUL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx2 : rb.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id))
    (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 124#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hnext : ∀ rb', InvEncUL4RegsPreserved rb rb' →
      rb'.x9 = uBase + 528#64 → rb'.x15 = 60#64 →
      rb'.simd.v2 = 0x01000100010001000302030203020302#128 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
        polyVecSlots uBase .full p1 ∗ R) post := by
  rw [← loopPairInv_zero uBase .full p1 (neonInvNttStage16 4 63 false p1).1]
  refine encUL4_loop_from 16 0 rfl (by decide) onExit pl uBase p1 hp1 rb rb R post
    (InvEncUL4RegsPreserved_refl rb) hx2 hx9 hx15 hx20 hv16 hv18
    (fun rb' hp hx9' hx15' hv2' => ?_)
  rw [loopPairInv_sixteen]; exact hnext rb' hp hx9' hx15' hv2'

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoops
