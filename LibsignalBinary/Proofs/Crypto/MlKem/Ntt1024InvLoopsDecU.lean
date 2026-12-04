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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

/-!
# Kyber-1024 `dec u'` `InvNTT` Loops (`len = 2`, `len = 4`) (`Ntt1024InvLoopsDecU`)

Proves the 16-iteration `len = 2` (`subAtom 4004`, `+0xa538..+0xa5a0`) and `len = 4` (`subAtom 4005`,
`+0xa5ac..+0xa604`) `invert_ntt_montgomery` NEON loops for `u'` in `kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU

open Arm64 (word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Reaches MachineRegs regsOwn ptsToU32 ptsToU64 ptsToU128 sepConj sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom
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

/-! ## 1. `dec u'` `len = 2` (`subAtom 4004`, `+0xa538..+0xa5a0`) -/

@[expose] def decUL2Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 4004 (lit_slice_bytes% kyberDecapsNeonAtom 0xa538 0x68)
theorem decUL2Atom_len : decUL2Atom.bytes.length = 0x68 := by decide +kernel
theorem decUL2Atom_norel : decUL2Atom.relocs = [] := rfl
theorem decUL2Atom_align : Nat.max decUL2Atom.align 4 % 4 = 0 := rfl

@[expose] def InvDecUL2RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v2 = rb0.simd.v2 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧
  rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧
  rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvDecUL2RegsPreserved_refl (rb : MachineRegs) : InvDecUL2RegsPreserved rb rb := by simp [InvDecUL2RegsPreserved]
theorem InvDecUL2RegsPreserved_trans {a b c : MachineRegs} (h1 : InvDecUL2RegsPreserved a b) (h2 : InvDecUL2RegsPreserved b c) :
    InvDecUL2RegsPreserved a c := by simp only [InvDecUL2RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem decUL2Atom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
    (uBase : BitVec 64) (dot : Poly16) (hdot : dot.size = 256)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hw0 : rb.x0.truncate 16 = 20159#16) (hx1 : rb.x1 = pl.atomAddr zetaAtom.id)
    (hx9 : rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16))
    (hx15 : rb.x15 = BitVec.ofNat 64 (248 - 8 * iter))
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hv22 : rb.simd.v22 = 0x01000100050405040302030207060706#128)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', InvDecUL2RegsPreserved rb rb' →
      rb'.x9 = uBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x15 = BitVec.ofNat 64 (248 - 8 * (iter + 1)) →
      rb'.simd.v17 = dup8x16 20159#16 →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr decUL2Atom.id
         else plCode.atomAddr decUL2Atom.id + 0x68#64)
        (CodeAtomLoaded decUL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R) post) :
    Reaches onExit (plCode.atomAddr decUL2Atom.id)
      (CodeAtomLoaded decUL2Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 iter ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr decUL2Atom.id)).symm]
  dsimp only [loopPairInv]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have haddr16 : uBase + BitVec.ofNat 64 (32 * iter + 16) =
      (uBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [polyPairRange_uncons hiter, haddr16, ← hneg16, Carbon.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)]
  cases rb with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd =>
  cases simd
  dsimp only at hw0 hx1 hx9 hx15 hv11 hv16 hv18 hv22 hv23 ⊢
  subst hx1; subst hx9; subst hx15; subst hv11; subst hv16; subst hv18; subst hv22; subst hv23
  sym_inv_seg decUL2Atom decUL2Atom_len decUL2Atom_norel decUL2Atom_align to 0x64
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
  simp only [hw0, tbl_zetaAtom_layer2 hiter]
  try rw [hx9_a]
  try rw [hx9_b]
  try rw [hx15_a]
  try rw [hx15_b]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, hneg16, ← haddr16]
  have hmem :
      (ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter)) .full
          (PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16)) .full
          (PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
          (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) ∗
        RODataAtomLoaded zetaAtom pl ∗
        polyPairRange uBase .full (neonInvNttStage16 2 127 true dot).1 0 iter ∗
        polyPairRange uBase .full dot (iter + 1) (15 - iter) ∗ R) =
      (RODataAtomLoaded zetaAtom pl ∗
        loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R) := by
    have hdrop := (Carbon.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)).symm
    rw [← sepConj_assoc (ptsToU64 _ _ _) (RODataAtomLoaded zetaAtom pl), hdrop]
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc]; sep_perm
  rw [hmem]
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [InvDecUL2RegsPreserved]) rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [InvDecUL2RegsPreserved]) rfl rfl rfl

private theorem decUL2Atom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
      (uBase : BitVec 64) (dot : Poly16), dot.size = 256 →
    ∀ (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      InvDecUL2RegsPreserved rb0 rb →
      rb.x0.truncate 16 = 20159#16 → rb.x1 = pl.atomAddr zetaAtom.id →
      rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x15 = BitVec.ofNat 64 (248 - 8 * iter) →
      rb.simd.v11 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 3329#16 →
      rb.simd.v18 = dup8x16 62209#16 →
      rb.simd.v22 = 0x01000100050405040302030207060706#128 →
      rb.simd.v23 = dup8x16 0xf2ff#16 →
      (∀ rb', InvDecUL2RegsPreserved rb0 rb' →
        rb'.x9 = uBase + 528#64 → rb'.x15 = 120#64 → rb'.simd.v17 = dup8x16 20159#16 →
        Reaches onExit (plCode.atomAddr decUL2Atom.id + 0x68#64)
          (CodeAtomLoaded decUL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
            loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 16 ∗ R) post) →
      Reaches onExit (plCode.atomAddr decUL2Atom.id)
        (CodeAtomLoaded decUL2Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode pl uBase dot hdot rb0 rb R post hpres0
      hw0 hx1 hx9 hx15 hv11 hv16 hv18 hv22 hv23 hnext
    refine decUL2Atom_iter_step onExit plCode pl uBase dot hdot iter (by omega) rb R post
      hw0 hx1 hx9 hx15 hv11 hv16 hv18 hv22 hv23 (fun rb1 hp1 hx9_1 hx15_1 hv17_1 => ?_)
    have hpres1 := InvDecUL2RegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx9_1 hx15_1 hv17_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      have hpf := hp1; simp only [InvDecUL2RegsPreserved] at hpf
      exact ih (iter + 1) (by omega) hpos' onExit plCode pl uBase dot hdot rb0 rb1 R post hpres1
        (by simp [hpf, hw0]) (by simp [hpf, hx1]) hx9_1 hx15_1
        (by simp [hpf, hv11]) (by simp [hpf, hv16]) (by simp [hpf, hv18])
        (by simp [hpf, hv22]) (by simp [hpf, hv23]) hnext

theorem decUL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hw0 : rb.x0.truncate 16 = 20159#16) (hx1 : rb.x1 = pl.atomAddr zetaAtom.id)
    (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 248#64)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hv22 : rb.simd.v22 = 0x01000100050405040302030207060706#128)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', InvDecUL2RegsPreserved rb rb' →
      rb'.x9 = uBase + 528#64 → rb'.x15 = 120#64 → rb'.simd.v17 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa5a0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa538#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots uBase .full dot ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := decUL2Atom.bytes)
    (idx := 4004) (start := 0xa538) (len := 0x68) (endOff := 0xa5a0)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [← loopPairInv_zero uBase .full dot (neonInvNttStage16 2 127 true dot).1,
      show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
            loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 0 ∗ R) ∗
          CodeAtomLoaded kyberDecapsNeonAtom pl =
        regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 0 ∗
          (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine decUL2Atom_loop_from 16 0 rfl (by decide) onExit plCode pl uBase dot hdot rb rb
    (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) post (InvDecUL2RegsPreserved_refl rb)
    hw0 hx1 hx9 hx15 hv11 hv16 hv18 hv22 hv23 (fun rb' hp hx9' hx15' hv17' => ?_)
  rw [loopPairInv_sixteen,
      show CodeAtomLoaded decUL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 2 127 true dot).1 ∗
          (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) =
        CodeAtomLoaded decUL2Atom plCode ∗
          (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
            polyVecSlots uBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) ∗
          CodeAtomLoaded kyberDecapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx9' hx15' hv17')

/-! ## 2. `dec u'` `len = 4` (`subAtom 4005`, `+0xa5ac..+0xa604`) -/

@[expose] def decUL4Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 4005 (lit_slice_bytes% kyberDecapsNeonAtom 0xa5ac 0x58)
theorem decUL4Atom_len : decUL4Atom.bytes.length = 0x58 := by decide +kernel
theorem decUL4Atom_norel : decUL4Atom.relocs = [] := rfl
theorem decUL4Atom_align : Nat.max decUL4Atom.align 4 % 4 = 0 := rfl

@[expose] def InvDecUL4RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v2 = rb0.simd.v2 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧
  rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧
  rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvDecUL4RegsPreserved_refl (rb : MachineRegs) : InvDecUL4RegsPreserved rb rb := by simp [InvDecUL4RegsPreserved]
theorem InvDecUL4RegsPreserved_trans {a b c : MachineRegs} (h1 : InvDecUL4RegsPreserved a b) (h2 : InvDecUL4RegsPreserved b c) :
    InvDecUL4RegsPreserved a c := by simp only [InvDecUL4RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem decUL4Atom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
    (uBase : BitVec 64) (p1 : Poly16) (hp1 : p1.size = 256)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx1 : rb.x1 = pl.atomAddr zetaAtom.id)
    (hx9 : rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16))
    (hx15 : rb.x15 = BitVec.ofNat 64 (124 - 4 * iter))
    (hv2 : rb.simd.v2 = 0x01000100010001000302030203020302#128)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hnext : ∀ rb', InvDecUL4RegsPreserved rb rb' →
      rb'.x9 = uBase + BitVec.ofNat 64 (32 * (iter + 1) + 16) →
      rb'.x15 = BitVec.ofNat 64 (124 - 4 * (iter + 1)) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr decUL4Atom.id
         else plCode.atomAddr decUL4Atom.id + 0x58#64)
        (CodeAtomLoaded decUL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R) post) :
    Reaches onExit (plCode.atomAddr decUL4Atom.id)
      (CodeAtomLoaded decUL4Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 iter ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr decUL4Atom.id)).symm]
  dsimp only [loopPairInv]
  have hneg16 : BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) =
      BitVec.ofNat 64 (32 * iter) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have haddr16 : uBase + BitVec.ofNat 64 (32 * iter + 16) =
      (uBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [polyPairRange_uncons hiter, haddr16, ← hneg16, Carbon.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)]
  cases rb with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd =>
  cases simd
  dsimp only at hx1 hx9 hx15 hv2 hv16 hv18 ⊢
  subst hx1; subst hx9; subst hx15; subst hv2; subst hv16; subst hv18
  sym_inv_seg decUL4Atom decUL4Atom_len decUL4Atom_norel decUL4Atom_align to 0x54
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
  have hmem :
      (ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter)) .full
          (PolyVec128 (neonInvNttStage16 4 63 false p1).1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16)) .full
          (PolyVec128 (neonInvNttStage16 4 63 false p1).1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
          (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) ∗
        RODataAtomLoaded zetaAtom pl ∗
        polyPairRange uBase .full (neonInvNttStage16 4 63 false p1).1 0 iter ∗
        polyPairRange uBase .full p1 (iter + 1) (15 - iter) ∗ R) =
      (RODataAtomLoaded zetaAtom pl ∗
        loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R) := by
    have hdrop := (Carbon.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)).symm
    rw [← sepConj_assoc (ptsToU32 _ _ _) (RODataAtomLoaded zetaAtom pl), hdrop]
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc]; sep_perm
  rw [hmem]
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [InvDecUL4RegsPreserved]) rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [InvDecUL4RegsPreserved]) rfl rfl

private theorem decUL4Atom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
      (uBase : BitVec 64) (p1 : Poly16), p1.size = 256 →
    ∀ (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      InvDecUL4RegsPreserved rb0 rb →
      rb.x1 = pl.atomAddr zetaAtom.id →
      rb.x9 = uBase + BitVec.ofNat 64 (32 * iter + 16) →
      rb.x15 = BitVec.ofNat 64 (124 - 4 * iter) →
      rb.simd.v2 = 0x01000100010001000302030203020302#128 →
      rb.simd.v16 = dup8x16 3329#16 → rb.simd.v18 = dup8x16 62209#16 →
      (∀ rb', InvDecUL4RegsPreserved rb0 rb' →
        rb'.x9 = uBase + 528#64 → rb'.x15 = 60#64 →
        Reaches onExit (plCode.atomAddr decUL4Atom.id + 0x58#64)
          (CodeAtomLoaded decUL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
            loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 16 ∗ R) post) →
      Reaches onExit (plCode.atomAddr decUL4Atom.id)
        (CodeAtomLoaded decUL4Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode pl uBase p1 hp1 rb0 rb R post hpres0
      hx1 hx9 hx15 hv2 hv16 hv18 hnext
    refine decUL4Atom_iter_step onExit plCode pl uBase p1 hp1 iter (by omega) rb R post
      hx1 hx9 hx15 hv2 hv16 hv18 (fun rb1 hp1' hx9_1 hx15_1 => ?_)
    have hpres1 := InvDecUL4RegsPreserved_trans hpres0 hp1'
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx9_1 hx15_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      have hpf := hp1'; simp only [InvDecUL4RegsPreserved] at hpf
      exact ih (iter + 1) (by omega) hpos' onExit plCode pl uBase p1 hp1 rb0 rb1 R post hpres1
        (by simp [hpf, hx1]) hx9_1 hx15_1
        (by simp [hpf, hv2]) (by simp [hpf, hv16]) (by simp [hpf, hv18]) hnext

theorem decUL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx1 : rb.x1 = pl.atomAddr zetaAtom.id) (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 124#64)
    (hv2 : rb.simd.v2 = 0x01000100010001000302030203020302#128)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hnext : ∀ rb', InvDecUL4RegsPreserved rb rb' → rb'.x9 = uBase + 528#64 → rb'.x15 = 60#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa5ac#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots uBase .full p1 ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := decUL4Atom.bytes)
    (idx := 4005) (start := 0xa5ac) (len := 0x58) (endOff := 0xa604)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [← loopPairInv_zero uBase .full p1 (neonInvNttStage16 4 63 false p1).1,
      show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
            loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 0 ∗ R) ∗
          CodeAtomLoaded kyberDecapsNeonAtom pl =
        regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 0 ∗
          (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine decUL4Atom_loop_from 16 0 rfl (by decide) onExit plCode pl uBase p1 hp1 rb rb
    (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) post (InvDecUL4RegsPreserved_refl rb)
    hx1 hx9 hx15 hv2 hv16 hv18 (fun rb' hp hx9' hx15' => ?_)
  rw [loopPairInv_sixteen,
      show CodeAtomLoaded decUL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 4 63 false p1).1 ∗
          (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) =
        CodeAtomLoaded decUL4Atom plCode ∗
          (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
            polyVecSlots uBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) ∗
          CodeAtomLoaded kyberDecapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx9' hx15')

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU
