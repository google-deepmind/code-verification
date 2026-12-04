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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

/-!
# Kyber-1024 Shared `v` `InvNTT` Loops (`len = 2`, `len = 4`) (`Ntt1024InvLoopsV`)

Proves the byte-identical 16-iteration `len = 2` (`subAtom 4000`) and `len = 4` (`subAtom 4001`)
`invert_ntt_montgomery` NEON loops and lifts them across all three `v` sites (`enc`, `dec`, `dec1`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV

open Arm64 (word32OfBytesLE word64OfBytesLE leBytes32 leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Reaches MachineRegs regsOwn ptsToU32 ptsToU64 ptsToU128 sepConj sepConj_assoc sepConj_comm
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom zetaAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots loopPairInv polyPairRange_snoc polyPairRange_uncons
  loopPairInv_zero loopPairInv_sixteen
  tbl_zetaAtom_layer2 tbl_zetaAtom_layer4
  invNttLayer2VecPair_eq_asm invNttLayer4VecPair_eq_asm
  polyVec128_neonInvNttStage16_len2 polyVec128_neonInvNttStage16_len4
)

/-! ## 0. `.rodata` Extractions & `subAtom` CPS Lifting -/

private theorem zetaAtom_slice64_eq {off : Nat}
    (heq : ((zetaAtom.bytes.drop off).take 8) = leBytes64 (word64OfBytesLE zetaAtom.bytes off))
    (hbnd : off + 8 ≤ zetaAtom.size) (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        (word64OfBytesLE zetaAtom.bytes off) := by
  have h := Carbon.ObjLink.roDataAtomLoaded_extract_slice (atom := zetaAtom) (pl := pl)
    hbnd rfl zetaAtom_bytes_len
  rw [heq] at h; exact h

theorem zetaAtom_ptsToU64 (pl : LinkPlacement) {iter : Nat} (hiter : iter < 16) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
        (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact zetaAtom_slice64_eq (by decide +kernel) (by decide +kernel) pl

private theorem zetaAtom_slice32_eq {off : Nat}
    (heq : ((zetaAtom.bytes.drop off).take 4) = leBytes32 (word32OfBytesLE zetaAtom.bytes off))
    (hbnd : off + 4 ≤ zetaAtom.size) (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        (word32OfBytesLE zetaAtom.bytes off) := by
  have h := Carbon.ObjLink.roDataAtomLoaded_extract_slice (atom := zetaAtom) (pl := pl)
    hbnd rfl zetaAtom_bytes_len
  rw [heq] at h; exact h

theorem zetaAtom_ptsToU32 (pl : LinkPlacement) {iter : Nat} (hiter : iter < 16) :
    RODataAtomLoaded zetaAtom pl ⊢
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
        (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) := by
  rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
      iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨
      iter = 14 ∨ iter = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact zetaAtom_slice32_eq (by decide +kernel) (by decide +kernel) pl

/-- Lifts a relocation-free `subAtom` CPS proof onto `CodeAtomLoaded bigAtom pl` while preserving
    `CodeAtomLoaded bigAtom pl` for the continuation. -/
theorem reaches_cps_subslice_noRelocs
    {onExit : ProcessOutcome → Prop}
    {bigAtom : Carbon.ObjLink.CodeAtom} {pl : LinkPlacement}
    {totalLen idx start len endOff : Nat} {bs : List (BitVec 8)}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : bigAtom.bytes.length = totalLen)
    (hbs : bs = (bigAtom.bytes.drop start).take len := by decide +kernel)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max bigAtom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hend : start + len = endOff := by decide)
    (hrel : bigAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hcps : ∀ (plCode : LinkPlacement),
      (∀ (Q : SepProp),
        Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded bigAtom pl ∗ Q) post →
        Reaches onExit (plCode.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs) plCode ∗ Q ∗ CodeAtomLoaded bigAtom pl) post) →
      Reaches onExit (plCode.atomAddr (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs) plCode ∗ P ∗ CodeAtomLoaded bigAtom pl) post) :
    Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded bigAtom pl ∗ P) post := by
  have hsub := codeAtomLoaded_subslice_noRelocs (atom := bigAtom) (pl := pl) (idx := idx)
    halen hbs hlen4 hstart4 halign hbnd hrel
  have hpre : (CodeAtomLoaded bigAtom pl ∗ P) ⊢
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) ∗
        P ∗ CodeAtomLoaded bigAtom pl) := by
    rw [Carbon.pers_dup_left (CodeAtomLoaded bigAtom pl) P]
    refine Carbon.Entails.trans
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ hsub)) ?_
    exact Carbon.Entails.of_eq (by
      rw [sepConj_comm (CodeAtomLoaded bigAtom pl), sepConj_assoc])
  refine Reaches.mono_pre hpre ?_
  refine hcps (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) (fun Q hQ => ?_)
  have hpc1 : (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc1]
  have hdrop : (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) ∗
        Q ∗ CodeAtomLoaded bigAtom pl) ⊢
      (CodeAtomLoaded bigAtom pl ∗ Q) := by
    refine Carbon.Entails.trans (Carbon.sepConj_elim_right _ _) ?_
    exact Carbon.Entails.of_eq (sepConj_comm Q (CodeAtomLoaded bigAtom pl))
  exact Reaches.mono_pre hdrop hQ

/-! ## 1. Shared `v` `len = 2` Loop (`subAtom 4000`, `enc +0x9028` = `dec +0xc984` = `dec1 +0x1e9c`) -/

@[expose] def invVL2Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 4000 (lit_slice_bytes% kyberEncapsNeonAtom 0x9028 0x70)
theorem invVL2Atom_len : invVL2Atom.bytes.length = 0x70 := by decide +kernel
theorem invVL2Atom_norel : invVL2Atom.relocs = [] := rfl
theorem invVL2Atom_align : Nat.max invVL2Atom.align 4 % 4 = 0 := rfl

@[expose] def InvVL2RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧ rb.simd.v0 = rb0.simd.v0 ∧
  rb.simd.v1 = rb0.simd.v1 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧
  rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧
  rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧
  rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧
  rb.simd.v31 = rb0.simd.v31
theorem InvVL2RegsPreserved_refl (rb : MachineRegs) : InvVL2RegsPreserved rb rb := by simp [InvVL2RegsPreserved]
theorem InvVL2RegsPreserved_trans {a b c : MachineRegs} (h1 : InvVL2RegsPreserved a b) (h2 : InvVL2RegsPreserved b c) :
    InvVL2RegsPreserved a c := by simp only [InvVL2RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem invVL2Atom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
    (vBase : BitVec 64) (dot : Poly16) (hdot : dot.size = 256)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * iter))
    (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter))
    (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' →
      rb'.x8 = BitVec.ofNat 64 (32 * (iter + 1)) →
      rb'.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * (iter + 1)) →
      rb'.x14 = vBase + BitVec.ofNat 64 (32 * iter) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr invVL2Atom.id
         else plCode.atomAddr invVL2Atom.id + 0x70#64)
        (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv vBase .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R) post) :
    Reaches onExit (plCode.atomAddr invVL2Atom.id)
      (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        loopPairInv vBase .full dot (neonInvNttStage16 2 127 true dot).1 iter ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr invVL2Atom.id)).symm]
  dsimp only [loopPairInv]
  have haddr16 : vBase + BitVec.ofNat 64 (32 * iter + 16) =
      (vBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [polyPairRange_uncons hiter, haddr16, Carbon.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)]
  cases rb with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd =>
  cases simd
  dsimp only at hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16 ⊢
  subst hx8; subst hx9; subst hx10; subst hv0; subst hv1; subst hv16
  sym_inv_seg invVL2Atom invVL2Atom_len invVL2Atom_norel invVL2Atom_align to 0x6c
  have hx8' : BitVec.ofNat 64 (32 * iter) + 32#64 = BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [← BitVec.ofNat_add, show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx9' : BitVec.ofNat 64 (248 - 8 * iter + 18446744073709551608) =
      BitVec.ofNat 64 (248 - 8 * (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hasm := invNttLayer2VecPair_eq_asm
    (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (127 - 4 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len2 hdot hiter; dsimp only at hpv
  simp only [hw11, hw12, hw13, tbl_zetaAtom_layer2 hiter, hx8', hx9']
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, ← haddr16]
  have hmem :
      (ptsToU128 (x10 + BitVec.ofNat 64 (32 * iter)) .full
          (PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU128 (x10 + BitVec.ofNat 64 (32 * iter + 16)) .full
          (PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
          (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) ∗
        RODataAtomLoaded zetaAtom pl ∗
        polyPairRange x10 .full (neonInvNttStage16 2 127 true dot).1 0 iter ∗
        polyPairRange x10 .full dot (iter + 1) (15 - iter) ∗ R) =
      (RODataAtomLoaded zetaAtom pl ∗
        loopPairInv x10 .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R) := by
    have hdrop := (Carbon.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)).symm
    rw [← sepConj_assoc (ptsToU64 _ _ _) (RODataAtomLoaded zetaAtom pl), hdrop]
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc]
    sep_perm
  rw [hmem]
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [InvVL2RegsPreserved]) rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [InvVL2RegsPreserved]) rfl rfl rfl

private theorem invVL2Atom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
      (vBase : BitVec 64) (dot : Poly16), dot.size = 256 →
    ∀ (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      InvVL2RegsPreserved rb0 rb →
      rb.x8 = BitVec.ofNat 64 (32 * iter) →
      rb.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter) →
      rb.x10 = vBase →
      rb.x11.truncate 16 = 20159#16 → rb.x12.truncate 16 = 62209#16 →
      rb.x13.truncate 16 = 3329#16 →
      rb.simd.v0 = dup8x16 1024#16 → rb.simd.v1 = dup8x16 0xf2ff#16 →
      rb.simd.v16 = 0x01000100050405040302030207060706#128 →
      (∀ rb', InvVL2RegsPreserved rb0 rb' → rb'.x8 = 512#64 →
        rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
        Reaches onExit (plCode.atomAddr invVL2Atom.id + 0x70#64)
          (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
            loopPairInv vBase .full dot (neonInvNttStage16 2 127 true dot).1 16 ∗ R) post) →
      Reaches onExit (plCode.atomAddr invVL2Atom.id)
        (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv vBase .full dot (neonInvNttStage16 2 127 true dot).1 iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode pl vBase dot hdot rb0 rb R post hpres0
      hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16 hnext
    refine invVL2Atom_iter_step onExit plCode pl vBase dot hdot iter (by omega) rb R post
      hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16 (fun rb1 hp1 hx8_1 hx9_1 hx14_1 => ?_)
    have hpres1 := InvVL2RegsPreserved_trans hpres0 hp1
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx8_1 hx9_1 hx14_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      have hp1_f := hp1; simp only [InvVL2RegsPreserved] at hp1_f
      exact ih (iter + 1) (by omega) hpos' onExit plCode pl vBase dot hdot rb0 rb1 R post hpres1
        hx8_1 hx9_1 (by simp [hp1_f, hx10])
        (by simp [hp1_f, hw11]) (by simp [hp1_f, hw12]) (by simp [hp1_f, hw13])
        (by simp [hp1_f, hv0]) (by simp [hp1_f, hv1]) (by simp [hp1_f, hv16]) hnext

theorem invVL2Atom_spec
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (plCode.atomAddr invVL2Atom.id + 0x70#64)
        (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (plCode.atomAddr invVL2Atom.id)
      (CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  rw [← loopPairInv_zero vBase .full dot (neonInvNttStage16 2 127 true dot).1]
  refine invVL2Atom_loop_from 16 0 rfl (by decide) onExit plCode pl vBase dot hdot rb rb R post
    (InvVL2RegsPreserved_refl rb) hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16
    (fun rb' hp hx8' hx9' hx14' => ?_)
  rw [loopPairInv_sixteen]; exact hnext rb' hp hx8' hx9' hx14'

theorem encVL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9098#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9028#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := invVL2Atom.bytes)
    (idx := 4000) (start := 0x9028) (len := 0x70) (endOff := 0x9098)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full dot ∗ R) ∗
        CodeAtomLoaded kyberEncapsNeonAtom pl =
      regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full dot ∗
        (R ∗ CodeAtomLoaded kyberEncapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine invVL2Atom_spec onExit plCode pl vBase dot hdot rb
    (R ∗ CodeAtomLoaded kyberEncapsNeonAtom pl) post hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16
    (fun rb' hp hx8' hx9' hx14' => ?_)
  rw [show CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗
        (R ∗ CodeAtomLoaded kyberEncapsNeonAtom pl) =
      CodeAtomLoaded invVL2Atom plCode ∗
        (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) ∗
        CodeAtomLoaded kyberEncapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx8' hx9' hx14')

theorem decVL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc9f4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc984#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := invVL2Atom.bytes)
    (idx := 4000) (start := 0xc984) (len := 0x70) (endOff := 0xc9f4)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full dot ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl =
      regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full dot ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine invVL2Atom_spec onExit plCode pl vBase dot hdot rb
    (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) post hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16
    (fun rb' hp hx8' hx9' hx14' => ?_)
  rw [show CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) =
      CodeAtomLoaded invVL2Atom plCode ∗
        (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx8' hx9' hx14')

theorem dec1VL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 248#64) (hx10 : rb.x10 = vBase)
    (hw11 : rb.x11.truncate 16 = 20159#16) (hw12 : rb.x12.truncate 16 = 62209#16)
    (hw13 : rb.x13.truncate 16 = 3329#16)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv16 : rb.simd.v16 = 0x01000100050405040302030207060706#128)
    (hnext : ∀ rb', InvVL2RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 120#64 → rb'.x14 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f0c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1e9c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full dot ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := invVL2Atom.bytes)
    (idx := 4000) (start := 0x1e9c) (len := 0x70) (endOff := 0x1f0c)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full dot ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl =
      regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full dot ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine invVL2Atom_spec onExit plCode pl vBase dot hdot rb
    (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) post hx8 hx9 hx10 hw11 hw12 hw13 hv0 hv1 hv16
    (fun rb' hp hx8' hx9' hx14' => ?_)
  rw [show CodeAtomLoaded invVL2Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) =
      CodeAtomLoaded invVL2Atom plCode ∗
        (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx8' hx9' hx14')

/-! ## 2. Shared `v` `len = 4` Loop (`subAtom 4001`, `enc +0x90c0` = `dec +0xca1c` = `dec1 +0x1f40`) -/

@[expose] def invVL4Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 4001 (lit_slice_bytes% kyberEncapsNeonAtom 0x90c0 0x58)
theorem invVL4Atom_len : invVL4Atom.bytes.length = 0x58 := by decide +kernel
theorem invVL4Atom_norel : invVL4Atom.relocs = [] := rfl
theorem invVL4Atom_align : Nat.max invVL4Atom.align 4 % 4 = 0 := rfl

@[expose] def InvVL4RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x10 = rb0.x10 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧ rb.simd.v0 = rb0.simd.v0 ∧
  rb.simd.v1 = rb0.simd.v1 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
  rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v17 = rb0.simd.v17 ∧
  rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧
  rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧
  rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvVL4RegsPreserved_refl (rb : MachineRegs) : InvVL4RegsPreserved rb rb := by simp [InvVL4RegsPreserved]
theorem InvVL4RegsPreserved_trans {a b c : MachineRegs} (h1 : InvVL4RegsPreserved a b) (h2 : InvVL4RegsPreserved b c) :
    InvVL4RegsPreserved a c := by simp only [InvVL4RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem invVL4Atom_iter_step
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
    (vBase : BitVec 64) (p1 : Poly16) (hp1 : p1.size = 256)
    (iter : Nat) (hiter : iter < 16)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * iter))
    (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter))
    (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' →
      rb'.x8 = BitVec.ofNat 64 (32 * (iter + 1)) →
      rb'.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * (iter + 1)) →
      rb'.x11 = vBase + BitVec.ofNat 64 (32 * iter) →
      Reaches onExit
        (if iter + 1 < 16 then plCode.atomAddr invVL4Atom.id
         else plCode.atomAddr invVL4Atom.id + 0x58#64)
        (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv vBase .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R) post) :
    Reaches onExit (plCode.atomAddr invVL4Atom.id)
      (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        loopPairInv vBase .full p1 (neonInvNttStage16 4 63 false p1).1 iter ∗ R) post := by
  rw [(BitVec.add_zero (plCode.atomAddr invVL4Atom.id)).symm]
  dsimp only [loopPairInv]
  have haddr16 : vBase + BitVec.ofNat 64 (32 * iter + 16) =
      (vBase + BitVec.ofNat 64 (32 * iter)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [polyPairRange_uncons hiter, haddr16, Carbon.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)]
  cases rb with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd =>
  cases simd
  dsimp only at hx8 hx9 hx10 hv0 hv1 hv7 ⊢
  subst hx8; subst hx9; subst hx10; subst hv0; subst hv1; subst hv7
  sym_inv_seg invVL4Atom invVL4Atom_len invVL4Atom_norel invVL4Atom_align to 0x54
  have hx8' : BitVec.ofNat 64 (32 * iter) + 32#64 = BitVec.ofNat 64 (32 * (iter + 1)) := by
    rw [← BitVec.ofNat_add, show 32 * iter + 32 = 32 * (iter + 1) by omega]
  have hx9' : BitVec.ofNat 64 (124 - 4 * iter + 18446744073709551612) =
      BitVec.ofNat 64 (124 - 4 * (iter + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hasm := invNttLayer4VecPair_eq_asm
    (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (63 - 2 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len4 hp1 hiter; dsimp only at hpv
  simp only [tbl_zetaAtom_layer4 hiter, hx8', hx9']
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, ← haddr16]
  have hmem :
      (ptsToU128 (x10 + BitVec.ofNat 64 (32 * iter)) .full
          (PolyVec128 (neonInvNttStage16 4 63 false p1).1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU128 (x10 + BitVec.ofNat 64 (32 * iter + 16)) .full
          (PolyVec128 (neonInvNttStage16 4 63 false p1).1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
        ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
          (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) ∗
        RODataAtomLoaded zetaAtom pl ∗
        polyPairRange x10 .full (neonInvNttStage16 4 63 false p1).1 0 iter ∗
        polyPairRange x10 .full p1 (iter + 1) (15 - iter) ∗ R) =
      (RODataAtomLoaded zetaAtom pl ∗
        loopPairInv x10 .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R) := by
    have hdrop := (Carbon.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)).symm
    rw [← sepConj_assoc (ptsToU32 _ _ _) (RODataAtomLoaded zetaAtom pl), hdrop]
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc]
    sep_perm
  rw [hmem]
  sym_branch hbne
  · have h15 : iter + 1 < 16 := by
      by_contra hge
      have hi15 : iter = 15 := by omega
      subst hi15
      cases hbne
    simp only [h15, ↓reduceIte] at hnext
    rw [BitVec.add_zero]
    exact hnext _ (by simp [InvVL4RegsPreserved]) rfl rfl rfl
  · have h15 : ¬ (iter + 1 < 16) := by
      intro hlt
      rcases (show iter = 0 ∨ iter = 1 ∨ iter = 2 ∨ iter = 3 ∨ iter = 4 ∨ iter = 5 ∨ iter = 6 ∨
          iter = 7 ∨ iter = 8 ∨ iter = 9 ∨ iter = 10 ∨ iter = 11 ∨ iter = 12 ∨ iter = 13 ∨ iter = 14
          by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hbne
    simp only [h15, ↓reduceIte] at hnext
    exact hnext _ (by simp [InvVL4RegsPreserved]) rfl rfl rfl

private theorem invVL4Atom_loop_from (rem : Nat) :
    ∀ (iter : Nat), iter + rem = 16 → 0 < rem →
    ∀ (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement)
      (vBase : BitVec 64) (p1 : Poly16), p1.size = 256 →
    ∀ (rb0 rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      InvVL4RegsPreserved rb0 rb →
      rb.x8 = BitVec.ofNat 64 (32 * iter) →
      rb.x9 = pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter) →
      rb.x10 = vBase →
      rb.simd.v0 = dup8x16 62209#16 → rb.simd.v1 = dup8x16 3329#16 →
      rb.simd.v7 = 0x01000100010001000302030203020302#128 →
      (∀ rb', InvVL4RegsPreserved rb0 rb' → rb'.x8 = 512#64 →
        rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
        Reaches onExit (plCode.atomAddr invVL4Atom.id + 0x58#64)
          (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
            loopPairInv vBase .full p1 (neonInvNttStage16 4 63 false p1).1 16 ∗ R) post) →
      Reaches onExit (plCode.atomAddr invVL4Atom.id)
        (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
          loopPairInv vBase .full p1 (neonInvNttStage16 4 63 false p1).1 iter ∗ R) post := by
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro iter hrem _ onExit plCode pl vBase p1 hp1 rb0 rb R post hpres0
      hx8 hx9 hx10 hv0 hv1 hv7 hnext
    refine invVL4Atom_iter_step onExit plCode pl vBase p1 hp1 iter (by omega) rb R post
      hx8 hx9 hx10 hv0 hv1 hv7 (fun rb1 hp1' hx8_1 hx9_1 hx11_1 => ?_)
    have hpres1 := InvVL4RegsPreserved_trans hpres0 hp1'
    rcases Nat.eq_zero_or_pos rem' with rfl | hpos'
    · have hi15 : iter = 15 := by omega
      subst hi15; simp only [show ¬ (15 + 1 < 16) by omega, ↓reduceIte]
      exact hnext rb1 hpres1 hx8_1 hx9_1 hx11_1
    · have hlt : iter + 1 < 16 := by omega
      simp only [hlt, ↓reduceIte]
      have hpf := hp1'; simp only [InvVL4RegsPreserved] at hpf
      exact ih (iter + 1) (by omega) hpos' onExit plCode pl vBase p1 hp1 rb0 rb1 R post hpres1
        hx8_1 hx9_1 (by simp [hpf, hx10])
        (by simp [hpf, hv0]) (by simp [hpf, hv1]) (by simp [hpf, hv7]) hnext

theorem invVL4Atom_spec
    (onExit : ProcessOutcome → Prop) (plCode pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (plCode.atomAddr invVL4Atom.id + 0x58#64)
        (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (plCode.atomAddr invVL4Atom.id)
      (CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  rw [← loopPairInv_zero vBase .full p1 (neonInvNttStage16 4 63 false p1).1]
  refine invVL4Atom_loop_from 16 0 rfl (by decide) onExit plCode pl vBase p1 hp1 rb rb R post
    (InvVL4RegsPreserved_refl rb) hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => ?_)
  rw [loopPairInv_sixteen]; exact hnext rb' hp hx8' hx9' hx11'

theorem encVL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9118#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x90c0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := invVL4Atom.bytes)
    (idx := 4001) (start := 0x90c0) (len := 0x58) (endOff := 0x9118)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full p1 ∗ R) ∗
        CodeAtomLoaded kyberEncapsNeonAtom pl =
      regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full p1 ∗
        (R ∗ CodeAtomLoaded kyberEncapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine invVL4Atom_spec onExit plCode pl vBase p1 hp1 rb
    (R ∗ CodeAtomLoaded kyberEncapsNeonAtom pl) post hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => ?_)
  rw [show CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗
        (R ∗ CodeAtomLoaded kyberEncapsNeonAtom pl) =
      CodeAtomLoaded invVL4Atom plCode ∗
        (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) ∗
        CodeAtomLoaded kyberEncapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx8' hx9' hx11')

theorem decVL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xca74#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xca1c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := invVL4Atom.bytes)
    (idx := 4001) (start := 0xca1c) (len := 0x58) (endOff := 0xca74)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full p1 ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl =
      regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full p1 ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine invVL4Atom_spec onExit plCode pl vBase p1 hp1 rb
    (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) post hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => ?_)
  rw [show CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) =
      CodeAtomLoaded invVL4Atom plCode ∗
        (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx8' hx9' hx11')

theorem dec1VL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (vBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 124#64) (hx10 : rb.x10 = vBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv7 : rb.simd.v7 = 0x01000100010001000302030203020302#128)
    (hnext : ∀ rb', InvVL4RegsPreserved rb rb' → rb'.x8 = 512#64 →
      rb'.x9 = pl.atomAddr zetaAtom.id + 60#64 → rb'.x11 = vBase + 480#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f40#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full p1 ∗ R) post := by
  refine reaches_cps_subslice_noRelocs kyberDecapsNeonAtom_bytes_len (bs := invVL4Atom.bytes)
    (idx := 4001) (start := 0x1f40) (len := 0x58) (endOff := 0x1f98)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun plCode hback => ?_)
  rw [show (regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full p1 ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl =
      regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗ polyVecSlots vBase .full p1 ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) by simp only [sepConj_assoc]]
  refine invVL4Atom_spec onExit plCode pl vBase p1 hp1 rb
    (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) post hx8 hx9 hx10 hv0 hv1 hv7
    (fun rb' hp hx8' hx9' hx11' => ?_)
  rw [show CodeAtomLoaded invVL4Atom plCode ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗
        (R ∗ CodeAtomLoaded kyberDecapsNeonAtom pl) =
      CodeAtomLoaded invVL4Atom plCode ∗
        (regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots vBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) ∗
        CodeAtomLoaded kyberDecapsNeonAtom pl by simp only [sepConj_assoc]]
  exact hback _ (hnext rb' hp hx8' hx9' hx11')

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV
