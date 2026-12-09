/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37 -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Per-Row NEON `InvNTT` + `e1[i]` Normalization & Row Advance (`Decaps768ReencUInvNtt`)

Proves `step_reencU_invntt_row` (`+0x9e54 -> +0x9af8 / +0xb584`), chaining Stage 1
(`+0x9e54..+0x9ec4`), Stage 2 (`+0x9ec4..+0x9f28`), Stages 3–7 (`step_reencU_invntt_37`,
`+0x9f28..+0xb4e4`), the 16-iteration `+MontMul(1441) + e1[i] + Barrett` loop (`+0xb4e4..+0xb564`),
and the outer-row advance (`+0xb564..+0xb584`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h_eq_mla)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom Decaps768LoadedCtx
  reaches_with_subCtx poly16ToBytes vec32ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (neonInvNttStage16_size)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (stage1Mask16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (ctx_decapsNeon)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (simdTwistedMont_1441)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt12 (
  bind_regs1 step_u_l1_setup step_u_l1_loop step_u_l2_setup step_u_l2_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37 (
  step_reencU_invntt_37 invNttNormOut16 postInvNtt_vec_eq invNttNormOut16_spec)

/-! ## 1. Post-`InvNTT` + `e1[i]` Loop (`+0xb4e4 .. +0xb564`) & Row Advance (`+0xb564 .. +0xb584`) -/

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc P' post) (hframe : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe hstep

private theorem cst3f0_eq : libcrux_ml_kem_cst16_off3f0Atom.bytes = leBytes128 stage1Mask16 := by decide

private theorem bv64_off_add (base : BitVec 64) (a b c : Nat) (h : a + b = c) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private def uPostBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb4e4 0x00a0

private theorem cal_uPost (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtom 631 uPostBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)) :=
  (ctx_decapsNeon pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := 631) (start := 0xb4e4) (len := 0x00a0)
      rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

@[expose] def UPostPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧
  rb'.simd.v0 = rb.simd.v0 ∧ rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v16 = rb.simd.v16 ∧
  rb'.simd.v17 = rb.simd.v17 ∧ rb'.simd.v23 = rb.simd.v23

theorem UPostPreserved.refl (rb : MachineRegs) : UPostPreserved rb rb := by
  dsimp only [UPostPreserved]; ((repeat refine ⟨rfl, ?_⟩); rfl)

theorem UPostPreserved.trans {a b c : MachineRegs} (h1 : UPostPreserved a b) (h2 : UPostPreserved b c) :
    UPostPreserved a c := by
  rcases h1 with ⟨s, x1, x8, x10, x11, x12, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x28, x29, v0, v11, v16, v17, v23⟩
  rcases h2 with ⟨s', x1', x8', x10', x11', x12', x14', x15', x16', x17', x18', x19', x20', x21', x22', x23', x24', x25', x26', x28', x29', v0', v11', v16', v17', v23'⟩
  exact ⟨s'.trans s, x1'.trans x1, x8'.trans x8, x10'.trans x10, x11'.trans x11, x12'.trans x12,
    x14'.trans x14, x15'.trans x15, x16'.trans x16, x17'.trans x17, x18'.trans x18, x19'.trans x19,
    x20'.trans x20, x21'.trans x21, x22'.trans x22, x23'.trans x23, x24'.trans x24, x25'.trans x25,
    x26'.trans x26, x28'.trans x28, x29'.trans x29,
    v0'.trans v0, v11'.trans v11, v16'.trans v16, v17'.trans v17, v23'.trans v23⟩

private theorem post_x0_sub {m : Nat} (hm : m < 16) :
    BitVec.ofNat 64 (16 - m) - 1#64 = BitVec.ofNat 64 (16 - (m + 1)) := by revert m hm; decide
private theorem post_b_ne_lt15 {m : Nat} (hm : m < 16) (hm15 : m ≠ 15) :
    (BitVec.ofNat 64 (16 - m) != 1#64) = true := by revert m hm hm15; decide

section PostBodyIrred
attribute [local irreducible] Decaps768LoadedCtx PolyVec128 neonInvNttMontgomery16 invNttNormOut16

private theorem step_u_post_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uSlot eSlot : BitVec 64} {rb : MachineRegs}
    {dot e : Poly16} {dqE : Dfrac} {i m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hdot : dot.size = 256) (hm : m < 16) (_hi : i < 3)
    (hx0 : rb.x0 = BitVec.ofNat 64 (16 - m))
    (hx9 : rb.x9 = eSlot + 0x10#64)
    (hx13 : rb.x13 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m))
    (hx20 : rb.x20 = sp + 0x5800#64)
    (hx23 : rb.x23 = 0x5a1#64) (hx24 : rb.x24 = 0xd8a1#64)
    (huSlot : (sp + 0x5800#64) + BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) = uSlot + 0x10#64)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hcont : ∀ rb1 : MachineRegs, UPostPreserved rb rb1 →
      rb1.x0 = BitVec.ofNat 64 (16 - (m + 1)) →
      rb1.x9 = eSlot + 0x30#64 →
      rb1.x13 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * (m + 1)) →
      let k0 : Fin 32 := ⟨2 * m, by omega⟩
      let k1 : Fin 32 := ⟨2 * m + 1, by omega⟩
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if m = 15 then 0xb564#64 else 0xb4e4#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo uSlot .full (leBytes128 (PolyVec128 (invNttNormOut16 dot e) k0)) ∗
          ptsTo (uSlot + 16#64) .full (leBytes128 (PolyVec128 (invNttNormOut16 dot e) k1)) ∗
          ptsTo eSlot dqE (leBytes128 (PolyVec128 e k0)) ∗
          ptsTo (eSlot + 16#64) dqE (leBytes128 (PolyVec128 e k1)) ∗ R) post) :
    let k0 : Fin 32 := ⟨2 * m, by omega⟩
    let k1 : Fin 32 := ⟨2 * m + 1, by omega⟩
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo uSlot .full (leBytes128 (PolyVec128 (neonInvNttMontgomery16 dot) k0)) ∗
        ptsTo (uSlot + 16#64) .full (leBytes128 (PolyVec128 (neonInvNttMontgomery16 dot) k1)) ∗
        ptsTo eSlot dqE (leBytes128 (PolyVec128 e k0)) ∗
        ptsTo (eSlot + 16#64) dqE (leBytes128 (PolyVec128 e k1)) ∗ R) post := by
  dsimp only
  let k0 : Fin 32 := ⟨2 * m, by omega⟩
  let k1 : Fin 32 := ⟨2 * m + 1, by omega⟩
  rw [show ptsTo uSlot .full (leBytes128 (PolyVec128 (neonInvNttMontgomery16 dot) k0)) =
        ptsTo (uSlot + 0#64) .full (leBytes128 (PolyVec128 (neonInvNttMontgomery16 dot) k0)) by rw [BitVec.add_zero],
      show ptsTo eSlot dqE (leBytes128 (PolyVec128 e k0)) =
        ptsTo (eSlot + 0#64) dqE (leBytes128 (PolyVec128 e k0)) by rw [BitVec.add_zero]]
  refine reaches_with_subCtx (cal_uPost pl) ?_
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx0 hx9 hx13 hx20 hx23 hx24 hv11 hv16 hv17 hv23
  subst hx0 hx9 hx13 hx20 hx23 hx24 hv11 hv16 hv17 hv23
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id from rfl]
  u_raw_steps to 0x04
  change Add.add _ _ = _ at huSlot
  rw [huSlot]
  u_raw_steps to 0x7c
  have htr5a1 : BitVec.truncate 16 (1441#64) = 0x5a1#16 := rfl
  have htrD8a1 : BitVec.truncate 16 (55457#64) = 0xd8a1#16 := rfl
  have hr23 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 23#5) = r.x23 := rfl
  have hr24 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 24#5) = r.x24 := rfl
  simp only [hr23, hr24, htr5a1, htrD8a1, simdTwistedMont_1441, simdBarrett8h_eq_mla]
  rw [postInvNtt_vec_eq hdot k0, postInvNtt_vec_eq hdot k1, BitVec.add_zero uSlot, BitVec.add_zero eSlot]
  have hx0_sub := post_x0_sub hm
  have hx9_add : (eSlot + 0x10#64) + 0x20#64 = eSlot + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have hx13_add : BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) + 0x20#64 =
      BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * (m + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  sym_branch hbr <;> change (BitVec.ofNat 64 (16 - m) != 1#64) = _ at hbr
  · by_cases hm15 : m = 15
    · subst hm15; exfalso; exact absurd hbr (by decide)
    · simp only [hm15, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id + 0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64) + 0#64 = _; rw [BitVec.add_zero]]
      apply bind_regs1; intro rb1 hrb1
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact UPostPreserved.refl _)
          (by subst hrb1; exact hx0_sub) (by subst hrb1; exact hx9_add) (by subst hrb1; exact hx13_add))
  · by_cases hm15 : m = 15
    · subst hm15; simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id + 0x80#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0xb564#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64) + 0x80#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb1 hrb1
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact UPostPreserved.refl _)
          (by subst hrb1; exact hx0_sub) (by subst hrb1; exact hx9_add) (by subst hrb1; exact hx13_add))
    · exfalso; rw [post_b_ne_lt15 hm hm15] at hbr; cases hbr

end PostBodyIrred

section PostLoopIrred
attribute [local irreducible] Decaps768LoadedCtx leBytes128 PolyVec128 neonInvNttMontgomery16 invNttNormOut16

set_option maxHeartbeats 800000 in
private theorem step_u_post_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr eAddr : BitVec 64} {dot e : Poly16} {dqE : Dfrac} {i : Nat}
    (hdot : dot.size = 256) (hi : i < 3)
    (huAddr : uAddr = sp + BitVec.ofNat 64 (0x5800 + 0x200 * i)) :
    ∀ (rem : Nat) {m : Nat} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      0 < rem →
      m + rem = 16 →
      rb.x0 = BitVec.ofNat 64 (16 - m) →
      rb.x9 = (eAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 →
      rb.x13 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) →
      rb.x20 = sp + 0x5800#64 →
      rb.x23 = 0x5a1#64 → rb.x24 = 0xd8a1#64 →
      rb.simd.v11 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 0xd01#16 →
      rb.simd.v17 = dup8x16 20159#16 → rb.simd.v23 = dup8x16 0xf2ff#16 →
      (∀ rb' : MachineRegs, UPostPreserved rb rb' →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb564#64)
          (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
            vec32SlotsFrom uAddr .full (PolyVec128 (invNttNormOut16 dot e)) (2 * m) (2 * rem) ∗
            vec32SlotsFrom eAddr dqE (PolyVec128 e) (2 * m) (2 * rem) ∗ R) post) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
          vec32SlotsFrom uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) (2 * m) (2 * rem) ∗
          vec32SlotsFrom eAddr dqE (PolyVec128 e) (2 * m) (2 * rem) ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro m rb R post _ hm hx0 hx9 hx13 hx20 hx23 hx24 hv11 hv16 hv17 hv23 hcont
    have hm16 : m < 16 := by omega
    have hmul2 : 2 * (rem' + 1) = (2 * rem' + 1) + 1 := by omega
    have hk2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    have ha0 : 16 * (2 * m) = 32 * m := by omega
    have hu1 : uAddr + BitVec.ofNat 64 (16 * (2 * m + 1)) = (uAddr + BitVec.ofNat 64 (32 * m)) + 16#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have he1 : eAddr + BitVec.ofNat 64 (16 * (2 * m + 1)) = (eAddr + BitVec.ofNat 64 (32 * m)) + 16#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have huSlot : (sp + 0x5800#64) + BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) =
        (uAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 := by
      subst huAddr; simp only [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hmul2]; dsimp only [vec32SlotsFrom]; rw [hmod0, hmod1, ha0, hu1, he1, hk2]
    refine reaches_frame
      (step_u_post_body hdot hm16 hi hx0 hx9 hx13 hx20 hx23 hx24 huSlot hv11 hv16 hv17 hv23
        (fun rb1 hp1 hx0_1 hx9_1 hx13_1 => ?_)) (by invntt_frame)
    by_cases hrem0 : rem' = 0
    · subst hrem0
      have hm15 : m = 15 := by omega
      subst hm15; simp only [↓reduceIte]
      refine Reaches.mono_pre ?_ (hcont rb1 hp1)
      dsimp only [vec32SlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
      rw [show uAddr + BitVec.ofNat 64 496 = (uAddr + BitVec.ofNat 64 480) + 16#64 by rw [BitVec.add_assoc]; rfl,
          show eAddr + BitVec.ofNat 64 496 = (eAddr + BitVec.ofNat 64 480) + 16#64 by rw [BitVec.add_assoc]; rfl]
      invntt_frame
    · have hm15 : m ≠ 15 := by omega
      simp only [hm15, ↓reduceIte]
      have hx9_next : rb1.x9 = (eAddr + BitVec.ofNat 64 (32 * (m + 1))) + 0x10#64 := by
        rw [hx9_1, BitVec.add_assoc, BitVec.add_assoc]
        apply congrArg (eAddr + ·)
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ⟨_, _, _, _, _, _, _, _, _, _, _, _, p1_x20, _, _, p1_x23, p1_x24, _, _, _, _,
        _, p1_v11, p1_v16, p1_v17, p1_v23⟩ := hp1
      refine reaches_frame
        (ih (m := m + 1) (rb := rb1) (by omega) (by omega)
          hx0_1 hx9_next hx13_1
          (p1_x20.trans hx20) (p1_x23.trans hx23) (p1_x24.trans hx24)
          (p1_v11.trans hv11) (p1_v16.trans hv16) (p1_v17.trans hv17) (p1_v23.trans hv23)
          (fun rb' hp2 => ?_)) (by invntt_frame)
      refine Reaches.mono_pre ?_ (hcont rb' (hp1.trans hp2))
      rw [hmul2]; dsimp only [vec32SlotsFrom]; rw [hmod0, hmod1, ha0, hu1, he1, hk2]
      invntt_frame

end PostLoopIrred

section RowNextIrred
attribute [local irreducible] Decaps768LoadedCtx leBytes128

private theorem step_u_row_next {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp aRowAddr : BitVec 64} {dqA0 : Dfrac} {rb : MachineRegs}
    {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = sp + BitVec.ofNat 64 (0x5810 + 0x200 * i))
    (hx10 : rb.x10 = sp + BitVec.ofNat 64 (0x5170 + 0x200 * i))
    (hx12 : rb.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i))
    (hx19 : rb.x19 = BitVec.ofNat 64 (0x600 * (i + 1)))
    (hx25 : rb.x25 = 0x1800#64)
    (hx28 : rb.x28 = aRowAddr)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = rb.x1 →
      rb'.x8 = sp + BitVec.ofNat 64 (0x5810 + 0x200 * (i + 1)) →
      rb'.x10 = sp + BitVec.ofNat 64 (0x5170 + 0x200 * (i + 1)) →
      rb'.x11 = rb.x11 →
      rb'.x12 = BitVec.ofNat 64 (0x10 + 0x200 * (i + 1)) →
      rb'.x14 = rb.x14 → rb'.x15 = rb.x15 → rb'.x16 = rb.x16 → rb'.x17 = rb.x17 →
      rb'.x18 = rb.x18 →
      rb'.x19 = BitVec.ofNat 64 (0x600 * (i + 2)) →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 → rb'.x23 = rb.x23 →
      rb'.x24 = rb.x24 → rb'.x25 = 0x1800#64 →
      rb'.x28 = aRowAddr + 0x600#64 → rb'.x29 = rb.x29 →
      rb'.simd.v0 = rb.simd.v0 → rb'.simd.v11 = rb.simd.v11 →
      rb'.simd.v22 = stage1Mask16 → rb'.simd.v23 = rb.simd.v23 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if i = 2 then 0xb584#64 else 0x9af8#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb564#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post := by
  have hx8_add := bv64_off_add sp (0x5810 + 0x200 * i) 0x200 (0x5810 + 0x200 * (i + 1)) (by omega)
  have hx10_add := bv64_off_add sp (0x5170 + 0x200 * i) 0x200 (0x5170 + 0x200 * (i + 1)) (by omega)
  rw [cst3f0_eq]
  refine reaches_with_subCtx (cal_uPost pl) ?_
  cases rb; rename_i spR pstateR fpsrR simd_i; cases simd_i
  dsimp only at hsp hx8 hx10 hx12 hx19 hx25 hx28
  subst hsp; subst hx8 hx10 hx12 hx19 hx25 hx28
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0xb564#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id + 0x80#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64) + 0x80#64; rw [BitVec.add_assoc]; rfl]
  u_raw_steps to 0x9c
  have hx12_add : BitVec.ofNat 64 (0x10 + 0x200 * i) + 0x200#64 = BitVec.ofNat 64 (0x10 + 0x200 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx19_add : BitVec.ofNat 64 (0x600 * (i + 1)) + 0x600#64 = BitVec.ofNat 64 (0x600 * (i + 2)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc3f0 := cst3f0_eq
  sym_branch hbr <;> change (BitVec.ofNat 64 (0x600 * (i + 1)) + 0x600#64 != 0x1800#64) = _ at hbr
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id - 0x19ec#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x9af8#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64) - 0x19ec#64 = _
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb' hrb'
      refine Reaches.mono_pre (by rw [hc3f0]; invntt_frame)
        (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; exact hx8_add)
          (by subst hrb'; exact hx10_add) (by subst hrb'; rfl) (by subst hrb'; exact hx12_add)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; exact hx19_add) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id - 0x19ec#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0x9af8#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64) - 0x19ec#64 = _
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb' hrb'
      refine Reaches.mono_pre (by rw [hc3f0]; invntt_frame)
        (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; exact hx8_add)
          (by subst hrb'; exact hx10_add) (by subst hrb'; rfl) (by subst hrb'; exact hx12_add)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; exact hx19_add) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
    · exfalso; exact absurd hbr (by decide)
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exfalso; exact absurd hbr (by decide)
    · exfalso; exact absurd hbr (by decide)
    · simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)).atomAddr (subAtom 631 uPostBytes).id + 0xa0#64 =
        pl.atomAddr decapsulateNeonAtom.id + 0xb584#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64) + 0xa0#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs1; intro rb' hrb'
      refine Reaches.mono_pre (by rw [hc3f0]; invntt_frame)
        (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; exact hx8_add)
          (by subst hrb'; exact hx10_add) (by subst hrb'; rfl) (by subst hrb'; exact hx12_add)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; exact hx19_add) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))

end RowNextIrred

/-! ## 2. Full Per-Row `InvNTT` + `e1[i]` + Advance Contract (`+0x9e54 -> +0x9af8 / +0xb584`) -/

section RowIrred
attribute [local irreducible] Decaps768LoadedCtx leBytes128 PolyVec128 neonInvNttStage16 neonInvNttMontgomery16 invNttNormOut16

theorem step_reencU_invntt_row {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr eAddr aRowAddr : BitVec 64} {dq90 dqA0 dqE : Dfrac}
    {rb : MachineRegs} {dot e : Poly16} {aRow rHat : Array Poly} {fe : Poly} {i : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (huAddr : uAddr = sp + BitVec.ofNat 64 (0x5800 + 0x200 * i))
    (heAddr : eAddr = sp + BitVec.ofNat 64 (0x5160 + 0x200 * i))
    (hx8 : rb.x8 = sp + BitVec.ofNat 64 (0x5810 + 0x200 * i))
    (hx10 : rb.x10 = sp + BitVec.ofNat 64 (0x5170 + 0x200 * i))
    (hx12 : rb.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i))
    (hx18 : rb.x18 = 0x4ebf#64)
    (hx19 : rb.x19 = BitVec.ofNat 64 (0x600 * (i + 1)))
    (hx20 : rb.x20 = sp + 0x5800#64) (hx21 : rb.x21 = 31498#64)
    (hx22 : rb.x22 = pl.atomAddr zetasAtom.id)
    (hx23 : rb.x23 = 0x5a1#64) (hx24 : rb.x24 = 0xd8a1#64) (hx25 : rb.x25 = 0x1800#64)
    (hx26 : rb.x26 = uAddr) (hx28 : rb.x28 = aRowAddr)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv18 : rb.simd.v18 = dup8x16 0xf301#16) (hv22 : rb.simd.v22 = stage1Mask16)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hdot_b : PolyBounded16 6528 dot) (hdot_r : PolyRepresentsMontInv dot (vecDotNtt 3 aRow rHat))
    (he_b : PolyBounded16 2 e) (he_r : PolyRepresents e fe)
    (hcont : ∀ rb' : MachineRegs,
      PolyBounded16 1664 (invNttNormOut16 dot e) →
      PolyRepresents (invNttNormOut16 dot e) (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe) →
      rb'.sp = sp → rb'.x1 = rb.x1 →
      rb'.x8 = sp + BitVec.ofNat 64 (0x5810 + 0x200 * (i + 1)) →
      rb'.x10 = sp + BitVec.ofNat 64 (0x5170 + 0x200 * (i + 1)) →
      rb'.x11 = rb.x11 →
      rb'.x12 = BitVec.ofNat 64 (0x10 + 0x200 * (i + 1)) →
      rb'.x14 = rb.x14 → rb'.x15 = rb.x15 → rb'.x16 = rb.x16 → rb'.x17 = rb.x17 →
      rb'.x18 = 0x4ebf#64 →
      rb'.x19 = BitVec.ofNat 64 (0x600 * (i + 2)) →
      rb'.x20 = sp + 0x5800#64 → rb'.x21 = 31498#64 → rb'.x22 = pl.atomAddr zetasAtom.id →
      rb'.x23 = 0x5a1#64 → rb'.x24 = 0xd8a1#64 → rb'.x25 = 0x1800#64 →
      rb'.x28 = aRowAddr + 0x600#64 → rb'.x29 = rb.x29 →
      rb'.simd.v0 = rb.simd.v0 → rb'.simd.v11 = dup8x16 1024#16 →
      rb'.simd.v22 = stage1Mask16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + (if i = 2 then 0xb584#64 else 0x9af8#64))
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo uAddr .full (poly16ToBytes (invNttNormOut16 dot e)) ∗
          ptsTo eAddr dqE (poly16ToBytes e) ∗
          ptsToUninit (sp + 0x7c0#64) 0x190 ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9e54#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo uAddr .full (poly16ToBytes dot) ∗
        ptsTo eAddr dqE (poly16ToBytes e) ∗
        ptsToUninit (sp + 0x7c0#64) 0x190 ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post := by
  have hdot : dot.size = 256 := hdot_b.1
  have hp1_sz : (neonInvNttStage16 2 127 true dot).1.size = 256 :=
    neonInvNttStage16_size (len := 2) (kInit := 127) (barrettFirst := true) hdot (by decide) ⟨64, rfl⟩
  obtain ⟨hout_b, hout_r⟩ := invNttNormOut16_spec hdot_b hdot_r he_b he_r
  have hx8_u : rb.x8 = (uAddr + BitVec.ofNat 64 (32 * 0)) + 0x10#64 := by
    rw [hx8, huAddr, show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx10_e : rb.x10 = (eAddr + BitVec.ofNat 64 (32 * 0)) + 0x10#64 := by
    rw [hx10, heAddr, show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  change Reaches _ _ (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
    ptsTo uAddr .full (vec32ToBytes (PolyVec128 dot)) ∗ _) post
  rw [ptsTo_vec32ToBytes_eq_slots16 uAddr .full (PolyVec128 dot)]
  refine reaches_frame (step_u_l1_setup fun rb0 hp0 hx9_0 hx13_0 => ?_) (by invntt_frame)
  have ⟨_, _, _, _, _, _, _, _, _, _, p0_x18, _, _, _, p0_x22, _, _, _, _, _, _,
    _, p0_v11, p0_v16, p0_v18, p0_v22, p0_v23⟩ := hp0
  refine reaches_frame
    (step_u_l1_loop hdot 16 (m := 0) (rb := rb0) rfl (hx9_0.trans hx8_u) hx13_0
      (p0_x18.trans hx18) (p0_x22.trans hx22)
      (p0_v11.trans hv11) (p0_v16.trans hv16) (p0_v18.trans hv18) (p0_v22.trans hv22) (p0_v23.trans hv23)
      (fun h => absurd h (by decide)) (fun rb1 hp1 hv17_1 => ?_))
    (by invntt_frame)
  have hp01 := hp0.trans hp1
  refine reaches_frame
    (step_u_l2_setup (dq90 := dq90) (hp01.1.trans hsp) hsp_al fun rb2 hp2 hv17_2 hv2_2 hx9_2 hx13_2 => ?_)
    (by invntt_frame)
  have hp012 := hp01.trans hp2
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, p012_x22, _, _, _, _, _, _,
    _, _, p012_v16, p012_v18, _, _⟩ := hp012
  refine reaches_frame
    (step_u_l2_loop hp1_sz 16 (m := 0) (rb := rb2) rfl
      (hx9_2.trans (hp01.2.2.1.trans hx8_u)) hx13_2
      (p012_x22.trans hx22) hv2_2 (p012_v16.trans hv16) (p012_v18.trans hv18)
      (fun rb3 hp3 hv17_3 => ?_))
    (by invntt_frame)
  have hp0123 := hp012.trans hp3
  have ⟨c3_sp, c3_x1, c3_x8, c3_x10, c3_x11, c3_x12, c3_x14, c3_x15, c3_x16, c3_x17, c3_x18,
    c3_x19, c3_x20, c3_x21, c3_x22, c3_x23, c3_x24, c3_x25, c3_x26, c3_x28, c3_x29,
    c3_v0, c3_v11, c3_v16, _, _, _⟩ := hp0123
  have hv17_3' : rb3.simd.v17 = dup8x16 20159#16 := hv17_3.trans (hv17_2.trans hv17_1)
  let p2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1
  have hp2_slots : vec32SlotsFrom uAddr .full (PolyVec128 p2) (2 * 0) (2 * 16) =
      ptsTo uAddr .full (poly16ToBytes p2) :=
    (ptsTo_vec32ToBytes_eq_slots16 uAddr .full (PolyVec128 p2)).symm
  rw [hp2_slots]
  refine reaches_frame
    (step_reencU_invntt_37 (rb := rb3) (dot := dot) (p2 := p2)
      (c3_sp.trans hsp) hsp_al (c3_x21.trans hx21) (c3_x26.trans hx26)
      (c3_v11.trans hv11) (c3_v16.trans hv16) hv17_3' hdot rfl
      fun rb4 hp4 hx0_4 hx9_4 hx13_4 hv11_4 hv16_4 hv17_4 hv23_4 => ?_)
    (by invntt_frame)
  have ⟨c4_sp, c4_x1, _, _, _, _, _, _, c4_x8, c4_x10, c4_x11, c4_x12, c4_x14, c4_x15,
    c4_x16, c4_x17, c4_x18, c4_x19, c4_x20, c4_x21, c4_x22, c4_x23, c4_x24, c4_x25,
    _, _, c4_x28, c4_x29, _, c4_v0⟩ := hp4
  change Reaches _ _ (Decaps768LoadedCtx pl ∗ regsOwn rb4 ∗
    ptsTo uAddr .full (vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 dot))) ∗ _) post
  rw [ptsTo_vec32ToBytes_eq_slots16 uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)),
      show poly16ToBytes e = vec32ToBytes (PolyVec128 e) from rfl,
      ptsTo_vec32ToBytes_eq_slots16 eAddr dqE (PolyVec128 e)]
  have hx9_4e : rb4.x9 = (eAddr + BitVec.ofNat 64 (32 * 0)) + 0x10#64 :=
    hx9_4.trans (c3_x10.trans hx10_e)
  have hx13_4u : rb4.x13 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * 0) := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hx13_4.trans (c3_x12.trans hx12)
  refine reaches_frame
    (step_u_post_loop (dqE := dqE) hdot hi huAddr 16 (m := 0) (rb := rb4) (by decide) rfl
      hx0_4 hx9_4e hx13_4u
      (c4_x20.trans (c3_x20.trans hx20))
      (c4_x23.trans (c3_x23.trans hx23))
      (c4_x24.trans (c3_x24.trans hx24))
      hv11_4 hv16_4 hv17_4 hv23_4
      fun rb5 hp5 => ?_)
    (by invntt_frame)
  have ⟨c5_sp, c5_x1, c5_x8, c5_x10, c5_x11, c5_x12, c5_x14, c5_x15, c5_x16, c5_x17, c5_x18,
    c5_x19, c5_x20, c5_x21, c5_x22, c5_x23, c5_x24, c5_x25, _, c5_x28, c5_x29,
    c5_v0, c5_v11, _, _, c5_v23⟩ := hp5
  rw [show vec32SlotsFrom uAddr .full (PolyVec128 (invNttNormOut16 dot e)) (2 * 0) (2 * 16) =
        ptsTo uAddr .full (poly16ToBytes (invNttNormOut16 dot e)) from
        (ptsTo_vec32ToBytes_eq_slots16 uAddr .full _).symm,
      show vec32SlotsFrom eAddr dqE (PolyVec128 e) (2 * 0) (2 * 16) =
        ptsTo eAddr dqE (poly16ToBytes e) from
        (ptsTo_vec32ToBytes_eq_slots16 eAddr dqE _).symm]
  have hsp5 : rb5.sp = sp := c5_sp.trans (c4_sp.trans (c3_sp.trans hsp))
  have hx8_5 : rb5.x8 = sp + BitVec.ofNat 64 (0x5810 + 0x200 * i) :=
    c5_x8.trans (c4_x8.trans (c3_x8.trans hx8))
  have hx10_5 : rb5.x10 = sp + BitVec.ofNat 64 (0x5170 + 0x200 * i) :=
    c5_x10.trans (c4_x10.trans (c3_x10.trans hx10))
  have hx12_5 : rb5.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i) :=
    c5_x12.trans (c4_x12.trans (c3_x12.trans hx12))
  have hx19_5 : rb5.x19 = BitVec.ofNat 64 (0x600 * (i + 1)) :=
    c5_x19.trans (c4_x19.trans (c3_x19.trans hx19))
  have hx25_5 : rb5.x25 = 0x1800#64 :=
    c5_x25.trans (c4_x25.trans (c3_x25.trans hx25))
  have hx28_5 : rb5.x28 = aRowAddr :=
    c5_x28.trans (c4_x28.trans (c3_x28.trans hx28))
  refine reaches_frame
    (step_u_row_next (dqA0 := dqA0) hi hsp5 hsp_al hx8_5 hx10_5 hx12_5 hx19_5 hx25_5 hx28_5
      fun rb' gsp gx1 gx8 gx10 gx11 gx12 gx14 gx15 gx16 gx17 gx18 gx19 gx20 gx21 gx22 gx23 gx24 gx25 gx28 gx29 gv0 gv11 gv22 gv23 => ?_)
    (by invntt_frame)
  refine Reaches.mono_pre (by invntt_frame)
    (hcont rb' hout_b hout_r gsp
      (gx1.trans (c5_x1.trans (c4_x1.trans c3_x1)))
      gx8 gx10
      (gx11.trans (c5_x11.trans (c4_x11.trans c3_x11)))
      gx12
      (gx14.trans (c5_x14.trans (c4_x14.trans c3_x14)))
      (gx15.trans (c5_x15.trans (c4_x15.trans c3_x15)))
      (gx16.trans (c5_x16.trans (c4_x16.trans c3_x16)))
      (gx17.trans (c5_x17.trans (c4_x17.trans c3_x17)))
      (gx18.trans (c5_x18.trans (c4_x18.trans (c3_x18.trans hx18))))
      gx19
      (gx20.trans (c5_x20.trans (c4_x20.trans (c3_x20.trans hx20))))
      (gx21.trans (c5_x21.trans (c4_x21.trans (c3_x21.trans hx21))))
      (gx22.trans (c5_x22.trans (c4_x22.trans (c3_x22.trans hx22))))
      (gx23.trans (c5_x23.trans (c4_x23.trans (c3_x23.trans hx23))))
      (gx24.trans (c5_x24.trans (c4_x24.trans (c3_x24.trans hx24))))
      gx25 gx28
      (gx29.trans (c5_x29.trans (c4_x29.trans c3_x29)))
      (gv0.trans (c5_v0.trans (c4_v0.trans c3_v0)))
      (gv11.trans (c5_v11.trans hv11_4))
      gv22
      (gv23.trans (c5_v23.trans hv23_4)))

end RowIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt
