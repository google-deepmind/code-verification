/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step

/-!
# `encapsulate1_serialized` Phase 4 Assembly (`+0x5c4c .. +0x7744`) (`Encaps1InvNtt`)

Proves the 16-iteration `1441` scaling + `e1[i]` addition + Barrett loop (`+0x76a8 .. +0x7728`),
outer row advance (`+0x7728 .. +0x7744`), and full 3-row Phase 4 composition `step_ser_phase4`
(`+0x5c4c .. +0x7744`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt

open Arm64 (leBytes128)
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches Dfrac regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyInvNtt vecDotNtt neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1Placement Encaps1LoadedCtx dup_ctx_roData
  polySlots128 vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (
  zeroPoly16 ptsTo_zero_1536_eq_polySlots128 step_p4_setup
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProd (step_p4_dotprod_row)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  p4PostBytes ctx_p4Post invNttNormOut16 postInvNtt_vec_eq invNttNormOut16_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid (step_p4_invntt_l1_l2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (bind_regs2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37 (step_p4_invntt_37)

private theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

/-! ## 1. Post-`InvNTT` + `e1[i]` Loop (`+0x76a8 .. +0x7728`) & Outer Row Advance (`+0x7728 .. +0x7744`) -/

@[expose] def PostPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧
  rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x21 = rb.x21 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 ∧ rb'.x29 = rb.x29 ∧
  rb'.simd.v0 = rb.simd.v0 ∧ rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v16 = rb.simd.v16 ∧
  rb'.simd.v17 = rb.simd.v17 ∧ rb'.simd.v23 = rb.simd.v23

theorem PostPreserved.refl (rb : MachineRegs) : PostPreserved rb rb := by
  dsimp only [PostPreserved]; ((repeat refine ⟨rfl, ?_⟩); rfl)

theorem PostPreserved.trans {a b c : MachineRegs} (h1 : PostPreserved a b) (h2 : PostPreserved b c) :
    PostPreserved a c := by
  rcases h1 with ⟨s, x0, x1, x2, x4, x5, x8, x9, x11, x12, x13, x14, x16, x17, x18, x19, x21, x24, x26, x29, v0, v11, v16, v17, v23⟩
  rcases h2 with ⟨s', x0', x1', x2', x4', x5', x8', x9', x11', x12', x13', x14', x16', x17', x18', x19', x21', x24', x26', x29', v0', v11', v16', v17', v23'⟩
  exact ⟨s'.trans s, x0'.trans x0, x1'.trans x1, x2'.trans x2, x4'.trans x4, x5'.trans x5,
    x8'.trans x8, x9'.trans x9, x11'.trans x11, x12'.trans x12, x13'.trans x13, x14'.trans x14,
    x16'.trans x16, x17'.trans x17, x18'.trans x18, x19'.trans x19, x21'.trans x21,
    x24'.trans x24, x26'.trans x26, x29'.trans x29,
    v0'.trans v0, v11'.trans v11, v16'.trans v16, v17'.trans v17, v23'.trans v23⟩

private theorem post_x7_sub {m : Nat} (hm : m < 16) :
    BitVec.ofNat 64 (16 - m) - 1#64 = BitVec.ofNat 64 (16 - (m + 1)) := by bv_omega

private theorem post_b_ne_lt15 {m : Nat} (hm : m < 16) (hm15 : m ≠ 15) :
    (BitVec.ofNat 64 (16 - (m + 1)) != 0#64) = true := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
    m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

attribute [local irreducible] Encaps1LoadedCtx PolyVec128 neonInvNttMontgomery16 invNttNormOut16 zeroPoly16

private theorem step_p4_post_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uSlot eSlot : BitVec 64} {rb : MachineRegs}
    {dot e : Poly16} {dqE : Dfrac} {i m : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hdot : dot.size = 256) (hm : m < 16)
    (hx4 : rb.x4 = 0x5a1#64) (hx5 : rb.x5 = 0xd8a1#64)
    (hx7 : rb.x7 = BitVec.ofNat 64 (16 - m))
    (hx10 : rb.x10 = eSlot + 0x10#64)
    (hx15 : rb.x15 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m))
    (hx19 : rb.x19 = sp + 0x8b0#64)
    (huSlot : (sp + 0x8b0#64) + BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) = uSlot + 0x10#64)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hcont : ∀ rb1 : MachineRegs, PostPreserved rb rb1 →
      rb1.x7 = BitVec.ofNat 64 (16 - (m + 1)) →
      rb1.x10 = eSlot + 0x30#64 →
      rb1.x15 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * (m + 1)) →
      let k0 : Fin 32 := ⟨2 * m, by omega⟩
      let k1 : Fin 32 := ⟨2 * m + 1, by omega⟩
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if m = 15 then 0x7728#64 else 0x76a8#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo uSlot .full (leBytes128 (PolyVec128 (invNttNormOut16 dot e) k0)) ∗
          ptsTo (uSlot + 16#64) .full (leBytes128 (PolyVec128 (invNttNormOut16 dot e) k1)) ∗
          ptsTo eSlot dqE (leBytes128 (PolyVec128 e k0)) ∗
          ptsTo (eSlot + 16#64) dqE (leBytes128 (PolyVec128 e k1)) ∗ R) post) :
    let k0 : Fin 32 := ⟨2 * m, by omega⟩
    let k1 : Fin 32 := ⟨2 * m + 1, by omega⟩
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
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
  sponge_with_sub (ctx_p4Post pl)
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx4 hx5 hx7 hx10 hx15 hx19 hv11 hv16 hv17 hv23
  subst hx4 hx5 hx7 hx10 hx15 hx19 hv11 hv16 hv17 hv23
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id from rfl]
  generalize hx7_def : BitVec.ofNat 64 (16 - m) = x7v
  generalize hx15_def : BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) = x15v at huSlot ⊢
  invntt_chunk_steps (latch := false) to 0x04
  change Add.add _ _ = _ at huSlot
  rw [huSlot]
  invntt_chunk_steps (latch := false) to 0x7c
  have hzr4 : ∀ r : MachineRegs, r.readReg64 (Arm64.Reg.fromZRBits 4#5) = r.x4 := fun _ => rfl
  have hzr5 : ∀ r : MachineRegs, r.readReg64 (Arm64.Reg.fromZRBits 5#5) = r.x5 := fun _ => rfl
  simp only [hzr4, hzr5]
  invntt_fold
  rw [postInvNtt_vec_eq hdot k0, postInvNtt_vec_eq hdot k1, BitVec.add_zero uSlot, BitVec.add_zero eSlot]
  have hx7_sub := post_x7_sub hm
  have hx10_add : (eSlot + 0x10#64) + 0x20#64 = eSlot + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have hx15_add : BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) + 0x20#64 =
      BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * (m + 1)) := by bv_omega
  sym_branch hbr <;> subst hx7_def hx15_def
  · by_cases hm15 : m = 15
    · subst hm15; exfalso; exact absurd hbr (by decide)
    · simp only [hm15, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id + 0#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64) + 0#64 = _; rw [BitVec.add_zero]]
      refine (fun {r R} (h : ∀ rb1, rb1 = r → Reaches onExit _ (regsOwn rb1 ∗ R) post) => h r rfl) fun rb1 hrb1 => ?_
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact PostPreserved.refl _)
          (by subst hrb1; exact hx7_sub) (by subst hrb1; exact hx10_add) (by subst hrb1; exact hx15_add))
  · by_cases hm15 : m = 15
    · subst hm15; simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id + 0x80#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x7728#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64) + 0x80#64 = _; rw [BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb1, rb1 = r → Reaches onExit _ (regsOwn rb1 ∗ R) post) => h r rfl) fun rb1 hrb1 => ?_
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb1 (by subst hrb1; exact PostPreserved.refl _)
          (by subst hrb1; exact hx7_sub) (by subst hrb1; exact hx10_add) (by subst hrb1; exact hx15_add))
    · exfalso
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
        m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)

private theorem vecSlotsFrom_pair (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (m rem : Nat) (hm : m < 16) :
    vecSlotsFrom base dq vecs (32 * m) (2 * m) (2 * (rem + 1)) =
      ptsTo (base + BitVec.ofNat 64 (32 * m)) dq (leBytes128 (vecs ⟨2 * m, by omega⟩)) ∗
      ptsTo ((base + BitVec.ofNat 64 (32 * m)) + 16#64) dq (leBytes128 (vecs ⟨2 * m + 1, by omega⟩)) ∗
      vecSlotsFrom base dq vecs (32 * (m + 1)) (2 * (m + 1)) (2 * rem) := by
  have hmul2 : 2 * (rem + 1) = (2 * rem + 1) + 1 := by omega
  have hmod0 : (⟨(2 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  have hmod1 : (⟨(2 * m + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * m + 1, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  have h16 : base + BitVec.ofNat 64 (32 * m + 16) = (base + BitVec.ofNat 64 (32 * m)) + 16#64 := by bv_omega
  rw [hmul2]; dsimp only [vecSlotsFrom]
  rw [hmod0, hmod1, h16, show 32 * m + 16 + 16 = 32 * (m + 1) by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private theorem vecSlotsFrom_zero (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (off k : Nat) : vecSlotsFrom base dq vecs off k 0 = AtomSep.emp := rfl

section PostLoopIrred

attribute [local irreducible] leBytes128 vecSlotsFrom

private theorem step_p4_post_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr eAddr : BitVec 64} {dot e : Poly16} {dqE : Dfrac} {i : Nat}
    (hdot : dot.size = 256) (huAddr : uAddr = sp + BitVec.ofNat 64 (0x8b0 + 0x200 * i)) :
    ∀ (rem : Nat) {m : Nat} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      rem > 0 → m + rem = 16 →
      rb.x4 = 0x5a1#64 → rb.x5 = 0xd8a1#64 →
      rb.x7 = BitVec.ofNat 64 (16 - m) →
      rb.x10 = (eAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 →
      rb.x15 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) →
      rb.x19 = sp + 0x8b0#64 →
      rb.simd.v11 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 0xd01#16 →
      rb.simd.v17 = dup8x16 20159#16 → rb.simd.v23 = dup8x16 0xf2ff#16 →
      (∀ rb' : MachineRegs, PostPreserved rb rb' →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7728#64)
          (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
            vecSlotsFrom uAddr .full (PolyVec128 (invNttNormOut16 dot e)) (32 * m) (2 * m) (2 * rem) ∗
            vecSlotsFrom eAddr dqE (PolyVec128 e) (32 * m) (2 * m) (2 * rem) ∗ R) post) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
          vecSlotsFrom uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) (32 * m) (2 * m) (2 * rem) ∗
          vecSlotsFrom eAddr dqE (PolyVec128 e) (32 * m) (2 * m) (2 * rem) ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hgt; omega
  | succ rem' ih =>
    intro m rb R post _ hm hx4 hx5 hx7 hx10 hx15 hx19 hv11 hv16 hv17 hv23 hcont
    have hm16 : m < 16 := by omega
    have huSlot : (sp + 0x8b0#64) + BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * m) =
        (uAddr + BitVec.ofNat 64 (32 * m)) + 0x10#64 := by
      subst huAddr; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [vecSlotsFrom_pair uAddr .full _ m rem' hm16, vecSlotsFrom_pair eAddr dqE _ m rem' hm16]
    refine reaches_of_entails
      (step_p4_post_body (sp := sp) (uSlot := uAddr + BitVec.ofNat 64 (32 * m))
        (eSlot := eAddr + BitVec.ofNat 64 (32 * m)) (e := e) (dqE := dqE) (i := i) (m := m)
        (R := vecSlotsFrom uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) (32 * (m + 1)) (2 * (m + 1)) (2 * rem') ∗
              vecSlotsFrom eAddr dqE (PolyVec128 e) (32 * (m + 1)) (2 * (m + 1)) (2 * rem') ∗ R)
        hdot hm16 hx4 hx5 hx7 hx10 hx15 hx19 huSlot hv11 hv16 hv17 hv23
        (fun rb1 hp1 hx7_1 hx10_1 hx15_1 => ?_)) (by invntt_frame)
    by_cases hrem0 : rem' = 0
    · subst hrem0
      have hm15 : m = 15 := by omega
      subst hm15; simp only [↓reduceIte, Nat.mul_zero, vecSlotsFrom_zero, AtomSep.emp_sepConj]
      refine Reaches.mono_pre ?_ (hcont rb1 hp1)
      rw [vecSlotsFrom_pair uAddr .full _ 15 0 (by decide), vecSlotsFrom_pair eAddr dqE _ 15 0 (by decide)]
      simp only [Nat.mul_zero, vecSlotsFrom_zero, AtomSep.sepConj_emp]
      invntt_frame
    · have hm15 : m ≠ 15 := by omega
      simp only [hm15, ↓reduceIte]
      have hx10_next : rb1.x10 = (eAddr + BitVec.ofNat 64 (32 * (m + 1))) + 0x10#64 := by
        rw [hx10_1, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 32 + 0x10#64 from rfl,
            ← BitVec.add_assoc, BitVec.add_assoc eAddr, ← BitVec.ofNat_add,
            show 32 * m + 32 = 32 * (m + 1) by omega]
      refine reaches_of_entails
        (ih (m := m + 1) (rb := rb1)
          (R := ptsTo (uAddr + BitVec.ofNat 64 (32 * m)) .full (leBytes128 (PolyVec128 (invNttNormOut16 dot e) ⟨2 * m, by omega⟩)) ∗
                ptsTo ((uAddr + BitVec.ofNat 64 (32 * m)) + 16#64) .full (leBytes128 (PolyVec128 (invNttNormOut16 dot e) ⟨2 * m + 1, by omega⟩)) ∗
                ptsTo (eAddr + BitVec.ofNat 64 (32 * m)) dqE (leBytes128 (PolyVec128 e ⟨2 * m, by omega⟩)) ∗
                ptsTo ((eAddr + BitVec.ofNat 64 (32 * m)) + 16#64) dqE (leBytes128 (PolyVec128 e ⟨2 * m + 1, by omega⟩)) ∗ R)
          (by omega) (by omega)
          (hp1.2.2.2.2.1.trans hx4) (hp1.2.2.2.2.2.1.trans hx5) hx7_1 hx10_next hx15_1
          (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx19)
          (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv11)
          (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv16)
          (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hv17)
          (hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hv23)
          (fun rb' hp2 => ?_)) (by invntt_frame)
      refine Reaches.mono_pre ?_ (hcont rb' (hp1.trans hp2))
      rw [vecSlotsFrom_pair uAddr .full _ m rem' hm16, vecSlotsFrom_pair eAddr dqE _ m rem' hm16]
      invntt_frame

end PostLoopIrred

private theorem step_p4_row_next {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp a0Addr : BitVec 64} {rb : MachineRegs}
    {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3)
    (hx8 : rb.x8 = BitVec.ofNat 64 (0x600 * (i + 1)))
    (hx9 : rb.x9 = sp + BitVec.ofNat 64 (0x8c0 + 0x200 * i))
    (hx11 : rb.x11 = sp + BitVec.ofNat 64 (0x36d0 + 0x200 * i))
    (hx12 : rb.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i))
    (hx21 : rb.x21 = a0Addr)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x0 = rb.x0 → rb'.x1 = rb.x1 → rb'.x2 = rb.x2 →
      rb'.x4 = rb.x4 → rb'.x5 = rb.x5 →
      rb'.x8 = BitVec.ofNat 64 (0x600 * (i + 1)) →
      rb'.x9 = sp + BitVec.ofNat 64 (0x8c0 + 0x200 * (i + 1)) →
      rb'.x11 = sp + BitVec.ofNat 64 (0x36d0 + 0x200 * (i + 1)) →
      rb'.x12 = BitVec.ofNat 64 (0x10 + 0x200 * (i + 1)) →
      rb'.x13 = rb.x13 → rb'.x14 = rb.x14 → rb'.x16 = rb.x16 → rb'.x17 = rb.x17 →
      rb'.x18 = rb.x18 → rb'.x19 = rb.x19 → rb'.x21 = a0Addr + 0x600#64 →
      rb'.x24 = rb.x24 → rb'.x26 = rb.x26 → rb'.x29 = rb.x29 →
      rb'.simd.v0 = rb.simd.v0 → rb'.simd.v11 = rb.simd.v11 → rb'.simd.v23 = rb.simd.v23 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if i = 2 then 0x7744#64 else 0x5cb0#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7728#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  sponge_with_sub (ctx_p4Post pl)
  cases rb; rename_i simd_i; cases simd_i
  dsimp only at hx8 hx9 hx11 hx12 hx21
  subst hx8 hx9 hx11 hx12; cases hx21.symm
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x7728#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id + 0x80#64 by
      change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64) + 0x80#64; rw [BitVec.add_assoc]; rfl]
  generalize hx8_def : BitVec.ofNat 64 (0x600 * (i + 1)) = x8v
  generalize hx9_def : BitVec.ofNat 64 (0x8c0 + 0x200 * i) = off9
  generalize hx11_def : BitVec.ofNat 64 (0x36d0 + 0x200 * i) = off11
  generalize hx12_def : BitVec.ofNat 64 (0x10 + 0x200 * i) = x12v
  invntt_chunk_steps (latch := false) to 0x98
  have hx9_add : (sp + BitVec.ofNat 64 (0x8c0 + 0x200 * i)) + 0x200#64 =
      sp + BitVec.ofNat 64 (0x8c0 + 0x200 * (i + 1)) := by bv_omega
  have hx11_add : (sp + BitVec.ofNat 64 (0x36d0 + 0x200 * i)) + 0x200#64 =
      sp + BitVec.ofNat 64 (0x36d0 + 0x200 * (i + 1)) := by bv_omega
  have hx12_add : BitVec.ofNat 64 (0x10 + 0x200 * i) + 0x200#64 =
      BitVec.ofNat 64 (0x10 + 0x200 * (i + 1)) := by bv_omega
  sym_branch hbr <;> subst hx8_def hx9_def hx11_def hx12_def
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id - 0x19f8#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64) - 0x19f8#64 = _
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; exact hx9_add)
          (by subst hrb'; exact hx11_add) (by subst hrb'; exact hx12_add) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id - 0x19f8#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64) - 0x19f8#64 = _
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; exact hx9_add)
          (by subst hrb'; exact hx11_add) (by subst hrb'; exact hx12_add) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
    · exfalso; exact absurd hbr (by decide)
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exfalso; exact absurd hbr (by decide)
    · exfalso; exact absurd hbr (by decide)
    · simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)).atomAddr (subAtom 14 p4PostBytes).id + 0x9c#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x7744#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64) + 0x9c#64 = _; rw [BitVec.add_assoc]; rfl]
      refine (fun {r R} (h : ∀ rb', rb' = r → Reaches onExit _ (regsOwn rb' ∗ R) post) => h r rfl) fun rb' hrb' => ?_
      exact Reaches.mono_pre (by invntt_frame)
        (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; exact hx9_add)
          (by subst hrb'; exact hx11_add) (by subst hrb'; exact hx12_add) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))

/-! ## 2. Full Row (`+0x5cb0 -> +0x5cb0 / +0x7744`) & Phase 4 Assembly (`+0x5c4c .. +0x7744`) -/

private theorem polySlots128_eq_vecSlots16 (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    polySlots128 base dq vecs = vecSlotsFrom base dq vecs (32 * 0) (2 * 0) (2 * 16) := rfl

section FullRowIrred

attribute [local irreducible] leBytes128 polySlots128 vecSlotsFrom

private theorem step_p4_full_row {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr eAddr a0Addr a1Addr a2Addr : BitVec 64} {rb : MachineRegs}
    {a0 a1 a2 r0 r1 r2 e : Poly16} {aRow rHat : Array Poly} {fe : Poly} {dqE : Dfrac}
    {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hi : i < 3) (hsp_al : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp)
    (hrb_x0 : rb.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id)) (hrb_x1 : rb.x1 = 0x4ebf#64)
    (hrb_x2 : rb.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id))
    (hrb_x4 : rb.x4 = 0x5a1#64) (hrb_x5 : rb.x5 = 0xd8a1#64)
    (hrb_x8 : rb.x8 = BitVec.ofNat 64 (0x600 * i)) (hrb_x9 : rb.x9 = sp + BitVec.ofNat 64 (0x8c0 + 0x200 * i))
    (hrb_x11 : rb.x11 = sp + BitVec.ofNat 64 (0x36d0 + 0x200 * i))
    (hrb_x12 : rb.x12 = BitVec.ofNat 64 (0x10 + 0x200 * i))
    (hrb_x13 : rb.x13 = BitVec.ofNat 64 i) (hrb_x14 : rb.x14 = sp + 0x30c0#64)
    (hrb_x16 : rb.x16 = 0xf301#64) (hrb_x17 : rb.x17 = 0xd01#64)
    (hrb_x18 : rb.x18 = sp + 0x10d0#64) (hrb_x19 : rb.x19 = sp + 0x8b0#64)
    (hrb_x21 : rb.x21 = a0Addr) (hrb_x24 : rb.x24 = pl.atomAddr zetaAtom.id + 134#64)
    (hrb_x26 : rb.x26 = pl.atomAddr zetaAtom.id) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hrb_v0 : rb.simd.v0 = 0#128) (hrb_v11 : rb.simd.v11 = dup8x16 1024#16)
    (hrb_v23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (huAddr_eq : uAddr = sp + BitVec.ofNat 64 (0x8b0 + 0x200 * i))
    (heAddr_eq : eAddr = sp + BitVec.ofNat 64 (0x36c0 + 0x200 * i))
    (ha1Addr : a0Addr + 0x200#64 = a1Addr) (ha2Addr : a1Addr + 0x200#64 = a2Addr)
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1) (ha2_b : PolyBounded16 4095 a2)
    (hr0_b : PolyBounded16 1664 r0) (hr1_b : PolyBounded16 1664 r1) (hr2_b : PolyBounded16 1664 r2)
    (he_b : PolyBounded16 2 e)
    (ha0_r : PolyRepresents a0 (aRow.getD 0 zeroPoly)) (ha1_r : PolyRepresents a1 (aRow.getD 1 zeroPoly))
    (ha2_r : PolyRepresents a2 (aRow.getD 2 zeroPoly)) (hr0_r : PolyRepresents r0 (rHat.getD 0 zeroPoly))
    (hr1_r : PolyRepresents r1 (rHat.getD 1 zeroPoly)) (hr2_r : PolyRepresents r2 (rHat.getD 2 zeroPoly))
    (he_r : PolyRepresents e fe)
    (hcont : ∀ (rb' : MachineRegs) (uOut : Poly16),
      PolyBounded16 1664 uOut →
      PolyRepresents uOut (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe) →
      rb'.sp = sp → rb'.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id) →
      rb'.x1 = 0x4ebf#64 → rb'.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id) →
      rb'.x4 = 0x5a1#64 → rb'.x5 = 0xd8a1#64 →
      rb'.x8 = BitVec.ofNat 64 (0x600 * (i + 1)) →
      rb'.x9 = sp + BitVec.ofNat 64 (0x8c0 + 0x200 * (i + 1)) →
      rb'.x11 = sp + BitVec.ofNat 64 (0x36d0 + 0x200 * (i + 1)) →
      rb'.x12 = BitVec.ofNat 64 (0x10 + 0x200 * (i + 1)) →
      rb'.x13 = BitVec.ofNat 64 (i + 1) → rb'.x14 = sp + 0x30c0#64 →
      rb'.x16 = 0xf301#64 → rb'.x17 = 0xd01#64 → rb'.x18 = sp + 0x10d0#64 → rb'.x19 = sp + 0x8b0#64 →
      rb'.x21 = a0Addr + 0x600#64 → rb'.x24 = pl.atomAddr zetaAtom.id + 134#64 →
      rb'.x26 = pl.atomAddr zetaAtom.id → rb'.x29 = sp + 0x4240#64 →
      rb'.simd.v0 = 0#128 → rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if i = 2 then 0x7744#64 else 0x5cb0#64))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
          polySlots128 uAddr .full (PolyVec128 uOut) ∗
          polySlots128 eAddr dqE (PolyVec128 e) ∗
          polySlots128 a0Addr .full (PolyVec128 a0) ∗ polySlots128 a1Addr .full (PolyVec128 a1) ∗
          polySlots128 a2Addr .full (PolyVec128 a2) ∗ polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
          polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
          polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
        polySlots128 uAddr .full (PolyVec128 zeroPoly16) ∗
        polySlots128 eAddr dqE (PolyVec128 e) ∗
        polySlots128 a0Addr .full (PolyVec128 a0) ∗ polySlots128 a1Addr .full (PolyVec128 a1) ∗
        polySlots128 a2Addr .full (PolyVec128 a2) ∗ polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗ R) post := by
  have hu_shl : (sp + 0x8b0#64) + (BitVec.ofNat 64 i <<< 9) = uAddr := by
    subst huAddr_eq; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      (rw [BitVec.add_assoc]; rfl)
  have hx9_u : sp + BitVec.ofNat 64 (0x8c0 + 0x200 * i) = uAddr + 0x10#64 := by
    subst huAddr_eq; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine reaches_of_entails
    (step_p4_dotprod_row hpl hi hsp_al hrb_sp hrb_x0 hrb_x1 hrb_x2 hrb_x4 hrb_x5 hrb_x8 hrb_x9
      hrb_x11 hrb_x12 hrb_x13 hrb_x14 hrb_x16 hrb_x17 hrb_x18 hrb_x19 hrb_x21 hrb_x24 hrb_x26 hrb_x29
      hrb_v0 hrb_v11 hrb_v23 hu_shl ha1Addr ha2Addr ha0_b ha1_b ha2_b hr0_b hr1_b hr2_b
      ha0_r ha1_r ha2_r hr0_r hr1_r hr2_r
      (fun rb1 dot hdot_b hdot_r hs1 hx0_1 hx1_1 hx2_1 hx4_1 hx5_1 hx7_1 hx8_1 hx9_1 hx11_1 hx12_1
        hx13_1 hx14_1 hx16_1 hx17_1 hx18_1 hx19_1 hx21_1 hx24_1 hx26_1 hx29_1 hv0_1 hv11_1 hv16_1 hv18_1 hv23_1 => ?_))
    (by invntt_frame)
  refine reaches_of_entails
    (step_p4_invntt_l1_l2 hdot_b.1 hx0_1 hx1_1 hx2_1 (hx9_1.trans hx9_u) hx26_1 hv11_1 hv16_1 hv18_1 hv23_1
      (fun rb2 hpr2 hv17_2 => ?_)) (by invntt_frame)
  rcases hpr2 with ⟨hs2, hx0_2, hx1_2, hx2_2, hx4_2, hx5_2, hx7_2, hx8_2, hx9_2, hx11_2, hx12_2,
    hx13_2, hx14_2, hx16_2, hx17_2, hx18_2, hx19_2, hx21_2, hx24_2, hx26_2, hx29_2, hv0_2, hv11_2, hv16_2, _, _⟩
  refine reaches_of_entails
    (step_p4_invntt_37 (hs2.trans hs1) hsp_al (hx7_2.trans hx7_1)
      (hv11_2.trans hv11_1) (hv16_2.trans hv16_1) hv17_2 hdot_b.1 rfl
      (fun rb3 hpr3 hx7_3 hx10_3 hx15_3 hv11_3 hv16_3 hv17_3 hv23_3 => ?_)) (by invntt_frame)
  rcases hpr3 with ⟨hs3, hx4_3, hx5_3, hx8_3, hx9_3, hx11_3, hx12_3, hx13_3, hx14_3, hx16_3, hx17_3,
    hx18_3, hx19_3, hx21_3, hx24_3, hx26_3, hx29_3, hx0_3, hx1_3, hx2_3, hv0_3⟩
  have hx10_init : rb3.x10 = (eAddr + BitVec.ofNat 64 (32 * 0)) + 0x10#64 := by
    rw [hx10_3, hx11_2, hx11_1, heAddr_eq]; dsimp only [Nat.mul_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hx15_init : rb3.x15 = BitVec.ofNat 64 (0x10 + 0x200 * i + 32 * 0) := by
    rw [hx15_3, hx12_2, hx12_1]; dsimp only [Nat.mul_zero, Nat.add_zero]
  rw [polySlots128_eq_vecSlots16 uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)),
      polySlots128_eq_vecSlots16 eAddr dqE (PolyVec128 e)]
  refine reaches_of_entails
    (step_p4_post_loop (sp := sp) (uAddr := uAddr) (eAddr := eAddr) (dot := dot) (e := e) (dqE := dqE) (i := i)
      hdot_b.1 huAddr_eq 16 (m := 0) (by decide) rfl
      (hx4_3.trans (hx4_2.trans hx4_1)) (hx5_3.trans (hx5_2.trans hx5_1)) hx7_3
      hx10_init hx15_init (hx19_3.trans (hx19_2.trans hx19_1))
      hv11_3 hv16_3 hv17_3 hv23_3 (fun rb4 hpr4 => ?_)) (by invntt_frame)
  rcases hpr4 with ⟨hs4, hx0_4, hx1_4, hx2_4, hx4_4, hx5_4, hx8_4, hx9_4, hx11_4, hx12_4, hx13_4,
    hx14_4, hx16_4, hx17_4, hx18_4, hx19_4, hx21_4, hx24_4, hx26_4, hx29_4, hv0_4, hv11_4, _, _, hv23_4⟩
  refine reaches_of_entails
    (step_p4_row_next (sp := sp) (a0Addr := a0Addr) (i := i)
      hi (hx8_4.trans (hx8_3.trans (hx8_2.trans hx8_1)))
      (hx9_4.trans (hx9_3.trans (hx9_2.trans hx9_1)))
      (hx11_4.trans (hx11_3.trans (hx11_2.trans hx11_1)))
      (hx12_4.trans (hx12_3.trans (hx12_2.trans hx12_1)))
      (hx21_4.trans (hx21_3.trans (hx21_2.trans hx21_1)))
      (fun rb5 hs5 hx0_5 hx1_5 hx2_5 hx4_5 hx5_5 hx8_5 hx9_5 hx11_5 hx12_5 hx13_5 hx14_5
        hx16_5 hx17_5 hx18_5 hx19_5 hx21_5 hx24_5 hx26_5 hx29_5 hv0_5 hv11_5 hv23_5 => ?_)) (by invntt_frame)
  obtain ⟨hu_b, hu_r⟩ := invNttNormOut16_spec hdot_b hdot_r he_b he_r
  rw [← polySlots128_eq_vecSlots16 uAddr .full (PolyVec128 (invNttNormOut16 dot e)),
      ← polySlots128_eq_vecSlots16 eAddr dqE (PolyVec128 e)]
  exact Reaches.mono_pre (by invntt_frame)
    (hcont rb5 (invNttNormOut16 dot e) hu_b hu_r
      (hs5.trans (hs4.trans (hs3.trans (hs2.trans hs1))))
      (hx0_5.trans (hx0_4.trans (hx0_3.trans (hx0_2.trans hx0_1))))
      (hx1_5.trans (hx1_4.trans (hx1_3.trans (hx1_2.trans hx1_1))))
      (hx2_5.trans (hx2_4.trans (hx2_3.trans (hx2_2.trans hx2_1))))
      (hx4_5.trans (hx4_4.trans (hx4_3.trans (hx4_2.trans hx4_1))))
      (hx5_5.trans (hx5_4.trans (hx5_3.trans (hx5_2.trans hx5_1))))
      hx8_5 hx9_5 hx11_5 hx12_5
      (hx13_5.trans (hx13_4.trans (hx13_3.trans (hx13_2.trans hx13_1))))
      (hx14_5.trans (hx14_4.trans (hx14_3.trans (hx14_2.trans hx14_1))))
      (hx16_5.trans (hx16_4.trans (hx16_3.trans (hx16_2.trans hx16_1))))
      (hx17_5.trans (hx17_4.trans (hx17_3.trans (hx17_2.trans hx17_1))))
      (hx18_5.trans (hx18_4.trans (hx18_3.trans (hx18_2.trans hx18_1))))
      (hx19_5.trans (hx19_4.trans (hx19_3.trans (hx19_2.trans hx19_1))))
      hx21_5
      (hx24_5.trans (hx24_4.trans (hx24_3.trans (hx24_2.trans hx24_1))))
      (hx26_5.trans (hx26_4.trans (hx26_3.trans (hx26_2.trans hx26_1))))
      (hx29_5.trans (hx29_4.trans (hx29_3.trans (hx29_2.trans hx29_1))))
      (hv0_5.trans (hv0_4.trans (hv0_3.trans (hv0_2.trans hv0_1))))
      (hv11_5.trans (hv11_4.trans hv11_3))
      (hv23_5.trans (hv23_4.trans hv23_3)))

end FullRowIrred

attribute [local irreducible] polySlots128

/-- Combined Phase 4 (`+0x5c4c .. +0x7744`): computes `u[0..2] = InvNTT(A^T ∘ rHat) + e1` across all
3 rows, producing `PolyBounded16 1664` outputs matching `mlkem768Encaps1With`'s `uVec`. -/
theorem step_ser_phase4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp : BitVec 64} {rb : MachineRegs}
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 r0 r1 r2 e1_0 e1_1 e1_2 : Poly16}
    {aTrans : Array (Array Poly)} {rHat e1 : Array Poly} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hsp_al : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x19 : rb.x19 = sp + 0x8b0#64)
    (hrb_x26 : rb.x26 = pl.atomAddr zetaAtom.id) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hb_a : PolyBounded16 4095 a00 ∧ PolyBounded16 4095 a01 ∧ PolyBounded16 4095 a02 ∧
            PolyBounded16 4095 a10 ∧ PolyBounded16 4095 a11 ∧ PolyBounded16 4095 a12 ∧
            PolyBounded16 4095 a20 ∧ PolyBounded16 4095 a21 ∧ PolyBounded16 4095 a22)
    (hb_r : PolyBounded16 1664 r0 ∧ PolyBounded16 1664 r1 ∧ PolyBounded16 1664 r2)
    (hb_e1 : PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2)
    (hr_a0 : PolyRepresents a00 ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
             PolyRepresents a01 ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
             PolyRepresents a02 ((aTrans.getD 0 #[]).getD 2 zeroPoly))
    (hr_a1 : PolyRepresents a10 ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
             PolyRepresents a11 ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
             PolyRepresents a12 ((aTrans.getD 1 #[]).getD 2 zeroPoly))
    (hr_a2 : PolyRepresents a20 ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
             PolyRepresents a21 ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
             PolyRepresents a22 ((aTrans.getD 2 #[]).getD 2 zeroPoly))
    (hr_r : PolyRepresents r0 (rHat.getD 0 zeroPoly) ∧
            PolyRepresents r1 (rHat.getD 1 zeroPoly) ∧
            PolyRepresents r2 (rHat.getD 2 zeroPoly))
    (hr_e1 : PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧
             PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧
             PolyRepresents e1_2 (e1.getD 2 zeroPoly))
    (hcont : ∀ (rb' : MachineRegs) (u0 u1 u2 : Poly16),
      let uVec : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i #[]) rHat)) (e1.getD i zeroPoly)
      rb'.sp = sp → rb'.x29 = sp + 0x4240#64 →
      (PolyBounded16 1664 u0 ∧ PolyBounded16 1664 u1 ∧ PolyBounded16 1664 u2) →
      (PolyRepresents u0 (uVec.getD 0 zeroPoly) ∧
       PolyRepresents u1 (uVec.getD 1 zeroPoly) ∧
       PolyRepresents u2 (uVec.getD 2 zeroPoly)) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7744#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗ ptsToUninit (sp + 0x10d0#64) 512 ∗
          polySlots128 (sp + 0x8b0#64) .full (PolyVec128 u0) ∗
          polySlots128 (sp + 0xab0#64) .full (PolyVec128 u1) ∗
          polySlots128 (sp + 0xcb0#64) .full (PolyVec128 u2) ∗
          polySlots128 (sp + 0x1ad0#64) .full (PolyVec128 a00) ∗
          polySlots128 (sp + 0x1cd0#64) .full (PolyVec128 a01) ∗
          polySlots128 (sp + 0x1ed0#64) .full (PolyVec128 a02) ∗
          polySlots128 (sp + 0x20d0#64) .full (PolyVec128 a10) ∗
          polySlots128 (sp + 0x22d0#64) .full (PolyVec128 a11) ∗
          polySlots128 (sp + 0x24d0#64) .full (PolyVec128 a12) ∗
          polySlots128 (sp + 0x26d0#64) .full (PolyVec128 a20) ∗
          polySlots128 (sp + 0x28d0#64) .full (PolyVec128 a21) ∗
          polySlots128 (sp + 0x2ad0#64) .full (PolyVec128 a22) ∗
          polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
          polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
          polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗
          polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗
        ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
        ptsToUninit (sp + 0x10d0#64) 512 ∗
        polySlots128 (sp + 0x1ad0#64) .full (PolyVec128 a00) ∗
        polySlots128 (sp + 0x1cd0#64) .full (PolyVec128 a01) ∗
        polySlots128 (sp + 0x1ed0#64) .full (PolyVec128 a02) ∗
        polySlots128 (sp + 0x20d0#64) .full (PolyVec128 a10) ∗
        polySlots128 (sp + 0x22d0#64) .full (PolyVec128 a11) ∗
        polySlots128 (sp + 0x24d0#64) .full (PolyVec128 a12) ∗
        polySlots128 (sp + 0x26d0#64) .full (PolyVec128 a20) ∗
        polySlots128 (sp + 0x28d0#64) .full (PolyVec128 a21) ∗
        polySlots128 (sp + 0x2ad0#64) .full (PolyVec128 a22) ∗
        polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
        polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
        polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗
        polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗
        polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
        polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗ R) post := by
  rw [ptsTo_zero_1536_eq_polySlots128 (sp + 0x8b0#64),
      show (sp + 0x8b0#64) + 0x200#64 = sp + 0xab0#64 by bv_omega,
      show (sp + 0x8b0#64) + 0x400#64 = sp + 0xcb0#64 by bv_omega]
  refine step_p4_setup hrb_sp hrb_x19 hrb_x26 hrb_x29
    (fun rb0 hs0 hx0_0 hx1_0 hx2_0 hx4_0 hx5_0 hx8_0 hx9_0 hx11_0 hx12_0 hx13_0 hx14_0
      hx16_0 hx17_0 hx18_0 hx19_0 hx21_0 hx24_0 hx26_0 hx29_0 hv0_0 hv11_0 hv23_0 => ?_)
  refine reaches_of_entails
    (step_p4_full_row (uAddr := sp + 0x8b0#64) (eAddr := sp + 0x36c0#64)
      (a0Addr := sp + 0x1ad0#64) (a1Addr := sp + 0x1cd0#64) (a2Addr := sp + 0x1ed0#64)
      (i := 0) (dqE := .full) hpl (by decide) hsp_al hs0 hx0_0 hx1_0 hx2_0 hx4_0 hx5_0
      hx8_0 hx9_0 hx11_0 hx12_0 hx13_0 hx14_0 hx16_0 hx17_0 hx18_0 hx19_0 hx21_0 hx24_0 hx26_0 hx29_0
      hv0_0 hv11_0 hv23_0 rfl rfl (by bv_omega) (by bv_omega)
      hb_a.1 hb_a.2.1 hb_a.2.2.1 hb_r.1 hb_r.2.1 hb_r.2.2 hb_e1.1
      hr_a0.1 hr_a0.2.1 hr_a0.2.2 hr_r.1 hr_r.2.1 hr_r.2.2 hr_e1.1
      (fun rb1 u0 hu0_b hu0_r hs1 hx0_1 hx1_1 hx2_1 hx4_1 hx5_1 hx8_1 hx9_1 hx11_1 hx12_1 hx13_1 hx14_1
        hx16_1 hx17_1 hx18_1 hx19_1 hx21_1 hx24_1 hx26_1 hx29_1 hv0_1 hv11_1 hv23_1 => ?_))
    (by invntt_frame)
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  have hx21_1' : rb1.x21 = sp + 0x20d0#64 := hx21_1.trans (by bv_omega)
  refine reaches_of_entails
    (step_p4_full_row (uAddr := sp + 0xab0#64) (eAddr := sp + 0x38c0#64)
      (a0Addr := sp + 0x20d0#64) (a1Addr := sp + 0x22d0#64) (a2Addr := sp + 0x24d0#64)
      (i := 1) (dqE := .full) hpl (by decide) hsp_al hs1 hx0_1 hx1_1 hx2_1 hx4_1 hx5_1
      hx8_1 hx9_1 hx11_1 hx12_1 hx13_1 hx14_1 hx16_1 hx17_1 hx18_1 hx19_1 hx21_1' hx24_1 hx26_1 hx29_1
      hv0_1 hv11_1 hv23_1 (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
      hb_a.2.2.2.1 hb_a.2.2.2.2.1 hb_a.2.2.2.2.2.1 hb_r.1 hb_r.2.1 hb_r.2.2 hb_e1.2.1
      hr_a1.1 hr_a1.2.1 hr_a1.2.2 hr_r.1 hr_r.2.1 hr_r.2.2 hr_e1.2.1
      (fun rb2 u1 hu1_b hu1_r hs2 hx0_2 hx1_2 hx2_2 hx4_2 hx5_2 hx8_2 hx9_2 hx11_2 hx12_2 hx13_2 hx14_2
        hx16_2 hx17_2 hx18_2 hx19_2 hx21_2 hx24_2 hx26_2 hx29_2 hv0_2 hv11_2 hv23_2 => ?_))
    (by invntt_frame)
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  have hx21_2' : rb2.x21 = sp + 0x26d0#64 := hx21_2.trans (by bv_omega)
  refine reaches_of_entails
    (step_p4_full_row (uAddr := sp + 0xcb0#64) (eAddr := sp + 0x3ac0#64)
      (a0Addr := sp + 0x26d0#64) (a1Addr := sp + 0x28d0#64) (a2Addr := sp + 0x2ad0#64)
      (i := 2) (dqE := .full) hpl (by decide) hsp_al hs2 hx0_2 hx1_2 hx2_2 hx4_2 hx5_2
      hx8_2 hx9_2 hx11_2 hx12_2 hx13_2 hx14_2 hx16_2 hx17_2 hx18_2 hx19_2 hx21_2' hx24_2 hx26_2 hx29_2
      hv0_2 hv11_2 hv23_2 (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
      hb_a.2.2.2.2.2.2.1 hb_a.2.2.2.2.2.2.2.1 hb_a.2.2.2.2.2.2.2.2 hb_r.1 hb_r.2.1 hb_r.2.2 hb_e1.2.2
      hr_a2.1 hr_a2.2.1 hr_a2.2.2 hr_r.1 hr_r.2.1 hr_r.2.2 hr_e1.2.2
      (fun rb3 u2 hu2_b hu2_r hs3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx29_3 _ _ _ => ?_))
    (by invntt_frame)
  simp only [↓reduceIte]
  let uVec : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i #[]) rHat)) (e1.getD i zeroPoly)
  have hu0_r' : PolyRepresents u0 (uVec.getD 0 zeroPoly) := by simpa [uVec, Array.getD] using hu0_r
  have hu1_r' : PolyRepresents u1 (uVec.getD 1 zeroPoly) := by simpa [uVec, Array.getD] using hu1_r
  have hu2_r' : PolyRepresents u2 (uVec.getD 2 zeroPoly) := by simpa [uVec, Array.getD] using hu2_r
  exact Reaches.mono_pre (by invntt_frame)
    (hcont rb3 u0 u1 u2 hs3 hx29_3 ⟨hu0_b, hu1_b, hu2_b⟩ ⟨hu0_r', hu1_r', hu2_r'⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt
