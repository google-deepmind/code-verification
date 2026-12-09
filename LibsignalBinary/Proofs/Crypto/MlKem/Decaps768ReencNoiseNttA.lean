/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# 4-Slice Forward Binomial `NTT` Stages 1–5 (`Decaps768ReencNoiseNttA`)

Proves `+0x7a44 .. +0x86cc` (`802` instructions) across four relocation-free `subAtom` slices
via `AutoFastNttStepper.fast_binom_steps` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttA

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches SimdRegs emp regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3d0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 ext_lane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h lane16_simdAdd8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len vec32ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (Vec32 hwMontMulTwisted8h_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (spPolySlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure (
  hwFwdStage1 hwFwdStage2 hwFwdStage3 hwFwdStage4 hwFwdStage5 hwFwdStages1To5Vecs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomLayer7 vecStage8h vecBinomAfter8
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

@[expose] def outPolySlots (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (outBase + 0x0#64) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗ ptsTo (outBase + 0x10#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (outBase + 0x20#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗ ptsTo (outBase + 0x30#64) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (outBase + 0x40#64) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗ ptsTo (outBase + 0x50#64) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (outBase + 0x60#64) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗ ptsTo (outBase + 0x70#64) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (outBase + 0x80#64) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗ ptsTo (outBase + 0x90#64) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (outBase + 0xa0#64) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗ ptsTo (outBase + 0xb0#64) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (outBase + 0xc0#64) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗ ptsTo (outBase + 0xd0#64) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (outBase + 0xe0#64) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗ ptsTo (outBase + 0xf0#64) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (outBase + 0x100#64) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗ ptsTo (outBase + 0x110#64) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (outBase + 0x120#64) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗ ptsTo (outBase + 0x130#64) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (outBase + 0x140#64) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗ ptsTo (outBase + 0x150#64) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (outBase + 0x160#64) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗ ptsTo (outBase + 0x170#64) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (outBase + 0x180#64) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗ ptsTo (outBase + 0x190#64) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (outBase + 0x1a0#64) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗ ptsTo (outBase + 0x1b0#64) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (outBase + 0x1c0#64) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗ ptsTo (outBase + 0x1d0#64) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (outBase + 0x1e0#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗ ptsTo (outBase + 0x1f0#64) .full (leBytes128 (vecs ⟨31, by decide⟩))

theorem outPolySlots_eq_ptsTo (outBase : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    outPolySlots outBase vecs = ptsTo outBase .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_slots16]; dsimp only [outPolySlots, vec32SlotsFrom]; simp only [AtomSep.sepConj_emp]

@[expose] def nttABaseRegs (rb0 : MachineRegs) (sp inPtr x8Val zBase : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp, x1 := inPtr, x3 := 0xfbb2#64, x4 := 0xf9be#64, x5 := 0x53be#64, x6 := 0x997e#64, x7 := 0xfd57#64
    x8 := x8Val, x10 := 0x19b#64, x11 := 0x229b#64, x12 := 0x6833#64, x13 := 0xf9dd#64, x14 := 0xc0dd#64
    x15 := 0xf301#64, x16 := 0x4ebf#64, x19 := sp + 0x2ed0#64, x20 := 0x47fa#64, x21 := 0x9257#64, x22 := zBase
    x23 := 0x3f9#64, x24 := 0x5ef9#64, x25 := 0x2dc#64, x26 := 0xd6dc#64, x27 := 0x260#64, x28 := 0x2260#64
    x29 := sp + 0x6500#64, x30 := 0xf9fa#64 }

@[expose] def nttAEntryRegs (rb0 rbS : MachineRegs) (sp inPtr x8Val zBase idx : BitVec 64) : MachineRegs :=
  { nttABaseRegs rb0 sp inPtr x8Val zBase with
    x0 := 0x200#64, x2 := sp + 0x2fd0#64, x9 := inPtr + 0x80#64, x17 := idx, x18 := idx + 1#64
    pstate := rbS.pstate, fpsr := rbS.fpsr, simd := rbS.simd }

@[expose] def nttAExitRegs (rb0 rbS : MachineRegs) (sp inPtr outBase x8Val zBase idx : BitVec 64) : MachineRegs :=
  { nttABaseRegs rb0 sp inPtr x8Val zBase with
    x0 := 0#64, x2 := sp + 0x2fd0#64, x9 := x8Val, x17 := outBase, x18 := idx + 1#64
    pstate := rbS.pstate, fpsr := rbS.fpsr
    simd := { rbS.simd with v6 := word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0, v17 := dup8x16 3329#16 } }

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i; simp only [lane16_simdAdd8h, BitVec.add_comm]

private theorem fin32_cases {P : Fin 32 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩)
    (h8 : P ⟨8, by decide⟩) (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩)
    (h12 : P ⟨12, by decide⟩) (h13 : P ⟨13, by decide⟩) (h14 : P ⟨14, by decide⟩) (h15 : P ⟨15, by decide⟩)
    (h16 : P ⟨16, by decide⟩) (h17 : P ⟨17, by decide⟩) (h18 : P ⟨18, by decide⟩) (h19 : P ⟨19, by decide⟩)
    (h20 : P ⟨20, by decide⟩) (h21 : P ⟨21, by decide⟩) (h22 : P ⟨22, by decide⟩) (h23 : P ⟨23, by decide⟩)
    (h24 : P ⟨24, by decide⟩) (h25 : P ⟨25, by decide⟩) (h26 : P ⟨26, by decide⟩) (h27 : P ⟨27, by decide⟩)
    (h28 : P ⟨28, by decide⟩) (h29 : P ⟨29, by decide⟩) (h30 : P ⟨30, by decide⟩) (h31 : P ⟨31, by decide⟩)
    (i : Fin 32) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5 | ⟨6, _⟩ => exact h6 | ⟨7, _⟩ => exact h7
  | ⟨8, _⟩ => exact h8 | ⟨9, _⟩ => exact h9 | ⟨10, _⟩ => exact h10 | ⟨11, _⟩ => exact h11
  | ⟨12, _⟩ => exact h12 | ⟨13, _⟩ => exact h13 | ⟨14, _⟩ => exact h14 | ⟨15, _⟩ => exact h15
  | ⟨16, _⟩ => exact h16 | ⟨17, _⟩ => exact h17 | ⟨18, _⟩ => exact h18 | ⟨19, _⟩ => exact h19
  | ⟨20, _⟩ => exact h20 | ⟨21, _⟩ => exact h21 | ⟨22, _⟩ => exact h22 | ⟨23, _⟩ => exact h23
  | ⟨24, _⟩ => exact h24 | ⟨25, _⟩ => exact h25 | ⟨26, _⟩ => exact h26 | ⟨27, _⟩ => exact h27
  | ⟨28, _⟩ => exact h28 | ⟨29, _⟩ => exact h29 | ⟨30, _⟩ => exact h30 | ⟨31, _⟩ => exact h31
  | ⟨_ + 32, h⟩ => exact absurd h (by omega)

section FwdBridgeIrred
attribute [local irreducible] simdAdd8h LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.simdMontMul8h

private theorem hwFwdStage1_eq_vecBinomLayer7 (v : Fin 32 → BitVec 128) :
    (hwFwdStage1 (Vec32.ofFn v)).get = vecBinomLayer7 v := by
  funext i; induction i using fin32_cases <;> rfl

private theorem hwFwdStage2_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage2 (Vec32.ofFn v)).get = vecStage8h 8 2 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage2, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

private theorem hwFwdStage3_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage3 (Vec32.ofFn v)).get = vecStage8h 4 4 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage3, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

private theorem hwFwdStage4_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage4 (Vec32.ofFn v)).get = vecStage8h 2 8 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage4, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

private theorem hwFwdStage5_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage5 (Vec32.ofFn v)).get = vecStage8h 1 16 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage5, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

end FwdBridgeIrred

private theorem vec32_ofFn_get (s : Vec32) : Vec32.ofFn s.get = s := by cases s; rfl

private theorem hwFwdStages1To5Vecs_eq_vecBinomAfter8 (v : Fin 32 → BitVec 128) :
    hwFwdStages1To5Vecs v = vecBinomAfter8 v := by
  unfold hwFwdStages1To5Vecs vecBinomAfter8; dsimp only
  rw [← vec32_ofFn_get (hwFwdStage1 _), hwFwdStage1_eq_vecBinomLayer7,
      ← vec32_ofFn_get (hwFwdStage2 _), hwFwdStage2_eq_vecStage8h,
      ← vec32_ofFn_get (hwFwdStage3 _), hwFwdStage3_eq_vecStage8h,
      ← vec32_ofFn_get (hwFwdStage4 _), hwFwdStage4_eq_vecStage8h,
      hwFwdStage5_eq_vecStage8h]

private def bnSlotsFrom (base : BitVec 64) (off : Nat) (v : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => emp
  | k, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (off + 16 * k)) .full (leBytes128 (bnAt v k)) ∗
      bnSlotsFrom base off v (k + 1) n

private theorem spPolySlots_2ed0_eq_bnSlots (sp : BitVec 64) (v : Fin 32 → BitVec 128) :
    spPolySlots sp 0x2ed0 v = bnSlotsFrom sp 0x2ed0 v 0 32 := by
  dsimp only [spPolySlots, bnSlotsFrom, bnAt, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_emp]

private theorem outPolySlots_eq_bnSlots (outBase : BitVec 64) (v : Fin 32 → BitVec 128) :
    outPolySlots outBase v = bnSlotsFrom outBase 0 v 0 32 := by
  dsimp only [outPolySlots, bnSlotsFrom, bnAt, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_emp]

set_option maxRecDepth 8192 in
private def ra0Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x7a44 0x31c
set_option maxRecDepth 8192 in
private def ra1Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x7d60 0x25c
set_option maxRecDepth 8192 in
private def ra2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x7fbc 0x378
set_option maxRecDepth 8192 in
private def ra3Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8334 0x398

private theorem cal_ra0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8320 ra0Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7a44#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8320) (start := 0x7a44) (len := 0x31c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_ra1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8321 ra1Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7d60#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8321) (start := 0x7d60) (len := 0x25c) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_ra2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8322 ra2Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7fbc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8322) (start := 0x7fbc) (len := 0x378) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_ra3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8323 ra3Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8334#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8323) (start := 0x8334) (len := 0x398) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel)

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
/-- Full 802-instruction NEON forward binomial `NTT` Stages 1–5 contract (`+0x7a44` -> `+0x86cc`). -/
theorem step_reenc_nttA {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp inPtr outBase x8Val zBase idx : BitVec 64} (inVecs : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp} (hsp : sp.toNat % 16 = 0) (hout : (sp + 0x4b60#64) + (idx <<< 9) = outBase)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x86cc#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn (nttAExitRegs rb0 rbS' sp inPtr outBase x8Val zBase idx) ∗
          ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
          ptsToUninit (sp + 0x650#64) 0x1a0 ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo outBase .full (vec32ToBytes (hwFwdStages1To5Vecs inVecs)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x7a44#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn (nttAEntryRegs rb0 rbS sp inPtr x8Val zBase idx) ∗
        ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
        ptsToUninit (sp + 0x650#64) 0x1a0 ∗ spPolySlots sp 0x2ed0 inVecs ∗ ptsToUninit outBase 0x200 ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ ptsToUninit (sp + 0x650#64) 0x1a0 ∗ _) ?_
  rw [show sp + 0x650#64 = sp + BitVec.ofNat 64 (16 * 101) from rfl, show (0x1a0 : Nat) = 16 * 26 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 101 26 (by decide) fun fSc => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl : _ ⊢ ptsToUninit outBase 0x200 ∗ _) ?_
  rw [show outBase = outBase + BitVec.ofNat 64 (16 * 0) from (BitVec.add_zero outBase).symm,
      show (0x200 : Nat) = 16 * 32 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 outBase 0 32 (by decide) fun fOut => ?_
  rw [spPolySlots_2ed0_eq_bnSlots sp inVecs]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded decapsulateNeonAtom pl0 ∗
    regsOwn (nttAEntryRegs rb0 rbS sp inPtr x8Val zBase idx) ∗
    ptsTo (sp + 0x250#64) .full (leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) ∗
    Encaps1SampleBase.rawSlots16 sp 101 fSc 26 ∗
    bnSlotsFrom sp 0x2ed0 inVecs 0 32 ∗
    Encaps1SampleBase.rawSlots16 outBase 0 fOut 32 ∗ R) ?_
  dsimp only [nttAEntryRegs, nttABaseRegs, Encaps1SampleBase.rawSlots16, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  have h3d0 : word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 = 0x03020302030203020100010001000100#128 := by decide
  rw [h3d0]
  apply with_sub_front (cal_ra0 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8320 ra0Bytes 0x7a44#64]
  fast_binom_steps to 0x31c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8320 ra0Bytes 0x7a44#64 0x31c#64 0x7d60#64 rfl]
  apply with_sub_front (cal_ra1 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8321 ra1Bytes 0x7d60#64]
  fast_binom_steps to 0x25c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8321 ra1Bytes 0x7d60#64 0x25c#64 0x7fbc#64 rfl]
  rw [show (sp + 0x4000#64) + 0xb60#64 = sp + 0x4b60#64 by rw [BitVec.add_assoc]; rfl, hout]
  apply with_sub_front (cal_ra2 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8322 ra2Bytes 0x7fbc#64]
  fast_binom_steps to 0x378
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8322 ra2Bytes 0x7fbc#64 0x378#64 0x8334#64 rfl]
  apply with_sub_front (cal_ra3 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8323 ra3Bytes 0x8334#64]
  fast_binom_steps to 0x398
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl0 8323 ra3Bytes 0x8334#64 0x398#64 0x86cc#64 rfl]
  apply bind_regs2; intro rb' hrb'
  sponge_free_range sp 0x650 0x7f0
  sponge_free_range sp 0x2ed0 0x30d0
  have hc := hNext rb'
  subst hrb'
  dsimp only [nttAExitRegs, nttABaseRegs] at hc
  rw [h3d0, hwFwdStages1To5Vecs_eq_vecBinomAfter8, ← outPolySlots_eq_ptsTo, outPolySlots_eq_bnSlots] at hc
  dsimp only [vecBinomAfter8, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttA
