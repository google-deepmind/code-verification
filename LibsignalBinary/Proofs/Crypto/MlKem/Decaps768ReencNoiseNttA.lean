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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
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
    rw [hwMontMulTwisted8h_eq (by decide)])
  all_goals exact simdAdd8h_comm _ _

private theorem hwFwdStage3_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage3 (Vec32.ofFn v)).get = vecStage8h 4 4 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage3, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)])
  all_goals exact simdAdd8h_comm _ _

private theorem hwFwdStage4_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage4 (Vec32.ofFn v)).get = vecStage8h 2 8 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage4, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)])
  all_goals exact simdAdd8h_comm _ _

private theorem hwFwdStage5_eq_vecStage8h (v : Fin 32 → BitVec 128) :
    (hwFwdStage5 (Vec32.ofFn v)).get = vecStage8h 1 16 v := by
  funext i; induction i using fin32_cases <;> (
    dsimp only [hwFwdStage5, Vec32.ofFn, Vec32.get, vecStage8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)])
  all_goals exact simdAdd8h_comm _ _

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

private theorem fast_len_eq_ra {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_ra (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_ra (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_ra _ _ b2.isLt, shift8_or_eq_add_ra _ _ b1.isLt, shift8_or_eq_add_ra _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseRa where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupRa : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupRa_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupRa t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupRa odd (Nat.div idx 2)) (fastNttLookupRa even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupRa_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupRa_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeRa (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseRa → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseRa → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseRa.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupRa t base)))
        phase)

private theorem fastCheckNttWTreeRa_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeRa t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeRa t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupRa t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupRa_eq, fastWordEq_ra]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeRa_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeRa_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeRa t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeRa_eq]; exact h

private meta partial def buildNttWTreeExprRa (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprRa evens) (buildNttWTreeExprRa odds)

private meta partial def extractWordsFromNttTreeRa (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeRa (tc.getArg! 0)
    let od := extractWordsFromNttTreeRa (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_ra" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let mut cur ← Lean.Meta.whnf bytesExpr
        let mut byteVals : Array Nat := #[]
        while cur.isAppOfArity ``List.cons 3 do
          let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
            | throwError "derive_ntt_cached_ra: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprRa wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
        (Lean.mkConst ``Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
        (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeRa_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_ra)
        #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one])
        #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq
          (← Lean.Meta.mkAppM ``HMod.hMod #[
            ← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4],
            Lean.mkNatLit 4])
          (Lean.mkNatLit 0)
      let alignPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := alignPrf })
      Lean.enableRealizationsForConst aNm

private meta def regToExprRa : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprRa? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprRa base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprRa rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprRa rd, regToExprRa rn, regToExprRa rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprRa rd, regToExprRa rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprRa rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprRa rd, regToExprRa rn, regToExprRa rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttRa? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 do return none
    let some atomDeclName := (ctxC.getArg! 0).cleanupAnnotations.constName? | return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    let some (.defnInfo ti) := env.find? tNm | return none
    unless env.contains cNm && env.contains lNm && env.contains aNm do return none
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let wordLits := extractWordsFromNttTreeRa ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprRa? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, Lean.mkConst tNm, Lean.mkConst cNm, wordLits, decoded⟩

private meta def rewriteDecodeFastCoreRa? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
    let wLit := (e.getArg! 0).cleanupAnnotations
    let instExpr := e.getArg! 1
    if wLit.isAppOfArity ``BitVec.ofNat 2 then
      if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
        let nLit := Lean.mkRawNatLit nVal
        let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
        let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
        let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
        if ← Lean.Meta.isDefEq encCall someN then
          let hEnc ← Lean.Meta.mkExpectedTypeHint
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
          return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  return none

private meta partial def rewriteBinomProofRa (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreRa? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteBinomProofRa f) (← rewriteBinomProofRa a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteBinomProofRa b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteBinomProofRa v) (← rewriteBinomProofRa b)
    | .mdata _ b => return e.updateMData! (← rewriteBinomProofRa b)
    | _ => return e

private meta def atStopOffRa (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrRa (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (gTy.getArg! 2) (gTy.getArg! 2) | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← Lean.instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (Lean.mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

local syntax (name := fastBinomRaSyn) "fast_binom_steps_ra" " to " num : tactic

@[local tactic fastBinomRaSyn]
private meta def elabFastBinomRa : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_binom_steps_ra to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttRa? curGoal
        | throwError "fast_binom_steps_ra: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 32] do
        if (← atStopOffRa curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false
          while steps < 48 do
            if (← atStopOffRa subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          subGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache subGoal
          if (← atStopOffRa subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_binom_steps_ra: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteBinomProofRa chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrRa mNext.mvarId!, steps, hit)
        curGoal ← Encaps1NoiseR18hStep.foldGoalBinomNtt dCache nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private def ra0Atom : CodeAtom := subAtom 8320 ra0Bytes
private def ra1Atom : CodeAtom := subAtom 8321 ra1Bytes
private def ra2Atom : CodeAtom := subAtom 8322 ra2Bytes
private def ra3Atom : CodeAtom := subAtom 8323 ra3Bytes
set_option maxRecDepth 8192 in #derive_ntt_cached_ra ra0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_ra ra1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_ra ra2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_ra ra3Atom

private noncomputable def fastMatchAll : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAll ss rem

private theorem fastMatchAll_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAll ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAll at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAll_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem ra_all_slices :
    ra0Bytes = (decapsulateNeonAtom.bytes.drop 0x7a44).take 0x31c ∧
    ra1Bytes = (decapsulateNeonAtom.bytes.drop 0x7d60).take 0x25c ∧
    ra2Bytes = (decapsulateNeonAtom.bytes.drop 0x7fbc).take 0x378 ∧
    ra3Bytes = (decapsulateNeonAtom.bytes.drop 0x8334).take 0x398 := by
  have hm : fastMatchAll [ra0Bytes, ra1Bytes, ra2Bytes, ra3Bytes]
      (AtomSep.Process.fastDropBytes 0x7a44 decapsulateNeonAtom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      decapsulateNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (decapsulateNeonAtom.bytes.drop off).take len ∧
      decapsulateNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x31c) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x25c) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x378) rfl
  obtain ⟨h3, _⟩ := step r2 (len := 0x398) rfl
  exact ⟨h0, h1, h2, h3⟩

private theorem ra_norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0x7a44 ∨ 0x86cc ≤ r.offset)) = true := by
  decide

private theorem ra_norel {start len : Nat}
    (hge : 0x7a44 ≤ start := by decide) (hle : start + len ≤ 0x86cc := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp ra_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem sub_pc_adv_named (atom sub : CodeAtom) (pl : LinkPlacement) (s len e : BitVec 64)
    (h : s + len = e) :
    (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr sub.id + len = pl.atomAddr atom.id + e := by
  change (pl.atomAddr atom.id + s) + len = _; rw [BitVec.add_assoc, h]

private theorem cal_ra0 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded ra0Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7a44#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8320) (start := 0x7a44) (len := 0x31c) ra_all_slices.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) ra_norel
private theorem cal_ra1 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded ra1Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7d60#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8321) (start := 0x7d60) (len := 0x25c) ra_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) ra_norel
private theorem cal_ra2 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded ra2Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x7fbc#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8322) (start := 0x7fbc) (len := 0x378) ra_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) ra_norel
private theorem cal_ra3 (pl : LinkPlacement) : CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded ra3Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8334#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8323) (start := 0x8334) (len := 0x398) ra_all_slices.2.2.2 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) ra_norel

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
  fast_binom_steps_ra to 0x31c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom ra0Atom pl0 0x7a44#64 0x31c#64 0x7d60#64 rfl]
  apply with_sub_front (cal_ra1 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8321 ra1Bytes 0x7d60#64]
  fast_binom_steps_ra to 0x25c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom ra1Atom pl0 0x7d60#64 0x25c#64 0x7fbc#64 rfl]
  rw [show (sp + 0x4000#64) + 0xb60#64 = sp + 0x4b60#64 by rw [BitVec.add_assoc]; rfl, hout]
  apply with_sub_front (cal_ra2 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8322 ra2Bytes 0x7fbc#64]
  fast_binom_steps_ra to 0x378
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom ra2Atom pl0 0x7fbc#64 0x378#64 0x8334#64 rfl]
  apply with_sub_front (cal_ra3 pl0); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl0 8323 ra3Bytes 0x8334#64]
  fast_binom_steps_ra to 0x398
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom ra3Atom pl0 0x8334#64 0x398#64 0x86cc#64 rfl]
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
