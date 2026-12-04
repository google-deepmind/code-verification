/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `e1[0..2]` AdvSIMD `cbd2` Loop Proof (`Decaps768ReencNoiseCbdE1`)

Proves shared `e1`/`e2` scratch decompositions and the 3-iteration `e1` `cbd2` loop
`step_e1_cbd2_loop` (`+0x8c3c .. +0x92e4`) in `mlkem768::incremental::decapsulate_compressed_key`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit subPState)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom vec32ToBytes vec16PairsFrom
  ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (
  decaps_bytes_len cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64
  cbdHalf0Slots cbdHalf1Slots cbdUninit32 spPolySlots
  ptsToUninit_2ed0_eq_cbdUninit32 cbdHalves_eq_spPolySlots
)

/-! ## 1. `e1` / `e2` Scratch & Output Pair Decompositions -/

@[expose] def eScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗
  ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7d0#64) 16 ∗
  ptsToUninit (sp + 0x7e0#64) 16 ∗ ptsToUninit (sp + 0x760#64) 32 ∗
  ptsToUninit (sp + 0x780#64) 32

@[expose] def spPairsUninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x180)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) 32

@[expose] def spPairsPts (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 (vecs ⟨0, by decide⟩) ++ leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 (vecs ⟨2, by decide⟩) ++ leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 (vecs ⟨4, by decide⟩) ++ leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 (vecs ⟨6, by decide⟩) ++ leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 (vecs ⟨8, by decide⟩) ++ leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 (vecs ⟨10, by decide⟩) ++ leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 (vecs ⟨12, by decide⟩) ++ leBytes128 (vecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 (vecs ⟨14, by decide⟩) ++ leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 (vecs ⟨16, by decide⟩) ++ leBytes128 (vecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 (vecs ⟨18, by decide⟩) ++ leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 (vecs ⟨20, by decide⟩) ++ leBytes128 (vecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x160)) .full (leBytes128 (vecs ⟨22, by decide⟩) ++ leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x180)) .full (leBytes128 (vecs ⟨24, by decide⟩) ++ leBytes128 (vecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1a0)) .full (leBytes128 (vecs ⟨26, by decide⟩) ++ leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1c0)) .full (leBytes128 (vecs ⟨28, by decide⟩) ++ leBytes128 (vecs ⟨29, by decide⟩)) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x1e0)) .full (leBytes128 (vecs ⟨30, by decide⟩) ++ leBytes128 (vecs ⟨31, by decide⟩))

theorem ptsToUninit_0x1a0_to_e (sp : BitVec 64) :
    ptsToUninit (sp + 0x650#64) 0x1a0 ⊢
      (ptsToUninit (sp + 0x7b0#64) 16 ∗ eScratchUninit sp) := by
  have h := ptsToUninit_eq_uninitSlots sp 0x650 16 26 (by decide)
  change ptsToUninit (sp + 0x650#64) 0x1a0 = uninitSlots sp 0x650 16 26 at h
  rw [h]; dsimp only [uninitSlots, eScratchUninit]
  have h760 : (ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16) =
      ptsToUninit (sp + 0x760#64) 32 := by
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x760#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x760#64) + 16#64 = sp + 0x770#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  have h780 : (ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16) =
      ptsToUninit (sp + 0x780#64) 32 := by
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x780#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x780#64) + 16#64 = sp + 0x790#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  simp only [Carbon.sepConj_emp]; rw [← h760, ← h780]; sep_perm

theorem e_to_ptsToUninit_0x1a0 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x7b0#64) 16 ∗ eScratchUninit sp) ⊢
      ptsToUninit (sp + 0x650#64) 0x1a0 := by
  have h := ptsToUninit_eq_uninitSlots sp 0x650 16 26 (by decide)
  change ptsToUninit (sp + 0x650#64) 0x1a0 = uninitSlots sp 0x650 16 26 at h
  rw [h]; dsimp only [uninitSlots, eScratchUninit]
  have h760 : (ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16) =
      ptsToUninit (sp + 0x760#64) 32 := by
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x760#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x760#64) + 16#64 = sp + 0x770#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  have h780 : (ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16) =
      ptsToUninit (sp + 0x780#64) 32 := by
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x780#64) (m := 16) (n := 16) (by decide)).symm
    have had : (sp + 0x780#64) + 16#64 = sp + 0x790#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  simp only [Carbon.sepConj_emp]; rw [← h760, ← h780]; sep_perm

theorem spPairsUninit_eq_ptsToUninit (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x200 ≤ 2 ^ 64) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = spPairsUninit sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 32 16 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x200 = uninitSlots sp baseOff 32 16 at h
  rw [h]; dsimp only [uninitSlots, spPairsUninit]
  simp only [Carbon.sepConj_emp, Nat.add_zero, Nat.add_assoc]

theorem spPairsPts_eq_ptsTo (sp : BitVec 64) (baseOff : Nat) (vecs : Fin 32 → BitVec 128) :
    spPairsPts sp baseOff vecs =
      ptsTo (sp + BitVec.ofNat 64 baseOff) .full (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_pairs32]
  dsimp only [spPairsPts, vec16PairsFrom]
  simp only [Carbon.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_zero]

/-! ## 2. `e1` 3-Iteration `cbd2` Sub-Blocks (`+0x8c3c .. +0x92e4`, Sub-Atom `0x0000 .. 0x06a8`) -/

def e1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8c3c 0x06a8

def e1CbdSubAtom : CodeAtom := subAtom 311 e1CbdBytes

private theorem e1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e1CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) rfl (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide)

private def e1PartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x12 := nextPtr, x13 := sp + 0x780#64, x14 := sp + 0x760#64,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

private theorem step_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn (e1PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [e1CbdSubAtom]
  rw [hrb]; dsimp only [cbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [cbd2CstSlots] (fun rbS =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn (e1PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold e1PartARegs; rw [hrsp]; rfl
  all_goals rfl

private theorem step_e1_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + 0x2ed0#64) (hr11 : rb0.x11 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := 0x100#64, x12 := nextPtr, x13 := sp + 0x2ed0#64, x14 := sp + 0x780#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗
          cbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn (e1PartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf0Slots sp init0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + 0x2ed0#64, x11 := 0#64 } := by
    cases rb0; simp_all
  dsimp only [e1CbdSubAtom]
  unfold e1PartARegs; rw [hrb]; dsimp only [cbd2CstSlots, eScratchUninit, cbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d0
  bupd_match_state [cbd2CstSlots, eScratchUninit, cbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := 0x100#64, x12 := nextPtr, x13 := sp + 0x2ed0#64, x14 := sp + 0x780#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_e1_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + 0x2ed0#64) (hr11 : rb0.x11 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := 0x200#64, x12 := nextPtr, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗
          cbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn (e1PartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf1Slots sp init1 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + 0x2ed0#64, x11 := 0x100#64 } := by
    cases rb0; simp_all
  dsimp only [e1CbdSubAtom]
  unfold e1PartARegs; rw [hrb]; dsimp only [cbd2CstSlots, eScratchUninit, cbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d0
  bupd_match_state [cbd2CstSlots, eScratchUninit, cbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := 0x200#64, x12 := nextPtr, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_e1_copy0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x5160#64)
    (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x5800#64) (hr10 : rb0.x10 = 1#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 1#64, x9 := sp + 0x5880#64, x11 := sp + 0x5160#64,
            pstate := subPState 1#64 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp ∗ spPairsPts sp 0x5160 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ spPolySlots sp 0x2ed0 vecs ∗ spPairsUninit sp 0x5160 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x5160#64, x8 := 0#64, x9 := sp + 0x5800#64, x10 := 1#64 } := by
    cases rb0; simp_all
  dsimp only [e1CbdSubAtom]
  rw [hrb]; dsimp only [spPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [cbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 1#64, x9 := sp + 0x5880#64, x11 := sp + 0x5160#64,
        pstate := subPState 1#64 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp ∗ spPairsPts sp 0x5160 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr
    simp only [BitVec.add_zero]
    refine (show ∀ {c rest : SepProp} {r : MachineRegs},
        (∀ r', r' = r → Reaches onExit _ (c ∗ regsOwn r ∗ rest) post) →
        Reaches onExit _ (c ∗ regsOwn r ∗ rest) post from fun h => h _ rfl) fun r hr => ?_
    refine Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_e1_copy1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x5160#64)
    (hr8 : rb0.x8 = 1#64) (hr9 : rb0.x9 = sp + 0x5880#64) (hr10 : rb0.x10 = 2#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 2#64, x9 := sp + 0x5900#64, x11 := sp + 0x5360#64,
            pstate := subPState 2#64 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp ∗ spPairsPts sp 0x5360 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ spPolySlots sp 0x2ed0 vecs ∗ spPairsUninit sp 0x5360 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x5160#64, x8 := 1#64, x9 := sp + 0x5880#64, x10 := 2#64 } := by
    cases rb0; simp_all
  dsimp only [e1CbdSubAtom]
  rw [hrb]; dsimp only [spPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [cbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 2#64, x9 := sp + 0x5900#64, x11 := sp + 0x5360#64,
        pstate := subPState 2#64 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp ∗ spPairsPts sp 0x5360 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr
    simp only [BitVec.add_zero]
    refine (show ∀ {c rest : SepProp} {r : MachineRegs},
        (∀ r', r' = r → Reaches onExit _ (c ∗ regsOwn r ∗ rest) post) →
        Reaches onExit _ (c ∗ regsOwn r ∗ rest) post from fun h => h _ rfl) fun r hr => ?_
    refine Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_e1_copy2 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x5160#64)
    (hr8 : rb0.x8 = 2#64) (hr9 : rb0.x9 = sp + 0x5900#64) (hr10 : rb0.x10 = 3#64)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 3#64, x9 := sp + 0x5980#64, x11 := sp + 0x5560#64,
            pstate := subPState 3#64 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp ∗ spPairsPts sp 0x5560 vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ spPolySlots sp 0x2ed0 vecs ∗ spPairsUninit sp 0x5560 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x19 := sp + 0x5160#64, x8 := 2#64, x9 := sp + 0x5900#64, x10 := 3#64 } := by
    cases rb0; simp_all
  dsimp only [e1CbdSubAtom]
  rw [hrb]; dsimp only [spPolySlots, spPairsUninit]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x06a4
  bupd_match_state [cbdUninit32, spPairsPts] (fun rbC =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x5980#64, x11 := sp + 0x5560#64,
        pstate := subPState 3#64 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp ∗ spPairsPts sp 0x5560 vecs ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine (show ∀ {c rest : SepProp} {r : MachineRegs},
        (∀ r', r' = r → Reaches onExit _ (c ∗ regsOwn r ∗ rest) post) →
        Reaches onExit _ (c ∗ regsOwn r ∗ rest) post from fun h => h _ rfl) fun r hr => ?_
    refine Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

/-! ## 3. Combined `e1[0..2]` Loop Contract -/

section SubCombine
attribute [local irreducible] cbd2CstSlots eScratchUninit cbdHalf0Slots cbdHalf1Slots
  spPolySlots spPairsUninit spPairsPts

private theorem step_e1_body {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + 0x2ed0#64) (hr9 : rb0.x9 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x200#64, x12 := inPtr + 0x80#64,
            x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗
          spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ eScratchUninit sp ∗
        cbdUninit32 sp ∗ ptsTo inPtr .full bs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + 0x2ed0#64, x9 := inPtr } := by
    cases rb0; simp_all
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  dsimp only [e1CbdSubAtom]
  rw [ptsTo_split128_64 inPtr .full hbs, hrb]; dsimp only [cbdUninit32]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [cbdHalf0Slots, cbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbd2CstSlots sp ∗ ptsTo inPtr .full (bs.take 64) ∗
      (eScratchUninit sp ∗ cbdHalf0Slots sp (fun _ => 0#128) ∗
        cbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R))
  rotate_right 1
  · refine step_e1_partA
      ({ rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
          pstate := _, fpsr := _, simd := _ })
      hsp hrsp rfl ht64 fun rbSA0 => ?_
    refine Reaches.mono_pre ?_
      (step_e1_partB0 (sp := sp) (nextPtr := inPtr + 0x40#64)
        (R := cbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗
          ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr })
        rbSA0 (bs.take 64) (fun _ => 0#128) hsp hrsp hr20 rfl fun rbSB0 => ?_)
    · dsimp only; sep_perm
    refine Reaches.mono_pre ?_
      (step_e1_partA (sp := sp) (curPtr := inPtr + 0x40#64) (bs64 := bs.drop 64)
        (R := eScratchUninit sp ∗ cbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          cbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗ R)
        ({ rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
            x13 := sp + 0x2ed0#64, x14 := sp + 0x780#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp rfl hd64 fun rbSA1 => ?_)
    · dsimp only; sep_perm
    refine Reaches.mono_pre ?_
      (step_e1_partB1 (sp := sp) (nextPtr := (inPtr + 0x40#64) + 0x40#64)
        (R := cbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          ptsTo inPtr .full (bs.take 64) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R)
        ({ rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
            x13 := sp + 0x2ed0#64, x14 := sp + 0x780#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (bs.drop 64) (fun _ => 0#128) hsp hrsp hr20 rfl fun rbSB1 => ?_)
    · sep_perm
    have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only; rw [hp80, ← cbdHalves_eq_spPolySlots sp, ptsTo_split128_64 inPtr .full hbs]
    sep_perm
  close_bupd_eqs

private theorem step_e1_cbd2_loop_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf3 prf4 prf5 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x5800#64)
    (hr19 : rb0.x19 = sp + 0x5160#64) (hr20 : rb0.x20 = sp + 0x2ed0#64)
    (hp3 : prf3.length = 128) (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
            x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdUninit32 sp ∗
          spPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
          spPairsPts sp 0x5360 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
          spPairsPts sp 0x5560 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
          ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
          ptsTo (sp + 0x5900#64) .full prf5) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdUninit32 sp ∗
          spPairsUninit sp 0x5160 ∗ spPairsUninit sp 0x5360 ∗ spPairsUninit sp 0x5560 ∗
          ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
          ptsTo (sp + 0x5900#64) .full prf5) ∗ R) post := by
  refine Reaches.mono_pre ?_
    (step_e1_body (sp := sp) (inPtr := sp + 0x5800#64) (bs := prf3)
      (R := spPairsUninit sp 0x5160 ∗ spPairsUninit sp 0x5360 ∗ spPairsUninit sp 0x5560 ∗
        ptsTo (sp + 0x5880#64) .full prf4 ∗ ptsTo (sp + 0x5900#64) .full prf5 ∗ R)
      rb0 hsp hrsp hr20 hr9 hp3 fun rbB0 => ?_)
  · sep_perm
  have ha0 : (sp + 0x5800#64) + 0x80#64 = sp + 0x5880#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_0 : rb0.x8 + 1#64 = 1#64 := by rw [hr8]; rfl
  refine Reaches.mono_pre ?_
    (step_e1_copy0 (sp := sp)
      (R := cbd2CstSlots sp ∗ eScratchUninit sp ∗ spPairsUninit sp 0x5360 ∗
        spPairsUninit sp 0x5560 ∗ ptsTo (sp + 0x5800#64) .full prf3 ∗
        ptsTo (sp + 0x5880#64) .full prf4 ∗ ptsTo (sp + 0x5900#64) .full prf5 ∗ R)
      ({ rb0 with
          x10 := 1#64, x11 := 0x200#64, x12 := sp + 0x5880#64,
          x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
          pstate := rbB0.pstate, fpsr := rbB0.fpsr, simd := rbB0.simd })
      (PolyVec128 (neonCbd2Poly16 prf3)) hsp hrsp hr19 hr8 hr9 rfl fun rbC0 => ?_)
  · rw [ha0, hx10_0]; sep_perm
  refine Reaches.mono_pre ?_
    (step_e1_body (sp := sp) (inPtr := sp + 0x5880#64) (bs := prf4)
      (R := spPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
        spPairsUninit sp 0x5360 ∗ spPairsUninit sp 0x5560 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5900#64) .full prf5 ∗ R)
      ({ rb0 with
          x8 := 1#64, x9 := sp + 0x5880#64, x10 := 1#64, x11 := sp + 0x5160#64,
          x12 := sp + 0x5880#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
          pstate := subPState 1#64 3#64, fpsr := rbC0.fpsr, simd := rbC0.simd })
      hsp hrsp hr20 rfl hp4 fun rbB1 => ?_)
  · dsimp only; sep_perm
  have ha1 : (sp + 0x5880#64) + 0x80#64 = sp + 0x5900#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_1 : (1#64 : BitVec 64) + 1#64 = 2#64 := rfl
  refine Reaches.mono_pre ?_
    (step_e1_copy1 (sp := sp)
      (R := cbd2CstSlots sp ∗ eScratchUninit sp ∗
        spPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
        spPairsUninit sp 0x5560 ∗ ptsTo (sp + 0x5800#64) .full prf3 ∗
        ptsTo (sp + 0x5880#64) .full prf4 ∗ ptsTo (sp + 0x5900#64) .full prf5 ∗ R)
      ({ rb0 with
          x8 := 1#64, x9 := sp + 0x5880#64, x10 := 2#64, x11 := 0x200#64,
          x12 := sp + 0x5900#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
          pstate := rbB1.pstate, fpsr := rbB1.fpsr, simd := rbB1.simd })
      (PolyVec128 (neonCbd2Poly16 prf4)) hsp hrsp hr19 rfl rfl rfl fun rbC1 => ?_)
  · dsimp only; rw [ha1, hx10_1]; sep_perm
  refine Reaches.mono_pre ?_
    (step_e1_body (sp := sp) (inPtr := sp + 0x5900#64) (bs := prf5)
      (R := spPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
        spPairsPts sp 0x5360 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        spPairsUninit sp 0x5560 ∗ ptsTo (sp + 0x5800#64) .full prf3 ∗
        ptsTo (sp + 0x5880#64) .full prf4 ∗ R)
      ({ rb0 with
          x8 := 2#64, x9 := sp + 0x5900#64, x10 := 2#64, x11 := sp + 0x5360#64,
          x12 := sp + 0x5900#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
          pstate := subPState 2#64 3#64, fpsr := rbC1.fpsr, simd := rbC1.simd })
      hsp hrsp hr20 rfl hp5 fun rbB2 => ?_)
  · dsimp only; sep_perm
  have ha2 : (sp + 0x5900#64) + 0x80#64 = sp + 0x5980#64 := by rw [BitVec.add_assoc]; rfl
  have hx10_2 : (2#64 : BitVec 64) + 1#64 = 3#64 := rfl
  refine Reaches.mono_pre ?_
    (step_e1_copy2 (sp := sp)
      (R := cbd2CstSlots sp ∗ eScratchUninit sp ∗
        spPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
        spPairsPts sp 0x5360 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5 ∗ R)
      ({ rb0 with
          x8 := 2#64, x9 := sp + 0x5900#64, x10 := 3#64, x11 := 0x200#64,
          x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
          pstate := rbB2.pstate, fpsr := rbB2.fpsr, simd := rbB2.simd })
      (PolyVec128 (neonCbd2Poly16 prf5)) hsp hrsp hr19 rfl rfl rfl fun rbC2 => ?_)
  · dsimp only; rw [ha2, hx10_2]; sep_perm
  refine Reaches.mono_pre ?_
    (hNext { rbC2 with pstate := subPState 3#64 3#64 })
  dsimp only; sep_perm

/-- Full 3-iteration `e1[0..2]` `cbd2` loop (`+0x8c3c` -> `+0x92e4`). -/
theorem step_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf3 prf4 prf5 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x5800#64)
    (hr19 : rb0.x19 = sp + 0x5160#64) (hr20 : rb0.x20 = sp + 0x2ed0#64)
    (hp3 : prf3.length = 128) (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf3) →
      PolyRepresents (neonCbd2Poly16 prf3) (samplePolyCbd2 prf3) →
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x92e4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
            x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf3))) ∗
          ptsTo (sp + 0x5360#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x5560#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
          ptsTo (sp + 0x5900#64) .full prf5 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsToUninit (sp + 0x5160#64) 0x200 ∗ ptsToUninit (sp + 0x5360#64) 0x200 ∗
        ptsToUninit (sp + 0x5560#64) 0x200 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5 ∗ R) post := by
  have ⟨hb3, hr3⟩ := neonCbd2Poly16_spec hp3
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4
  have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  rw [ptsToUninit_2ed0_eq_cbdUninit32 sp,
      spPairsUninit_eq_ptsToUninit sp 0x5160 (by decide),
      spPairsUninit_eq_ptsToUninit sp 0x5360 (by decide),
      spPairsUninit_eq_ptsToUninit sp 0x5560 (by decide)]
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono (Entails.refl _)
        (Carbon.sepConj_mono (Entails.refl _)
          (Carbon.sepConj_mono (ptsToUninit_0x1a0_to_e sp) (Entails.refl _))))) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdUninit32 sp ∗
        spPairsUninit sp 0x5160 ∗ spPairsUninit sp 0x5360 ∗ spPairsUninit sp 0x5560 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5) ∗
      (ptsToUninit (sp + 0x7b0#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (e1CbdSub_loaded pl)
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_e1_cbd2_loop_sub rb0 hsp hrsp hr8 hr9 hr19 hr20 hp3 hp4 hp5 hDone)
    fun rbS' => ?_
  rw [spPairsPts_eq_ptsTo sp 0x5160, spPairsPts_eq_ptsTo sp 0x5360,
      spPairsPts_eq_ptsTo sp 0x5560, ← ptsToUninit_2ed0_eq_cbdUninit32 sp]
  refine Reaches.mono_pre ?_ (hNext rbS' hb3 hr3 hb4 hr4 hb5 hr5)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (sp + 0x7b0#64) 16 ∗ eScratchUninit sp) ∗
    (CodeAtomLoaded decapsulateNeonAtom pl ∗
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
        x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      cbd2CstSlots sp ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
      ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf3))) ∗
      ptsTo (sp + 0x5360#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
      ptsTo (sp + 0x5560#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
      ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
      ptsTo (sp + 0x5900#64) .full prf5 ∗ R)) ?_
  refine Entails.trans (Carbon.sepConj_mono (e_to_ptsToUninit_0x1a0 sp) (Entails.refl _)) ?_
  sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1
