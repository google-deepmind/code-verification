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
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `e2` AdvSIMD `cbd2` & Stack Spill Proof (`Decaps768ReencNoiseCbdE2`)

Proves `step_e2_cbd2_and_spill` (`+0x935c .. +0x9a8c`) in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE2

open Arm64 (leBytes128 word128OfBytesLE)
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
  decapsulateNeonAtom vec32SlotsFrom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (
  decaps_bytes_len cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64 ptsTo_four_q128_eq_bs64
  cbdHalf0Slots cbdHalf1Slots cbdUninit32 spPolySlots
  ptsToUninit_2ed0_eq_cbdUninit32 cbdHalves_eq_spPolySlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1 (
  eScratchUninit ptsToUninit_0x1a0_to_e e_to_ptsToUninit_0x1a0
)

/-! ## 1. `e2` Gather & Spill Slot Decompositions -/

@[expose] def uninit5760Slots (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x5760#64) 16 ∗ ptsToUninit (sp + 0x5770#64) 16 ∗
  ptsToUninit (sp + 0x5780#64) 16 ∗ ptsToUninit (sp + 0x5790#64) 16 ∗
  ptsToUninit (sp + 0x57a0#64) 16 ∗ ptsToUninit (sp + 0x57b0#64) 16 ∗
  ptsToUninit (sp + 0x57c0#64) 16 ∗ ptsToUninit (sp + 0x57d0#64) 16

@[expose] def uninit590Slots34 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗
  ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x600#64) 16 ∗
  ptsToUninit (sp + 0x610#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗
  ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
  ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗
  ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗
  ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16

@[expose] def uninit7f0Slots22 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x7f0#64) 16 ∗ ptsToUninit (sp + 0x800#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗
  ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗
  ptsToUninit (sp + 0x870#64) 16 ∗ ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

@[expose] def e2Spill30Slots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x590#64) .full (leBytes128 (vecs ⟨0, by decide⟩)) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x5b0#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗ ptsTo (sp + 0x5c0#64) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗ ptsTo (sp + 0x5e0#64) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗ ptsTo (sp + 0x660#64) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗ ptsTo (sp + 0x6e0#64) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗ ptsTo (sp + 0x700#64) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗ ptsTo (sp + 0x740#64) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (vecs ⟨29, by decide⟩))

theorem ptsToUninit_5760_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x5760#64) 0x80 = uninit5760Slots sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x5760 16 8 (by decide)
  change ptsToUninit (sp + 0x5760#64) 0x80 = uninitSlots sp 0x5760 16 8 at h
  rw [h]; dsimp only [uninitSlots, uninit5760Slots]; simp only [Carbon.sepConj_emp]

theorem ptsToUninit_590_220_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x590#64) 0x220 = uninit590Slots34 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x590 16 34 (by decide)
  change ptsToUninit (sp + 0x590#64) 0x220 = uninitSlots sp 0x590 16 34 at h
  rw [h]; dsimp only [uninitSlots, uninit590Slots34]; simp only [Carbon.sepConj_emp]

theorem ptsToUninit_7f0_160_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x7f0#64) 0x160 = uninit7f0Slots22 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x7f0 16 22 (by decide)
  change ptsToUninit (sp + 0x7f0#64) 0x160 = uninitSlots sp 0x7f0 16 22 at h
  rw [h]; dsimp only [uninitSlots, uninit7f0Slots22]; simp only [Carbon.sepConj_emp]

theorem e2Spill30Slots_eq_vec32SlotsFrom (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    e2Spill30Slots sp vecs = vec32SlotsFrom (sp + 0x590#64) .full vecs 0 30 := by
  dsimp only [e2Spill30Slots, vec32SlotsFrom]
  simp only [Carbon.sepConj_emp, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc,
    ← BitVec.ofNat_add]

/-! ## 2. `e2` Sub-Atom (`+0x935c .. +0x9a8c`, Length `0x0730`) -/

def e2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x935c 0x0730

def e2CbdSubAtom : CodeAtom := subAtom 312 e2CbdBytes

private theorem e2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e2CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0730) rfl (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide)

private def e2PartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x9 := nextPtr, x10 := sp + 0x780#64, x11 := sp + 0x760#64,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

private theorem step_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn (e2PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [e2CbdSubAtom]
  rw [hrb]; dsimp only [cbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01f4
  bupd_match_state [cbd2CstSlots] (fun rbS =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn (e2PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold e2PartARegs; rw [hrsp]; rfl
  all_goals rfl

private theorem step_e2_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64) (hr8 : rb0.x8 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x100#64, x9 := nextPtr, x10 := sp + 0x2ed0#64, x11 := sp + 0x780#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗
          cbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn (e2PartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf0Slots sp init0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x2ed0#64, x8 := 0#64 } := by
    cases rb0; simp_all
  dsimp only [e2CbdSubAtom]
  unfold e2PartARegs; rw [hrb]; dsimp only [cbd2CstSlots, eScratchUninit, cbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0610
  bupd_match_state [cbd2CstSlots, eScratchUninit, cbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0x100#64, x9 := nextPtr, x10 := sp + 0x2ed0#64, x11 := sp + 0x780#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine (show ∀ {c rest : SepProp} {r : MachineRegs},
        (∀ r', r' = r → Reaches onExit _ (c ∗ regsOwn r ∗ rest) post) →
        Reaches onExit _ (c ∗ regsOwn r ∗ rest) post from fun h => h _ rfl) fun r hr => ?_
    refine Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64) (hr8 : rb0.x8 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := nextPtr, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗
          cbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn (e2PartARegs rb0 rbSA sp nextPtr bs64) ∗
        cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf1Slots sp init1 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x2ed0#64, x8 := 0x100#64 } := by
    cases rb0; simp_all
  dsimp only [e2CbdSubAtom]
  unfold e2PartARegs; rw [hrb]; dsimp only [cbd2CstSlots, eScratchUninit, cbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0610
  bupd_match_state [cbd2CstSlots, eScratchUninit, cbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := nextPtr, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlots sp ∗ eScratchUninit sp ∗ cbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine (show ∀ {c rest : SepProp} {r : MachineRegs},
        (∀ r', r' = r → Reaches onExit _ (c ∗ regsOwn r ∗ rest) post) →
        Reaches onExit _ (c ∗ regsOwn r ∗ rest) post from fun h => h _ rfl) fun r hr => ?_
    refine Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0730#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          e2Spill30Slots sp vecs ∗
          ptsToUninit (sp + 0x770#64) 16 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 16 ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
          uninit7f0Slots22 sp ∗ cbdUninit32 sp ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0614#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ uninit590Slots34 sp ∗ cbd2CstSlots sp ∗ spPolySlots sp 0x2ed0 vecs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [e2CbdSubAtom]
  rw [hrb]; dsimp only [uninit590Slots34, cbd2CstSlots, spPolySlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0730
  bupd_match_state [e2Spill30Slots, uninit7f0Slots22, cbdUninit32] (fun rbSp =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      e2Spill30Slots sp vecs ∗
      ptsToUninit (sp + 0x770#64) 16 ∗
      ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
      ptsToUninit (sp + 0x790#64) 16 ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
      uninit7f0Slots22 sp ∗ cbdUninit32 sp ∗ R)
  rotate_right 1
  · refine (show ∀ {c rest : SepProp} {r : MachineRegs},
        (∀ r', r' = r → Reaches onExit _ (c ∗ regsOwn r ∗ rest) post) →
        Reaches onExit _ (c ∗ regsOwn r ∗ rest) post from fun h => h _ rfl) fun r hr => ?_
    refine Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

/-! ## 3. Combined `e2` `cbd2` & Stack Spill Contract (`+0x935c .. +0x9a8c`) -/

section SubCombine
attribute [local irreducible] cbd2CstSlots eScratchUninit cbdHalf0Slots cbdHalf1Slots
  spPolySlots e2Spill30Slots uninit7f0Slots22

private theorem step_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {prf6 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64)
    (hp6 : prf6.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗
          spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
          ptsTo (sp + 0x5760#64) .full prf6 ∗
          ptsTo (sp + 0x5800#64) .full prf6) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ cbd2CstSlots sp ∗ eScratchUninit sp ∗
          cbdUninit32 sp ∗ uninit5760Slots sp ∗
          ptsTo (sp + 0x5800#64) .full prf6) ∗ R) post := by
  have ht64 : (prf6.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prf6.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x2ed0#64 } := by cases rb0; simp_all
  dsimp only [e2CbdSubAtom]
  rw [Carbon.sepConj_assoc (regsOwn rb0),
      ptsTo_split128_64 (sp + 0x5800#64) .full hp6,
      show (sp + 0x5800#64) + 0x40#64 = sp + 0x5840#64 by (rw [BitVec.add_assoc]; rfl),
      ← ptsTo_four_q128_eq_bs64 (sp + 0x5800#64) .full ht64,
      ← ptsTo_four_q128_eq_bs64 (sp + 0x5840#64) .full hd64, hrb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
  dsimp only [cbdUninit32, uninit5760Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x00d0
  bupd_match_state [cbdHalf0Slots, cbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + 0x5760#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbd2CstSlots sp ∗
      (ptsTo (sp + 0x5760#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 0)) ∗
        ptsTo (sp + 0x5770#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 16)) ∗
        ptsTo (sp + 0x5780#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 32)) ∗
        ptsTo (sp + 0x5790#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 48))) ∗
      ((ptsTo (sp + 0x57a0#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 0)) ∗
          ptsTo (sp + 0x57b0#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 16)) ∗
          ptsTo (sp + 0x57c0#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 32)) ∗
          ptsTo (sp + 0x57d0#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 48))) ∗
        cbdHalf0Slots sp (fun _ => 0#128) ∗ cbdHalf1Slots sp (fun _ => 0#128) ∗
        (ptsTo (sp + 0x5800#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 0)) ∗
          ptsTo (sp + 0x5810#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 16)) ∗
          ptsTo (sp + 0x5820#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 32)) ∗
          ptsTo (sp + 0x5830#64) .full (leBytes128 (word128OfBytesLE (prf6.take 64) 48))) ∗
        (ptsTo (sp + 0x5840#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 0)) ∗
          ptsTo (sp + 0x5850#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 16)) ∗
          ptsTo (sp + 0x5860#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 32)) ∗
          ptsTo (sp + 0x5870#64) .full (leBytes128 (word128OfBytesLE (prf6.drop 64) 48))) ∗
        eScratchUninit sp ∗ R))
  rotate_right 1
  · have hm5760 := ptsTo_four_q128_eq_bs64 (sp + 0x5760#64) .full ht64
    have hm57a0 := ptsTo_four_q128_eq_bs64 (sp + 0x57a0#64) .full hd64
    have hm5800 := ptsTo_four_q128_eq_bs64 (sp + 0x5800#64) .full ht64
    have hm5840 := ptsTo_four_q128_eq_bs64 (sp + 0x5840#64) .full hd64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm5760 hm57a0 hm5800 hm5840
    rw [hm5760, hm57a0, hm5800, hm5840]
    refine step_e2_partA
      ({ rb0 with
          x8 := 0#64, x9 := sp + 0x5760#64,
          pstate := _, fpsr := _, simd := _ })
      hsp hrsp rfl ht64 fun rbSA0 => ?_
    have ha0 : (sp + 0x5760#64) + 0x40#64 = sp + 0x57a0#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (step_e2_partB0 (sp := sp) (nextPtr := sp + 0x57a0#64)
        (R := ptsTo (sp + 0x5760#64) .full (prf6.take 64) ∗
          ptsTo (sp + 0x57a0#64) .full (prf6.drop 64) ∗
          cbdHalf1Slots sp (fun _ => 0#128) ∗
          ptsTo (sp + 0x5800#64) .full (prf6.take 64) ∗
          ptsTo (sp + 0x5840#64) .full (prf6.drop 64) ∗ R)
        ({ rb0 with x8 := 0#64, x9 := sp + 0x5760#64 })
        rbSA0 (prf6.take 64) (fun _ => 0#128) hsp hrsp hr19 rfl fun rbSB0 => ?_)
    · dsimp only; rw [ha0]; sep_perm
    refine Reaches.mono_pre ?_
      (step_e2_partA (sp := sp) (curPtr := sp + 0x57a0#64) (bs64 := prf6.drop 64)
        (R := eScratchUninit sp ∗ cbdHalf0Slots sp (hwCbd2OutVec (prf6.take 64)) ∗
          ptsTo (sp + 0x5760#64) .full (prf6.take 64) ∗
          cbdHalf1Slots sp (fun _ => 0#128) ∗
          ptsTo (sp + 0x5800#64) .full (prf6.take 64) ∗
          ptsTo (sp + 0x5840#64) .full (prf6.drop 64) ∗ R)
        ({ rb0 with
            x8 := 0x100#64, x9 := sp + 0x57a0#64, x10 := sp + 0x2ed0#64,
            x11 := sp + 0x780#64, pstate := subPState 0x100#64 0x200#64,
            fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp rfl hd64 fun rbSA1 => ?_)
    · dsimp only; sep_perm
    have ha1 : (sp + 0x57a0#64) + 0x40#64 = sp + 0x57e0#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (step_e2_partB1 (sp := sp) (nextPtr := sp + 0x57e0#64)
        (R := cbdHalf0Slots sp (hwCbd2OutVec (prf6.take 64)) ∗
          ptsTo (sp + 0x5760#64) .full (prf6.take 64) ∗
          ptsTo (sp + 0x57a0#64) .full (prf6.drop 64) ∗
          ptsTo (sp + 0x5800#64) .full (prf6.take 64) ∗
          ptsTo (sp + 0x5840#64) .full (prf6.drop 64) ∗ R)
        ({ rb0 with
            x8 := 0x100#64, x9 := sp + 0x57a0#64, x10 := sp + 0x2ed0#64,
            x11 := sp + 0x780#64, pstate := subPState 0x100#64 0x200#64,
            fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (prf6.drop 64) (fun _ => 0#128) hsp hrsp hr19 rfl fun rbSB1 => ?_)
    · rw [ha1]; sep_perm
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only; rw [← cbdHalves_eq_spPolySlots sp,
        ptsTo_split128_64 (sp + 0x5760#64) .full hp6,
        ptsTo_split128_64 (sp + 0x5800#64) .full hp6,
        show (sp + 0x5760#64) + 0x40#64 = sp + 0x57a0#64 by (rw [BitVec.add_assoc]; rfl),
        show (sp + 0x5800#64) + 0x40#64 = sp + 0x5840#64 by (rw [BitVec.add_assoc]; rfl)]
    sep_perm
  close_bupd_eqs

private theorem step_e2_all_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf6 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64)
    (hp6 : prf6.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0730#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          e2Spill30Slots sp (PolyVec128 (neonCbd2Poly16 prf6)) ∗
          ptsToUninit (sp + 0x770#64) 16 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 16 ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x7b0#64) 0x40 ∗
          uninit7f0Slots22 sp ∗ cbdUninit32 sp ∗
          ptsTo (sp + 0x5760#64) .full prf6 ∗
          ptsTo (sp + 0x5800#64) .full prf6) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ ptsToUninit (sp + 0x590#64) 0xc0 ∗
          cbd2CstSlots sp ∗ eScratchUninit sp ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗
          cbdUninit32 sp ∗ uninit5760Slots sp ∗
          ptsTo (sp + 0x5800#64) .full prf6) ∗ R) post := by
  refine Reaches.mono_pre ?_
    (step_e2_cbd2_sub (sp := sp) (prf6 := prf6)
      (R := ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ R)
      rb0 hsp hrsp hr19 hp6 fun rbS' => ?_)
  · sep_perm
  have hmerge :
      (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ eScratchUninit sp) ⊢
        (uninit590Slots34 sp ∗ ptsToUninit (sp + 0x7b0#64) 0x40) := by
    refine Entails.trans
      (Carbon.sepConj_mono (Entails.refl _) (e_to_ptsToUninit_0x1a0 sp)) ?_
    have h1 := (Carbon.ptsToUninit_add (addr := sp + 0x590#64) (m := 0xc0) (n := 0x1a0) (by decide)).symm
    have had1 : (sp + 0x590#64) + 0xc0#64 = sp + 0x650#64 := by rw [BitVec.add_assoc]; rfl
    have h2 := Carbon.ptsToUninit_add (addr := sp + 0x590#64) (m := 0x220) (n := 0x40) (by decide)
    have had2 : (sp + 0x590#64) + 0x220#64 = sp + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
    rw [had1] at h1; rw [had2] at h2
    rw [h1, h2, ptsToUninit_590_220_eq_slots sp]
    exact Entails.refl _
  refine Reaches.mono_pre ?_
    (step_e2_spill_sub (sp := sp)
      (R := ptsToUninit (sp + 0x7b0#64) 0x40 ∗
        ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)
      ({ rb0 with
          x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
          pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd })
      (PolyVec128 (neonCbd2Poly16 prf6)) hsp hrsp fun rbSp => ?_)
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ eScratchUninit sp) ∗
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn { rb0 with
          x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
          pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
        cbd2CstSlots sp ∗ spPolySlots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
        ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)) ?_
    refine Entails.trans (Carbon.sepConj_mono hmerge (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre ?_ (hNext rbSp)
  dsimp only; sep_perm

/-- Full `e2` `cbd2` + stack-spill contract (`+0x935c` -> `+0x9a8c`), producing the spilled `e2`
layout at `sp + 0x590 .. 0x7b0` and reclaiming `sp + 0x7b0 .. 0x950` and `sp + 0x2ed0 .. 0x30d0`. -/
theorem step_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf6 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64)
    (hp6 : prf6.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9a8c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗
          ptsTo (sp + 0x780#64) .full
            (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 0x10 ∗
          ptsTo (sp + 0x7a0#64) .full
            (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsToUninit (sp + 0x5760#64) 0x80 ∗
          ptsTo (sp + 0x5800#64) .full prf6 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ ptsToUninit (sp + 0x590#64) 0xc0 ∗
        ptsToUninit (sp + 0x650#64) 0x1a0 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x5760#64) 0x80 ∗
        ptsTo (sp + 0x5800#64) .full prf6 ∗ R) post := by
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6
  rw [ptsToUninit_2ed0_eq_cbdUninit32 sp, ptsToUninit_5760_eq_slots sp]
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono (Entails.refl _)
        (Carbon.sepConj_mono (Entails.refl _)
          (Carbon.sepConj_mono (ptsToUninit_0x1a0_to_e sp) (Entails.refl _))))) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ ptsToUninit (sp + 0x590#64) 0xc0 ∗
        cbd2CstSlots sp ∗ eScratchUninit sp ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗
        cbdUninit32 sp ∗ uninit5760Slots sp ∗ ptsTo (sp + 0x5800#64) .full prf6) ∗ R) ?_
  refine step_subAtom_lift_regs (e2CbdSub_loaded pl)
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_e2_all_sub rb0 hsp hrsp hr19 hp6 hDone)
    fun rbSp => ?_
  have h7b0 : (ptsToUninit (sp + 0x7b0#64) 0x40 ∗ uninit7f0Slots22 sp) =
      ptsToUninit (sp + 0x7b0#64) 0x1a0 := by
    rw [← ptsToUninit_7f0_160_eq_slots sp]
    have hm := (Carbon.ptsToUninit_add (addr := sp + 0x7b0#64) (m := 0x40) (n := 0x160) (by decide)).symm
    have had : (sp + 0x7b0#64) + 0x40#64 = sp + 0x7f0#64 := by rw [BitVec.add_assoc]; rfl
    simpa [had] using hm
  rw [e2Spill30Slots_eq_vec32SlotsFrom sp, ← ptsToUninit_2ed0_eq_cbdUninit32 sp]
  refine Reaches.bupd_left ?_ (hNext rbSp hb6 hr6)
  have hpre :
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        (regsOwn { rb0 with
          x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
          x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
          x19 := 0x600#64, x20 := sp + 0x5800#64,
          pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
        vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
        ptsToUninit (sp + 0x770#64) 16 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
        ptsToUninit (sp + 0x790#64) 16 ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
        ptsToUninit (sp + 0x7b0#64) 0x40 ∗
        uninit7f0Slots22 sp ∗ ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsTo (sp + 0x5760#64) .full prf6 ∗
        ptsTo (sp + 0x5800#64) .full prf6) ∗ R) ⊢
      ptsTo (sp + 0x5760#64) .full prf6 ∗
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 0x10 ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x5800#64) .full prf6 ∗ R) := by
    rw [← h7b0]
    sep_perm
  refine Entails.trans hpre ?_
  have h80 : (0x80 : Nat) = prf6.length := hp6.symm
  rw [h80]
  refine Entails.trans
    (Carbon.sepConj_mono (Carbon.ptsTo_uninit_of_full (sp + 0x5760#64) prf6) (Entails.refl _))
    (Entails.trans (Carbon.bupd_frame_r _ _) (Carbon.bupd_mono (by sep_perm)))

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE2
