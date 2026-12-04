/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

/-!
# `e2` AdvSIMD `cbd2` & Stack Spill Proof for Kyber-1024 (`KyberDecapsCbdE1`)

Proves `step_kyber_e2_cbd2_and_spill` (`+0x9a2c .. +0xa158`) in `neon::kyber_decapsulate`,
producing `kyberE2SpillRegion sp (PolyVec128 (neonCbd2Poly16 prf8))` across `[sp + 0x640 .. sp + 0x860)`
and reclaiming `[sp + 0x860 .. sp + 0xa00)` (`0x1a0` B) and `[sp + 0x38e0 .. sp + 0x3ae0)` (`0x200` B)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE1

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit subPState)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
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
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64 ptsTo_four_q128_eq_bs64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at reaches_demote_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (
  fin32 kyberSpPolySlots
  kyberCbd2CstSlots kyberCbdHalf0Slots kyberCbdHalf1Slots kyberCbdUninit32
  ptsToUninit_38e0_eq_kyberCbdUninit32 kyberCbdHalves_eq_spPolySlots
  kyberEScratchUninit ptsToUninit_700_1a0_to_e e_to_ptsToUninit_700_1a0
  kyberE2Spill30Slots kyberE2SpillRegion
)

/-! ## 1. `e2` Gather & Spill Slot Decompositions -/

@[expose] def uninit8720Slots8 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x8720#64) 16 ∗ ptsToUninit (sp + 0x8730#64) 16 ∗ ptsToUninit (sp + 0x8740#64) 16 ∗ ptsToUninit (sp + 0x8750#64) 16 ∗
  ptsToUninit (sp + 0x8760#64) 16 ∗ ptsToUninit (sp + 0x8770#64) 16 ∗ ptsToUninit (sp + 0x8780#64) 16 ∗ ptsToUninit (sp + 0x8790#64) 16

@[expose] def uninit640Slots34 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x640#64) 16 ∗ ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗
  ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗
  ptsToUninit (sp + 0x800#64) 16 ∗ ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x840#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16

@[expose] def uninit8a0Slots22 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x8a0#64) 16 ∗ ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗ ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗ ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16 ∗ ptsToUninit (sp + 0x9b0#64) 16 ∗ ptsToUninit (sp + 0x9c0#64) 16 ∗ ptsToUninit (sp + 0x9d0#64) 16 ∗
  ptsToUninit (sp + 0x9e0#64) 16 ∗ ptsToUninit (sp + 0x9f0#64) 16

theorem ptsToUninit_8720_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x8720#64) 0x80 = uninit8720Slots8 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x8720 16 8 (by decide)
  change ptsToUninit (sp + 0x8720#64) 0x80 = uninitSlots sp 0x8720 16 8 at h
  rw [h]; dsimp only [uninitSlots, uninit8720Slots8]; simp only [Carbon.sepConj_emp]

theorem ptsToUninit_640_220_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x640#64) 0x220 = uninit640Slots34 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x640 16 34 (by decide)
  change ptsToUninit (sp + 0x640#64) 0x220 = uninitSlots sp 0x640 16 34 at h
  rw [h]; dsimp only [uninitSlots, uninit640Slots34]; simp only [Carbon.sepConj_emp]

theorem ptsToUninit_8a0_160_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x8a0#64) 0x160 = uninit8a0Slots22 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x8a0 16 22 (by decide)
  change ptsToUninit (sp + 0x8a0#64) 0x160 = uninitSlots sp 0x8a0 16 22 at h
  rw [h]; dsimp only [uninitSlots, uninit8a0Slots22]; simp only [Carbon.sepConj_emp]

/-! ## 2. `e2` Sub-Atom (`+0x9a2c .. +0xa158`, Length `0x072c`) -/

private def kyberE2CbdBytes : List (BitVec 8) :=
  kyber_slice_bytes% kyberDecapsNeonAtom 0x9a2c 0x072c

private theorem kyberE2CbdBytes_eq :
    kyberE2CbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x9a2c).take 0x072c := by decide +kernel

private def kyberE2CbdSubAtom : CodeAtom := subAtom 5602 kyberE2CbdBytes

private theorem kyberE2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE2CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x9a2c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x072c) kyberE2CbdBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

private def kyberE2PartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x9 := nextPtr, x10 := sp + 0x830#64, x11 := sp + 0x810#64,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

private theorem step_kyber_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn (kyberE2PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          kyberCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]
  rw [hrb]; dsimp only [kyberCbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01f4
  bupd_match_state [kyberCbd2CstSlots] (fun rbS =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn (kyberE2PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      kyberCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold kyberE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

private theorem step_kyber_e2_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64) (hr8 : rb0.x8 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x100#64, x9 := nextPtr, x10 := sp + 0x38e0#64, x11 := sp + 0x830#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn (kyberE2PartARegs rb0 rbSA sp nextPtr bs64) ∗
        kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdHalf0Slots sp init0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x38e0#64, x8 := 0#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]
  unfold kyberE2PartARegs; rw [hrb]
  dsimp only [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0610
  bupd_match_state [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0x100#64, x9 := nextPtr, x10 := sp + 0x38e0#64, x11 := sp + 0x830#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
      kyberCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_kyber_e2_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64) (hr8 : rb0.x8 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := nextPtr, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn (kyberE2PartARegs rb0 rbSA sp nextPtr bs64) ∗
        kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗ kyberCbdHalf1Slots sp init1 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x38e0#64, x8 := 0x100#64 } := by
    cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]
  unfold kyberE2PartARegs; rw [hrb]
  dsimp only [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0610
  bupd_match_state [kyberCbd2CstSlots, kyberEScratchUninit, kyberCbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := nextPtr, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
      kyberCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    exact hNext { rb0 with fpsr := _, simd := _ }
  close_bupd_eqs

private theorem step_kyber_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x072c#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          kyberE2Spill30Slots sp vecs ∗
          ptsToUninit (sp + 0x820#64) 16 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
          ptsToUninit (sp + 0x840#64) 16 ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
          uninit8a0Slots22 sp ∗ kyberCbdUninit32 sp ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0614#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ uninit640Slots34 sp ∗ kyberCbd2CstSlots sp ∗
        kyberSpPolySlots sp 0x38e0 vecs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]
  rw [hrb]; dsimp only [uninit640Slots34, kyberCbd2CstSlots, kyberSpPolySlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x072c
  bupd_match_state [kyberE2Spill30Slots, uninit8a0Slots22, kyberCbdUninit32] (fun rbSp =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      kyberE2Spill30Slots sp vecs ∗
      ptsToUninit (sp + 0x820#64) 16 ∗
      ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
      ptsToUninit (sp + 0x840#64) 16 ∗
      ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
      uninit8a0Slots22 sp ∗ kyberCbdUninit32 sp ∗ R)
  rotate_right 1
  · exact Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom]; exact Entails.refl _)
      (hNext { rb0 with pstate := _, fpsr := _, simd := _ })
  close_bupd_eqs

/-! ## 3. Combined `e2` `cbd2` & Stack Spill Contract (`+0x9a2c .. +0xa158`) -/

section SubCombine
attribute [local irreducible] kyberCbd2CstSlots kyberEScratchUninit
  kyberCbdHalf0Slots kyberCbdHalf1Slots kyberSpPolySlots kyberE2Spill30Slots uninit8a0Slots22

private theorem step_kyber_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberSpPolySlots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsTo (sp + 0x8720#64) .full prf8 ∗
          ptsTo (sp + 0x7770#64) .full prf8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
          kyberCbdUninit32 sp ∗ uninit8720Slots8 sp ∗
          ptsTo (sp + 0x7770#64) .full prf8) ∗ R) post := by
  have ht64 : (prf8.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prf8.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x38e0#64 } := by cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]
  rw [Carbon.sepConj_assoc (regsOwn rb0),
      ptsTo_split128_64 (sp + 0x7770#64) .full hp8,
      show (sp + 0x7770#64) + 0x40#64 = sp + 0x77b0#64 by (rw [BitVec.add_assoc]; rfl),
      ← ptsTo_four_q128_eq_bs64 (sp + 0x7770#64) .full ht64,
      ← ptsTo_four_q128_eq_bs64 (sp + 0x77b0#64) .full hd64, hrb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
  dsimp only [kyberCbdUninit32, uninit8720Slots8]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x00d0
  bupd_match_state [kyberCbdHalf0Slots, kyberCbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + 0x8720#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      kyberCbd2CstSlots sp ∗
      (ptsTo (sp + 0x8720#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 0)) ∗
        ptsTo (sp + 0x8730#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 16)) ∗
        ptsTo (sp + 0x8740#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 32)) ∗
        ptsTo (sp + 0x8750#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 48))) ∗
      ((ptsTo (sp + 0x8760#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 0)) ∗
          ptsTo (sp + 0x8770#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 16)) ∗
          ptsTo (sp + 0x8780#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 32)) ∗
          ptsTo (sp + 0x8790#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 48))) ∗
        kyberCbdHalf0Slots sp (fun _ => 0#128) ∗ kyberCbdHalf1Slots sp (fun _ => 0#128) ∗
        (ptsTo (sp + 0x7770#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 0)) ∗
          ptsTo (sp + 0x7780#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 16)) ∗
          ptsTo (sp + 0x7790#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 32)) ∗
          ptsTo (sp + 0x77a0#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 48))) ∗
        (ptsTo (sp + 0x77b0#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 0)) ∗
          ptsTo (sp + 0x77c0#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 16)) ∗
          ptsTo (sp + 0x77d0#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 32)) ∗
          ptsTo (sp + 0x77e0#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 48))) ∗
        kyberEScratchUninit sp ∗ R))
  rotate_right 1
  · have hm8720 := ptsTo_four_q128_eq_bs64 (sp + 0x8720#64) .full ht64
    have hm8760 := ptsTo_four_q128_eq_bs64 (sp + 0x8760#64) .full hd64
    have hm7770 := ptsTo_four_q128_eq_bs64 (sp + 0x7770#64) .full ht64
    have hm77b0 := ptsTo_four_q128_eq_bs64 (sp + 0x77b0#64) .full hd64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm8720 hm8760 hm7770 hm77b0
    rw [hm8720, hm8760, hm7770, hm77b0]
    refine step_kyber_e2_partA
      ({ rb0 with x8 := 0#64, x9 := sp + 0x8720#64, pstate := _, fpsr := _, simd := _ })
      hsp hrsp rfl ht64 fun rbSA0 => ?_
    have ha0 : (sp + 0x8720#64) + 0x40#64 = sp + 0x8760#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (step_kyber_e2_partB0 (sp := sp) (nextPtr := sp + 0x8760#64)
        (R := ptsTo (sp + 0x8720#64) .full (prf8.take 64) ∗
          ptsTo (sp + 0x8760#64) .full (prf8.drop 64) ∗
          kyberCbdHalf1Slots sp (fun _ => 0#128) ∗
          ptsTo (sp + 0x7770#64) .full (prf8.take 64) ∗
          ptsTo (sp + 0x77b0#64) .full (prf8.drop 64) ∗ R)
        ({ rb0 with x8 := 0#64, x9 := sp + 0x8720#64 })
        rbSA0 (prf8.take 64) (fun _ => 0#128) hsp hrsp hr19 rfl fun rbSB0 => ?_)
    · rw [ha0]; sep_perm
    refine Reaches.mono_pre ?_
      (step_kyber_e2_partA (sp := sp) (curPtr := sp + 0x8760#64) (bs64 := prf8.drop 64)
        (R := kyberEScratchUninit sp ∗ kyberCbdHalf0Slots sp (hwCbd2OutVec (prf8.take 64)) ∗
          ptsTo (sp + 0x8720#64) .full (prf8.take 64) ∗
          kyberCbdHalf1Slots sp (fun _ => 0#128) ∗
          ptsTo (sp + 0x7770#64) .full (prf8.take 64) ∗
          ptsTo (sp + 0x77b0#64) .full (prf8.drop 64) ∗ R)
        ({ rb0 with
            x8 := 0x100#64, x9 := sp + 0x8760#64, x10 := sp + 0x38e0#64,
            x11 := sp + 0x830#64, pstate := subPState 0x100#64 0x200#64,
            fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp rfl hd64 fun rbSA1 => ?_)
    · sep_perm
    have ha1 : (sp + 0x8760#64) + 0x40#64 = sp + 0x87a0#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (step_kyber_e2_partB1 (sp := sp) (nextPtr := sp + 0x87a0#64)
        (R := kyberCbdHalf0Slots sp (hwCbd2OutVec (prf8.take 64)) ∗
          ptsTo (sp + 0x8720#64) .full (prf8.take 64) ∗
          ptsTo (sp + 0x8760#64) .full (prf8.drop 64) ∗
          ptsTo (sp + 0x7770#64) .full (prf8.take 64) ∗
          ptsTo (sp + 0x77b0#64) .full (prf8.drop 64) ∗ R)
        ({ rb0 with
            x8 := 0x100#64, x9 := sp + 0x8760#64, x10 := sp + 0x38e0#64,
            x11 := sp + 0x830#64, pstate := subPState 0x100#64 0x200#64,
            fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (prf8.drop 64) (fun _ => 0#128) hsp hrsp hr19 rfl fun rbSB1 => ?_)
    · rw [ha1]; sep_perm
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    rw [← kyberCbdHalves_eq_spPolySlots sp,
        ptsTo_split128_64 (sp + 0x8720#64) .full hp8,
        ptsTo_split128_64 (sp + 0x7770#64) .full hp8,
        show (sp + 0x8720#64) + 0x40#64 = sp + 0x8760#64 by (rw [BitVec.add_assoc]; rfl),
        show (sp + 0x7770#64) + 0x40#64 = sp + 0x77b0#64 by (rw [BitVec.add_assoc]; rfl)]
    sep_perm
  close_bupd_eqs

private theorem step_kyber_e2_all_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x072c#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64,
            x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
            x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          kyberE2Spill30Slots sp (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsToUninit (sp + 0x820#64) 16 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 30 1 rfl))) ∗
          ptsToUninit (sp + 0x840#64) 16 ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 31 0 rfl))) ∗
          ptsToUninit (sp + 0x860#64) 0x40 ∗
          uninit8a0Slots22 sp ∗ kyberCbdUninit32 sp ∗
          ptsTo (sp + 0x8720#64) .full prf8 ∗
          ptsTo (sp + 0x7770#64) .full prf8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗
          ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          kyberCbdUninit32 sp ∗ uninit8720Slots8 sp ∗
          ptsTo (sp + 0x7770#64) .full prf8) ∗ R) post := by
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono
        (Carbon.sepConj_mono (Entails.refl _)
          (Carbon.sepConj_mono (Entails.refl _)
            (Carbon.sepConj_mono (Entails.refl _)
              (Carbon.sepConj_mono (ptsToUninit_700_1a0_to_e sp) (Entails.refl _)))))
        (Entails.refl _))) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ kyberEScratchUninit sp ∗
        kyberCbdUninit32 sp ∗ uninit8720Slots8 sp ∗ ptsTo (sp + 0x7770#64) .full prf8) ∗
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_kyber_e2_cbd2_sub rb0 hsp hrsp hr19 hp8 fun rbS' => ?_
  have hrejoin : (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ kyberEScratchUninit sp) ⊢
      (uninit640Slots34 sp ∗ ptsToUninit (sp + 0x860#64) 0x40) := by
    refine Entails.trans
      (Carbon.sepConj_mono_right (ptsToUninit (sp + 0x640#64) 0xc0) (e_to_ptsToUninit_700_1a0 sp)) ?_
    have hm1 := (uninit_split_at sp 0x640 0xc0 0x1a0).symm
    have hm2 := uninit_split_at sp 0x640 0x220 0x40
    rw [hm1, hm2, ptsToUninit_640_220_eq_slots sp]
    exact Entails.refl _
  refine Reaches.mono_pre ?_
    (step_kyber_e2_spill_sub (sp := sp)
      (R := ptsToUninit (sp + 0x860#64) 0x40 ∗ ptsTo (sp + 0x8720#64) .full prf8 ∗
        ptsTo (sp + 0x7770#64) .full prf8 ∗ R)
      ({ rb0 with
          x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
          pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd })
      (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp => ?_)
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ kyberEScratchUninit sp) ∗
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn { rb0 with
          x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
          pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
        kyberCbd2CstSlots sp ∗ kyberSpPolySlots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
        ptsTo (sp + 0x8720#64) .full prf8 ∗ ptsTo (sp + 0x7770#64) .full prf8 ∗ R)) ?_
    refine Entails.trans (Carbon.sepConj_mono hrejoin (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre ?_ (hNext rbSp)
  sep_perm

/-- Full `e2` `cbd2` + stack spill block (`+0x9a2c` -> `+0xa158`), demoting `prf8` scratch at
    `0x7770` and `0x8720` and reclaiming `[sp + 0x860 .. sp + 0xa00)` (`0x1a0` B). -/
theorem step_kyber_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf8) →
      PolyRepresents (neonCbd2Poly16 prf8) (samplePolyCbd2 prf8) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa158#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64,
            x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
            x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          kyberE2SpillRegion sp (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsToUninit (sp + 0x860#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsToUninit (sp + 0x7770#64) 0x80 ∗
          ptsToUninit (sp + 0x8720#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9a2c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x640#64) 0x260 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf8 ∗
        ptsToUninit (sp + 0x8720#64) 0x80 ∗ R) post := by
  have ⟨hb8, hr8⟩ := neonCbd2Poly16_spec hp8
  rw [uninit_split_at sp 0x640 0xc0 0x1a0,
      ptsToUninit_38e0_eq_kyberCbdUninit32 sp,
      ptsToUninit_8720_eq_slots sp]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        kyberCbdUninit32 sp ∗ uninit8720Slots8 sp ∗ ptsTo (sp + 0x7770#64) .full prf8) ∗ R) ?_
  refine step_subAtom_lift_regs (kyberE2CbdSub_loaded pl)
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_kyber_e2_all_sub rb0 hsp hrsp hr19 hp8 hDone)
    fun rbSp => ?_
  rw [← ptsToUninit_8a0_160_eq_slots sp, ← ptsToUninit_38e0_eq_kyberCbdUninit32 sp]
  refine reaches_demote_ptsTo (addr := sp + 0x8720#64) (bs := prf8) (n := 0x80) hp8
    (by sep_frame; exact .rfl) ?_
  refine reaches_demote_ptsTo (addr := sp + 0x7770#64) (bs := prf8) (n := 0x80) hp8
    (by sep_frame; exact .rfl) ?_
  have hm860 : (ptsToUninit (sp + 0x860#64) 0x40 ∗ ptsToUninit (sp + 0x8a0#64) 0x160) =
      ptsToUninit (sp + 0x860#64) 0x1a0 := (uninit_split_at sp 0x860 0x40 0x160).symm
  refine Reaches.mono_pre ?_ (hNext rbSp hb8 hr8)
  dsimp only [kyberE2SpillRegion]
  sep_rw [hm860]
  sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE1
