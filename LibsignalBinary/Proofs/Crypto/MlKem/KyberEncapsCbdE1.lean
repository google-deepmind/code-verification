/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

/-!
# `e2` AdvSIMD `cbd2` & 32-Vector Spill (`+0x60c0 .. +0x67ec`) for `neon::kyber_encapsulate` (`KyberEncapsCbdE1`)

Verifies `kyberEncapsNeonAtom` `+0x60c0 .. +0x67ec` (Sub-Atom `5101`): copies `prf8` (`128` B) from
`[spF + 0x70e0 .. 0x7160)` to `[spF + 0x8010 .. 0x8090)`, samples `e2` via two 64-byte halves of
AdvSIMD `cbd2` into `[spF + 0x3250 .. 0x3450)`, spills all 32 vectors of `e2` to
`[spF + 0x5d0 .. 0x7d0)`, and sets `(x0, x1, x2, x21) = (spF + 0x70e0, 0, 0x800, spF + 0x70e0)` for
the subsequent `u` accumulator `memset` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE1

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn sepConj_assoc subPState)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2PartA hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64 ptsTo_four_q128_eq_bs64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 (
  encCbd2CstSlots encCbdScratchUninit ptsToUninit_6c0_eq_cbdScratch
  encCbdHalf0Slots encCbdHalf1Slots encCbdUninit32 encSpPolySlots
  ptsToUninit_3250_eq_cbdUninit32 encCbdHalves_eq_spPolySlots encSpPolySlots_eq_polyVecSlots
)

private theorem pass_hNext {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c rest : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ r', r' = r → Reaches onExit pc (c ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (c ∗ regsOwn r ∗ rest) post := h r rfl

@[expose] def uninit8010Slots (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x8010#64) 16 ∗ ptsToUninit (sp + 0x8020#64) 16 ∗
  ptsToUninit (sp + 0x8030#64) 16 ∗ ptsToUninit (sp + 0x8040#64) 16 ∗
  ptsToUninit (sp + 0x8050#64) 16 ∗ ptsToUninit (sp + 0x8060#64) 16 ∗
  ptsToUninit (sp + 0x8070#64) 16 ∗ ptsToUninit (sp + 0x8080#64) 16

@[expose] def uninit5d0Slots32 (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗ ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x600#64) 16 ∗
  ptsToUninit (sp + 0x610#64) 16 ∗ ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗ ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗ ptsToUninit (sp + 0x740#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗ ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗
  ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ ptsToUninit (sp + 0x7c0#64) 16

private theorem ptsToUninit_8010_eq_slots (sp : BitVec 64) :
    ptsToUninit (sp + 0x8010#64) 0x80 = uninit8010Slots sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x8010 16 8 (by decide)
  change ptsToUninit (sp + 0x8010#64) 0x80 = uninitSlots sp 0x8010 16 8 at h
  rw [h]; dsimp only [uninitSlots, uninit8010Slots]; simp only [Carbon.sepConj_emp]

private theorem ptsToUninit_5d0_eq_slots32 (sp : BitVec 64) :
    ptsToUninit (sp + 0x5d0#64) 0x200 = uninit5d0Slots32 sp := by
  have h := ptsToUninit_eq_uninitSlots sp 0x5d0 16 32 (by decide)
  change ptsToUninit (sp + 0x5d0#64) 0x200 = uninitSlots sp 0x5d0 16 32 at h
  rw [h]; dsimp only [uninitSlots, uninit5d0Slots32]; simp only [Carbon.sepConj_emp]

@[expose] def encE2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x60c0 0x072c

@[expose] def encE2CbdSubAtom : CodeAtom := subAtom 5101 encE2CbdBytes

private theorem encE2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encE2CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x60c0) (len := 0x072c)
    (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

private def encE2PartARegs (rb0 rbS : MachineRegs) (sp nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x9 := nextPtr, x10 := sp + 0x7f0#64, x11 := sp + 0x7d0#64,
    pstate := rbS.pstate, fpsr := rbS.fpsr,
    simd := { rbS.simd with
      v7 := hi1, v15 := ah0, v19 := hi0, v23 := ah1, v24 := lo0,
      v27 := 0x00030003000300030003000300030003#128, v28 := lo1 } }

private theorem step_enc_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded encE2CbdSubAtom plSub ∗
          regsOwn (encE2PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
          encCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded encE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [encE2CbdSubAtom]; rw [hrb]; dsimp only [encCbd2CstSlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01f4
  bupd_match_state [encCbd2CstSlots] (fun rbS =>
    CodeAtomLoaded (subAtom 5101 encE2CbdBytes) plSub ∗
      regsOwn (encE2PartARegs rb0 rbS sp (curPtr + 0x40#64) bs64) ∗
      encCbd2CstSlots sp ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold encE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

private theorem step_enc_e2_partB0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init0 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x3250#64) (hr8 : rb0.x8 = 0#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded encE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x100#64, x9 := nextPtr, x10 := sp + 0x3250#64, x11 := sp + 0x7f0#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded encE2CbdSubAtom plSub ∗
        regsOwn (encE2PartARegs rb0 rbSA sp nextPtr bs64) ∗
        encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf0Slots sp init0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x3250#64, x8 := 0#64 } := by
    cases rb0; simp_all
  dsimp only [encE2CbdSubAtom]; unfold encE2PartARegs; rw [hrb]
  dsimp only [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0610
  bupd_match_state [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5101 encE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0x100#64, x9 := nextPtr, x10 := sp + 0x3250#64, x11 := sp + 0x7f0#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e2_partB1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (init1 : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x3250#64) (hr8 : rb0.x8 = 0x100#64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded encE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := nextPtr, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded encE2CbdSubAtom plSub ∗
        regsOwn (encE2PartARegs rb0 rbSA sp nextPtr bs64) ∗
        encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf1Slots sp init1 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x3250#64, x8 := 0x100#64 } := by
    cases rb0; simp_all
  dsimp only [encE2CbdSubAtom]; unfold encE2PartARegs; rw [hrb]
  dsimp only [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0610
  bupd_match_state [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5101 encE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := nextPtr, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗ encCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x072c#64)
        (CodeAtomLoaded encE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          encSpPolySlots sp 0x5d0 vecs ∗ encCbdUninit32 sp ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x0614#64)
      (CodeAtomLoaded encE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ uninit5d0Slots32 sp ∗ encSpPolySlots sp 0x3250 vecs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [encE2CbdSubAtom]; rw [hrb]; dsimp only [uninit5d0Slots32, encSpPolySlots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x072c
  bupd_match_state [encSpPolySlots, encCbdUninit32] (fun rbSp =>
    CodeAtomLoaded (subAtom 5101 encE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      encSpPolySlots sp 0x5d0 vecs ∗ encCbdUninit32 sp ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombineE2
attribute [local irreducible]
  encCbd2CstSlots encCbdScratchUninit encCbdHalf0Slots encCbdHalf1Slots encSpPolySlots polyVecSlots

private theorem step_enc_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x3250#64) (hp8 : prf8.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded encE2CbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id)
      (CodeAtomLoaded encE2CbdSubAtom plSub ∗
        (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdUninit32 sp ∗ uninit8010Slots sp ∗ ptsTo (sp + 0x70e0#64) .full prf8) ∗ R) post := by
  have ht64 : (prf8.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prf8.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + 0x3250#64 } := by cases rb0; simp_all
  dsimp only [encE2CbdSubAtom]
  rw [sepConj_assoc (regsOwn rb0),
      ptsTo_split128_64 (sp + 0x70e0#64) .full hp8,
      show (sp + 0x70e0#64) + 0x40#64 = sp + 0x7120#64 by (rw [BitVec.add_assoc]; rfl),
      ← ptsTo_four_q128_eq_bs64 (sp + 0x70e0#64) .full ht64,
      ← ptsTo_four_q128_eq_bs64 (sp + 0x7120#64) .full hd64, hrb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
  dsimp only [encCbdUninit32, uninit8010Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x00d0
  bupd_match_state [encCbdHalf0Slots, encCbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5101 encE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + 0x8010#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      encCbd2CstSlots sp ∗
      (ptsTo (sp + 0x8010#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 0)) ∗
        ptsTo (sp + 0x8020#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 16)) ∗
        ptsTo (sp + 0x8030#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 32)) ∗
        ptsTo (sp + 0x8040#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 48))) ∗
      ((ptsTo (sp + 0x8050#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 0)) ∗
          ptsTo (sp + 0x8060#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 16)) ∗
          ptsTo (sp + 0x8070#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 32)) ∗
          ptsTo (sp + 0x8080#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 48))) ∗
        encCbdHalf0Slots sp (fun _ => 0#128) ∗ encCbdHalf1Slots sp (fun _ => 0#128) ∗
        (ptsTo (sp + 0x70e0#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 0)) ∗
          ptsTo (sp + 0x70f0#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 16)) ∗
          ptsTo (sp + 0x7100#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 32)) ∗
          ptsTo (sp + 0x7110#64) .full (leBytes128 (word128OfBytesLE (prf8.take 64) 48))) ∗
        (ptsTo (sp + 0x7120#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 0)) ∗
          ptsTo (sp + 0x7130#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 16)) ∗
          ptsTo (sp + 0x7140#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 32)) ∗
          ptsTo (sp + 0x7150#64) .full (leBytes128 (word128OfBytesLE (prf8.drop 64) 48))) ∗
        encCbdScratchUninit sp ∗ R))
  rotate_right 1
  · have hm8010 := ptsTo_four_q128_eq_bs64 (sp + 0x8010#64) .full ht64
    have hm8050 := ptsTo_four_q128_eq_bs64 (sp + 0x8050#64) .full hd64
    have hm70e0 := ptsTo_four_q128_eq_bs64 (sp + 0x70e0#64) .full ht64
    have hm7120 := ptsTo_four_q128_eq_bs64 (sp + 0x7120#64) .full hd64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm8010 hm8050 hm70e0 hm7120
    rw [hm8010, hm8050, hm70e0, hm7120]
    refine step_enc_e2_partA
      ({ rb0 with
        x8 := 0#64, x9 := sp + 0x8010#64, pstate := _, fpsr := _, simd := _ })
      hsp hrsp rfl ht64 fun rbSA0 => ?_
    have ha0 : (sp + 0x8010#64) + 0x40#64 = sp + 0x8050#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre (by dsimp only; rw [ha0]; sep_perm)
      (step_enc_e2_partB0 (sp := sp) (nextPtr := sp + 0x8050#64)
        (R := ptsTo (sp + 0x8010#64) .full (prf8.take 64) ∗ ptsTo (sp + 0x8050#64) .full (prf8.drop 64) ∗
          encCbdHalf1Slots sp (fun _ => 0#128) ∗
          ptsTo (sp + 0x70e0#64) .full (prf8.take 64) ∗ ptsTo (sp + 0x7120#64) .full (prf8.drop 64) ∗ R)
        ({ rb0 with x8 := 0#64, x9 := sp + 0x8010#64 })
        rbSA0 (prf8.take 64) (fun _ => 0#128) hsp hrsp hr19 rfl fun rbSB0 => ?_)
    refine Reaches.mono_pre (by dsimp only; sep_perm)
      (step_enc_e2_partA (sp := sp) (curPtr := sp + 0x8050#64) (bs64 := prf8.drop 64)
        (R := encCbdScratchUninit sp ∗ encCbdHalf0Slots sp (hwCbd2OutVec (prf8.take 64)) ∗
          ptsTo (sp + 0x8010#64) .full (prf8.take 64) ∗ encCbdHalf1Slots sp (fun _ => 0#128) ∗
          ptsTo (sp + 0x70e0#64) .full (prf8.take 64) ∗ ptsTo (sp + 0x7120#64) .full (prf8.drop 64) ∗ R)
        ({ rb0 with
          x8 := 0x100#64, x9 := sp + 0x8050#64, x10 := sp + 0x3250#64, x11 := sp + 0x7f0#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        hsp hrsp rfl hd64 fun rbSA1 => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (step_enc_e2_partB1 (sp := sp) (nextPtr := (sp + 0x8050#64) + 0x40#64)
        (R := encCbdHalf0Slots sp (hwCbd2OutVec (prf8.take 64)) ∗
          ptsTo (sp + 0x8010#64) .full (prf8.take 64) ∗ ptsTo (sp + 0x8050#64) .full (prf8.drop 64) ∗
          ptsTo (sp + 0x70e0#64) .full (prf8.take 64) ∗ ptsTo (sp + 0x7120#64) .full (prf8.drop 64) ∗ R)
        ({ rb0 with
          x8 := 0x100#64, x9 := sp + 0x8050#64, x10 := sp + 0x3250#64, x11 := sp + 0x7f0#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        rbSA1 (prf8.drop 64) (fun _ => 0#128) hsp hrsp hr19 rfl fun rbSB1 => ?_)
    have ha1 : (sp + 0x8050#64) + 0x40#64 = sp + 0x8090#64 := by rw [BitVec.add_assoc]; rfl
    have hm8010_all : (ptsTo (sp + 0x8010#64) .full (prf8.take 64) ∗
        ptsTo (sp + 0x8050#64) .full (prf8.drop 64)) = ptsTo (sp + 0x8010#64) .full prf8 := by
      have h := ptsTo_split128_64 (sp + 0x8010#64) .full hp8
      rw [show (sp + 0x8010#64) + 0x40#64 = sp + 0x8050#64 by rw [BitVec.add_assoc]; rfl] at h
      exact h.symm
    have hm70e0_all : (ptsTo (sp + 0x70e0#64) .full (prf8.take 64) ∗
        ptsTo (sp + 0x7120#64) .full (prf8.drop 64)) = ptsTo (sp + 0x70e0#64) .full prf8 := by
      have h := ptsTo_split128_64 (sp + 0x70e0#64) .full hp8
      rw [show (sp + 0x70e0#64) + 0x40#64 = sp + 0x7120#64 by rw [BitVec.add_assoc]; rfl] at h
      exact h.symm
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only
    rw [ha1, ← encCbdHalves_eq_spPolySlots sp, ← hm8010_all, ← hm70e0_all]; sep_perm
  close_bupd_eqs

/-- Steps `kyberEncapsNeonAtom` `+0x60c0 .. +0x67ec`: samples `e2` via NEON `cbd2` from `prf8` at
    `sp + 0x70e0` and spills all 32 vectors of `e2` to `[sp + 0x5d0 .. 0x7d0)`. -/
theorem step_enc_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x3250#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbOut : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf8) →
      PolyRepresents (neonCbd2Poly16 prf8) (samplePolyCbd2 prf8) →
      rbOut.sp = sp → rbOut.x0 = sp + 0x70e0#64 → rbOut.x1 = 0#64 → rbOut.x2 = 0x800#64 →
      rbOut.x20 = rb0.x20 → rbOut.x21 = sp + 0x70e0#64 → rbOut.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x67ec#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rbOut ∗
          polyVecSlots (sp + 0x5d0#64) .full (neonCbd2Poly16 prf8) ∗
          ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          ptsTo (sp + 0x70e0#64) .full prf8 ∗ ptsTo (sp + 0x8010#64) .full prf8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb0 ∗
        ptsToUninit (sp + 0x5d0#64) 0x280 ∗ encCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗
        ptsTo (sp + 0x70e0#64) .full prf8 ∗ ptsToUninit (sp + 0x8010#64) 0x80 ∗ R) post := by
  have ⟨hb8, hr8⟩ := neonCbd2Poly16_spec hp8
  have h5d0_pre : ptsToUninit (sp + 0x5d0#64) 0x280 =
      (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ encCbdScratchUninit sp) := by
    rw [sp_uninit_split sp 0x5d0 0xf0 0x190, ptsToUninit_6c0_eq_cbdScratch sp]
  have h5d0_mid : (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ encCbdScratchUninit sp) =
      (uninit5d0Slots32 sp ∗ ptsToUninit (sp + 0x7d0#64) 0x80) := by
    rw [← h5d0_pre, sp_uninit_split sp 0x5d0 0x200 0x80, ptsToUninit_5d0_eq_slots32 sp]
  rw [h5d0_pre, ptsToUninit_3250_eq_cbdUninit32 sp, ptsToUninit_8010_eq_slots sp]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encCbdUninit32 sp ∗ uninit8010Slots sp ∗ ptsTo (sp + 0x70e0#64) .full prf8 ∗
        ptsToUninit (sp + 0x5d0#64) 0xf0) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x072c)
    (ExitPre := fun rbSp =>
      regsOwn { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64,
        x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
        x21 := sp + 0x70e0#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      encSpPolySlots sp 0x5d0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗ encCbdUninit32 sp ∗
      ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
      ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8)
    (encE2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => ?_) fun rbSp => ?_
  · refine Reaches.mono_pre (by dsimp only [encE2CbdSubAtom]; sep_perm)
      (step_enc_e2_cbd2_sub rb0 hsp hrsp hr19 hp8
        (R := ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ R') fun rbMid => ?_)
    have hpre_sp :
        (CodeAtomLoaded encE2CbdSubAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)) ∗
          (regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
            pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8) ∗
          (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ R')) ⊢
        (CodeAtomLoaded encE2CbdSubAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)) ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
            pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
          uninit5d0Slots32 sp ∗ encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          (ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
            ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8 ∗ R')) := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ encCbdScratchUninit sp) ∗
          (CodeAtomLoaded encE2CbdSubAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)) ∗
            regsOwn { rb0 with
              x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
              pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
            encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
            encCbd2CstSlots sp ∗
            ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8 ∗ R')) ?_
      rw [h5d0_mid]; sep_perm
    refine Reaches.mono_pre hpre_sp
      (step_enc_e2_spill_sub _ (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp => ?_)
    exact Reaches.mono_pre (by dsimp only [encE2CbdSubAtom]; sep_perm) (hDone rbSp)
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    rw [encSpPolySlots_eq_polyVecSlots sp 0x5d0, ← ptsToUninit_3250_eq_cbdUninit32 sp]
    let rbOut : MachineRegs := { rb0 with
      x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64,
      x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
      x21 := sp + 0x70e0#64,
      pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd }
    exact Reaches.mono_pre (by sep_perm) (hNext rbOut hb8 hr8 hrsp rfl rfl rfl rfl rfl rfl)

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE1
