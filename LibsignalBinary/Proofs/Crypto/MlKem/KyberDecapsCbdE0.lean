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
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# Kyber-1024 Decaps `e1` & `e2` AdvSIMD `cbd2` & Spill Proofs (`KyberDecapsCbdE0`)

Exports `kyberCbd2CstSlots`, `kyberE2Spill30Slots`, `kyberE2SpillRegion`, the 4-iteration
`e1[0..3]` `cbd2` loop `step_kyber_e1_cbd2_loop` (`+0x92f8 .. +0x99a0`), and the `e2` `cbd2` +
stack-spill contract `step_kyber_e2_cbd2_and_spill` (`+0x9a2c .. +0xa158`) in
`neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32ToBytes vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (reaches_demote_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  uninit_split_off cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34
  ptsToUninit_eq_cbdUninit8 ptsToUninit_eq_cbdUninit22
  ptsToUninit_eq_cbdUninit32 ptsToUninit_eq_cbdUninit34
  cbdHalfSlots cbdPoly32Slots cbdSpill30Slots cbdPairsUninit cbdPairsPts
  cbdSpill30Slots_eq_vec32SlotsFrom cbdPairsUninit_eq_ptsToUninit cbdPairsPts_eq_ptsTo_vec32
  cbd2CstSlotsDec cbdEScratch26Uninit ptsToUninit_eq_cbdEScratch26)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (cbd_e1_loop4_generic)

/-! ## 1. Spilled `cbd2` `.rodata` Constants & `e2` Spill Region -/

@[expose] def fin32 (k l : Nat) (h : 32 - k = l + 1) : Fin 32 := ⟨k, Nat.lt_of_sub_eq_succ h⟩

/-- The 22 spilled `16`-byte `.rodata` `cbd2` constants at `[sp + 0x8a0 .. sp + 0xa00)`. -/
@[expose] def kyberCbd2CstSlots (sp : BitVec 64) : SepProp := cbd2CstSlotsDec sp 0x8a0

/-- The 30 contiguous spilled `e2` vectors at `[sp + 0x640 .. sp + 0x820)`. -/
@[expose] def kyberE2Spill30Slots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  cbdSpill30Slots sp 0x640 vecs

theorem kyberE2Spill30Slots_eq_vec32SlotsFrom (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    kyberE2Spill30Slots sp vecs = vec32SlotsFrom (sp + 0x640#64) .full vecs 0 30 :=
  cbdSpill30Slots_eq_vec32SlotsFrom sp 0x640 vecs

/-- Complete 32-vector `e2` spill bundle across `[sp + 0x640 .. sp + 0x860)`. -/
@[expose] def kyberE2SpillRegion (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  kyberE2Spill30Slots sp vecs ∗
  ptsToUninit (sp + 0x820#64) 16 ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl)))

/-! ## 2. `e1[0..3]` 4-Iteration AdvSIMD `cbd2` Loop (`+0x92f8 .. +0x99a0`, Sub-Atom `5601`) -/

private def kyberE1CbdBytes : List (BitVec 8) :=
  kyber_slice_bytes% kyberDecapsNeonAtom 0x92f8 0x06a8

private theorem kyberE1CbdBytes_eq :
    kyberE1CbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x92f8).take 0x06a8 := by decide +kernel

private def kyberE1CbdSubAtom : CodeAtom := subAtom 5601 kyberE1CbdBytes

private theorem kyberE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) kyberE1CbdBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

mk_cbd_e1_steps step_kyber_e1_partA step_kyber_e1_partB step_kyber_e1_half
  step_kyber_e1_copy step_kyber_e1_zero
  kyberE1CbdSubAtom kyberE1CbdBytes 5601
  cbd2CstSlotsDec 0x8a0 cbdEScratch26Uninit 0x700
  0x38e0 0x6f50 0x7770 0x830 0x810 x20 4 3

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_kyber_e1_body step_kyber_e1_iter
  step_kyber_e1_zero step_kyber_e1_half step_kyber_e1_copy
  kyberE1CbdSubAtom cbd2CstSlotsDec 0x8a0 cbdEScratch26Uninit 0x700
  0x38e0 0x6f50 0x7770 0x830 x20 4 3

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`+0x92f8` -> `+0x99a0`). -/
theorem step_kyber_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x7770#64)
    (hr19 : rb0.x19 = sp + 0x6f50#64) (hr20 : rb0.x20 = sp + 0x38e0#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      PolyBounded16 2 (neonCbd2Poly16 prf7) →
      PolyRepresents (neonCbd2Poly16 prf7) (samplePolyCbd2 prf7) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x99a0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
            x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsTo (sp + 0x6f50#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x7150#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x7350#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf6))) ∗
          ptsTo (sp + 0x7550#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf7))) ∗
          ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
          ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsToUninit (sp + 0x6f50#64) 0x200 ∗ ptsToUninit (sp + 0x7150#64) 0x200 ∗
        ptsToUninit (sp + 0x7350#64) 0x200 ∗ ptsToUninit (sp + 0x7550#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4; have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6; have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_eq_cbdEScratch26 sp 0x700, ptsToUninit_eq_cbdUninit32 sp 0x38e0,
      cbdPairsUninit_eq_ptsToUninit sp 0x6f50, cbdPairsUninit_eq_ptsToUninit sp 0x7150,
      cbdPairsUninit_eq_ptsToUninit sp 0x7350, cbdPairsUninit_eq_ptsToUninit sp 0x7550]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗ cbdUninit32 sp 0x38e0 ∗
        cbdPairsUninit sp 0x6f50 ∗ cbdPairsUninit sp 0x7150 ∗
        cbdPairsUninit sp 0x7350 ∗ cbdPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7) ∗
      (ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
        x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗ cbdUninit32 sp 0x38e0 ∗
      cbdPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      cbdPairsPts sp 0x7350 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      cbdPairsPts sp 0x7550 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
      ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
      ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7)
    (kyberE1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop4_generic (code := kyberE1CbdSubAtom) (stagOff := 0x38e0) (dstBase := 0x6f50)
        (prfBase := 0x7770) (x13A := 0x830) (Cst := cbd2CstSlotsDec sp 0x8a0)
        (Scratch := cbdEScratch26Uninit sp 0x700) rb0 hp4 hp5 hp6 hp7
        (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
          step_kyber_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_ptsTo_vec32 sp 0x6f50, cbdPairsPts_eq_ptsTo_vec32 sp 0x7150,
        cbdPairsPts_eq_ptsTo_vec32 sp 0x7350, cbdPairsPts_eq_ptsTo_vec32 sp 0x7550,
        ← ptsToUninit_eq_cbdUninit32 sp 0x38e0]
    have h700 : (ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) =
        ptsToUninit (sp + 0x700#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x700).symm
    refine Reaches.mono_pre ?_ (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)
    rw [← h700]; sep_perm

end SubCombineE1

/-! ## 3. `e2` AdvSIMD `cbd2` & Stack Spill (`+0x9a2c .. +0xa158`, Sub-Atom `5602`) -/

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

mk_cbd_e2_steps step_kyber_e2_partA step_kyber_e2_partB step_kyber_e2_half
  kyberE2CbdSubAtom kyberE2CbdBytes 5602
  cbd2CstSlotsDec 0x8a0 cbdEScratch26Uninit 0x700
  0x38e0 0x830 0x810 0x00d0 0x01f4 0x0610 0x0614

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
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
          cbdSpill30Slots sp 0x640 vecs ∗
          ptsToUninit (sp + 0x820#64) 16 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
          ptsToUninit (sp + 0x840#64) 16 ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
          cbdUninit22 sp 0x8a0 ∗ cbdUninit32 sp 0x38e0 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0614#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdUninit34 sp 0x640 ∗ cbd2CstSlotsDec sp 0x8a0 ∗
        cbdPoly32Slots sp 0x38e0 vecs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]; rw [hrb]
  dsimp only [cbdUninit34, cbdUninit32, cbd2CstSlotsDec, cbdPoly32Slots, Nat.reduceAdd]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x072c
  bupd_match_state [cbdSpill30Slots, cbdUninit22, cbdUninit32] (fun rbSp =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      cbdSpill30Slots sp 0x640 vecs ∗
      ptsToUninit (sp + 0x820#64) 16 ∗
      ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
      ptsToUninit (sp + 0x840#64) 16 ∗
      ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
      cbdUninit22 sp 0x8a0 ∗ cbdUninit32 sp 0x38e0 ∗ R)
  rotate_right 1
  · exact Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom]; exact Entails.refl _)
      (hNext { rb0 with pstate := _, fpsr := _, simd := _ })
  close_bupd_eqs

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdSpill30Slots
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34 hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e2_zero_comb step_kyber_e2_zero step_kyber_e2_cbd2_sub step_kyber_e2_half
  kyberE2CbdSubAtom kyberE2CbdBytes 5602
  cbd2CstSlotsDec 0x8a0 cbdEScratch26Uninit 0x700
  0x38e0 0x830 0x7770 0x8720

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
  have h640_pre : ptsToUninit (sp + 0x640#64) 0x260 =
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) := by
    rw [show (0x260 : Nat) = 0xc0 + 0x1a0 from rfl, uninit_split_off sp 0x640 0xc0 0x1a0,
        show (0x640 + 0xc0 : Nat) = 0x700 from rfl, ptsToUninit_eq_cbdEScratch26 sp 0x700]
  have h640_mid : (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) =
      (cbdUninit34 sp 0x640 ∗ ptsToUninit (sp + 0x860#64) 0x40) := by
    rw [← h640_pre, show (0x260 : Nat) = 0x220 + 0x40 from rfl,
        uninit_split_off sp 0x640 0x220 0x40, ptsToUninit_eq_cbdUninit34 sp 0x640]
  rw [h640_pre, ptsToUninit_eq_cbdUninit32 sp 0x38e0, ptsToUninit_eq_cbdUninit8 sp 0x8720]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗ ptsTo (sp + 0x7770#64) .full prf8 ∗
        ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x072c)
    (ExitPre := fun rbSp =>
      regsOwn { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64,
        x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
        x20 := sp + 0x7770#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      cbdSpill30Slots sp 0x640 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
      ptsToUninit (sp + 0x820#64) 16 ∗
      ptsTo (sp + 0x830#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 30 1 rfl))) ∗
      ptsToUninit (sp + 0x840#64) 16 ∗
      ptsTo (sp + 0x850#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 31 0 rfl))) ∗
      ptsToUninit (sp + 0x860#64) 0x40 ∗ cbdUninit22 sp 0x8a0 ∗ cbdUninit32 sp 0x38e0 ∗
      ptsTo (sp + 0x8720#64) .full prf8 ∗ ptsTo (sp + 0x7770#64) .full prf8)
    (kyberE2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
  · refine Reaches.mono_pre (by try dsimp only [kyberE2CbdSubAtom, kyberCbd2CstSlots]; sep_perm)
      (@step_kyber_e2_cbd2_sub _ _ rb0 _ _
        (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ R') _
        hsp hrsp hr19 hp8 fun rbMid => ?_)
    let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre ?_
      (step_kyber_e2_spill_sub
        (R := ptsToUninit (sp + 0x860#64) 0x40 ∗ ptsTo (sp + 0x8720#64) .full prf8 ∗
          ptsTo (sp + 0x7770#64) .full prf8 ∗ R')
        rbMid' (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp =>
        Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom, rbMid']; sep_perm) (hDone rbSp))
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) ∗ _) ?_
    rw [h640_mid]; sep_perm
  · rw [← ptsToUninit_eq_cbdUninit22 sp 0x8a0, ← ptsToUninit_eq_cbdUninit32 sp 0x38e0]
    refine reaches_demote_ptsTo (addr := sp + 0x8720#64) (bs := prf8) (n := 0x80) hp8
      (by sep_frame; exact .rfl) ?_
    refine reaches_demote_ptsTo (addr := sp + 0x7770#64) (bs := prf8) (n := 0x80) hp8
      (by sep_frame; exact .rfl) ?_
    have hm860 : (ptsToUninit (sp + 0x860#64) 0x40 ∗ ptsToUninit (sp + 0x8a0#64) 0x160) =
        ptsToUninit (sp + 0x860#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (uninit_split_off sp 0x860 0x40 0x160).symm
    refine Reaches.mono_pre ?_ (hNext rbSp hb8 hr8)
    dsimp only [kyberE2SpillRegion, kyberE2Spill30Slots]
    sep_rw [hm860]; sep_perm

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0
