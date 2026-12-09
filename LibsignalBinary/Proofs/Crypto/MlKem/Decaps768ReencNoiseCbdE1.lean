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
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# ML-KEM-768 Decaps `e1` & `e2` AdvSIMD `cbd2` & Spill Proofs (`Decaps768ReencNoiseCbdE1`)

Proves the 3-iteration `e1[0..2]` `cbd2` loop `step_e1_cbd2_loop` (`+0x8c3c .. +0x92e4`) and
the `e2` `cbd2` + stack-spill contract `step_e2_cbd2_and_spill` (`+0x935c .. +0x9a8c`) in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateNeonAtom vec32ToBytes vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (decaps_bytes_len cbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  uninit_split_off cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34
  ptsToUninit_eq_cbdUninit8 ptsToUninit_eq_cbdUninit22
  ptsToUninit_eq_cbdUninit32 ptsToUninit_eq_cbdUninit34
  cbdHalfSlots cbdPoly32Slots cbdSpill30Slots cbdPairsUninit cbdPairsPts
  cbdSpill30Slots_eq_vec32SlotsFrom cbdPairsUninit_eq_ptsToUninit cbdPairsPts_eq_ptsTo_vec32
  cbd2CstSlotsDec cbdEScratch26Uninit ptsToUninit_eq_cbdEScratch26)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (cbd_e1_loop3_generic)

private theorem cbd2CstSlots_eq_dec (sp : BitVec 64) :
    cbd2CstSlots sp = cbd2CstSlotsDec sp 0x7f0 := rfl

/-! ## 1. `e1[0..2]` 3-Iteration AdvSIMD `cbd2` Loop (`+0x8c3c .. +0x92e4`, Sub-Atom `311`) -/

private def e1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8c3c 0x06a8

private def e1CbdSubAtom : CodeAtom := subAtom 311 e1CbdBytes

private theorem e1CbdBytes_eq :
    e1CbdBytes = (decapsulateNeonAtom.bytes.drop 0x8c3c).take 0x06a8 := by decide +kernel

private theorem e1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e1CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) e1CbdBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide +kernel)

mk_cbd_e1_steps step_e1_partA step_e1_partB step_e1_half
  step_e1_copy step_e1_zero
  e1CbdSubAtom e1CbdBytes 311
  cbd2CstSlotsDec 0x7f0 cbdEScratch26Uninit 0x650
  0x2ed0 0x5160 0x5800 0x780 0x760 x20 3 2

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlots cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_e1_body step_e1_iter
  step_e1_zero step_e1_half step_e1_copy
  e1CbdSubAtom cbd2CstSlotsDec 0x7f0 cbdEScratch26Uninit 0x650
  0x2ed0 0x5160 0x5800 0x780 x20 3 2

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
  rw [cbd2CstSlots_eq_dec sp, ptsToUninit_eq_cbdEScratch26 sp 0x650, ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
      cbdPairsUninit_eq_ptsToUninit sp 0x5160, cbdPairsUninit_eq_ptsToUninit sp 0x5360,
      cbdPairsUninit_eq_ptsToUninit sp 0x5560]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗ cbdUninit32 sp 0x2ed0 ∗
        cbdPairsUninit sp 0x5160 ∗ cbdPairsUninit sp 0x5360 ∗ cbdPairsUninit sp 0x5560 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5) ∗
      (ptsToUninit (sp + 0x7b0#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
        x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗ cbdUninit32 sp 0x2ed0 ∗
      cbdPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
      cbdPairsPts sp 0x5360 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x5560 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
      ptsTo (sp + 0x5900#64) .full prf5)
    (e1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop3_generic (code := e1CbdSubAtom) (stagOff := 0x2ed0) (dstBase := 0x5160)
        (prfBase := 0x5800) (x13A := 0x780) (Cst := cbd2CstSlotsDec sp 0x7f0)
        (Scratch := cbdEScratch26Uninit sp 0x650) rb0 hp3 hp4 hp5
        (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
          step_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_ptsTo_vec32 sp 0x5160, cbdPairsPts_eq_ptsTo_vec32 sp 0x5360,
        cbdPairsPts_eq_ptsTo_vec32 sp 0x5560, ← ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
        ← cbd2CstSlots_eq_dec sp]
    have h650 : (ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
        ptsToUninit (sp + 0x650#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x650).symm
    refine Reaches.mono_pre ?_ (hNext rbS' hb3 hr3 hb4 hr4 hb5 hr5)
    rw [← h650]; sep_perm

end SubCombineE1

/-! ## 2. `e2` AdvSIMD `cbd2` & Stack Spill (`+0x935c .. +0x9a8c`, Sub-Atom `312`) -/

private def e2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x935c 0x0730

private def e2CbdSubAtom : CodeAtom := subAtom 312 e2CbdBytes

private theorem e2CbdBytes_eq :
    e2CbdBytes = (decapsulateNeonAtom.bytes.drop 0x935c).take 0x0730 := by decide +kernel

private theorem e2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e2CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0730) e2CbdBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide +kernel)

mk_cbd_e2_steps step_e2_partA step_e2_partB step_e2_half
  e2CbdSubAtom e2CbdBytes 312
  cbd2CstSlotsDec 0x7f0 cbdEScratch26Uninit 0x650
  0x2ed0 0x780 0x760 0x00d0 0x01f4 0x0610 0x0614

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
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
          cbdSpill30Slots sp 0x590 vecs ∗
          ptsToUninit (sp + 0x770#64) 16 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 16 ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
          cbdUninit22 sp 0x7f0 ∗ cbdUninit32 sp 0x2ed0 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0614#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdUninit34 sp 0x590 ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        cbdPoly32Slots sp 0x2ed0 vecs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [e2CbdSubAtom]; rw [hrb]
  dsimp only [cbdUninit34, cbdUninit32, cbd2CstSlotsDec, cbdPoly32Slots, Nat.reduceAdd]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0730
  bupd_match_state [cbdSpill30Slots, cbdUninit22, cbdUninit32] (fun rbSp =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      cbdSpill30Slots sp 0x590 vecs ∗
      ptsToUninit (sp + 0x770#64) 16 ∗
      ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
      ptsToUninit (sp + 0x790#64) 16 ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
      cbdUninit22 sp 0x7f0 ∗ cbdUninit32 sp 0x2ed0 ∗ R)
  rotate_right 1
  · exact Reaches.mono_pre (by dsimp only [e2CbdSubAtom]; exact Entails.refl _)
      (hNext { rb0 with pstate := _, fpsr := _, simd := _ })
  close_bupd_eqs

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlots cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdSpill30Slots
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34 hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e2_zero_comb step_e2_zero step_e2_cbd2_sub step_e2_half
  e2CbdSubAtom e2CbdBytes 312
  cbd2CstSlotsDec 0x7f0 cbdEScratch26Uninit 0x650
  0x2ed0 0x780 0x5800 0x5760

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
  have h590_mid : (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
      (cbdUninit34 sp 0x590 ∗ ptsToUninit (sp + 0x7b0#64) 0x40) := by
    have h650 : (ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
        ptsToUninit (sp + 0x650#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x650).symm
    rw [h650, show (0x650 : Nat) = 0x590 + 0xc0 from rfl,
        ← uninit_split_off sp 0x590 0xc0 0x1a0,
        show (0xc0 + 0x1a0 : Nat) = 0x220 + 0x40 from rfl,
        uninit_split_off sp 0x590 0x220 0x40, ptsToUninit_eq_cbdUninit34 sp 0x590]
  rw [cbd2CstSlots_eq_dec sp, ptsToUninit_eq_cbdEScratch26 sp 0x650, ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
      ptsToUninit_eq_cbdUninit8 sp 0x5760]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗
        ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x0730)
    (ExitPre := fun rbSp =>
      regsOwn { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      cbdSpill30Slots sp 0x590 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      ptsToUninit (sp + 0x770#64) 16 ∗
      ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
      ptsToUninit (sp + 0x790#64) 16 ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
      ptsToUninit (sp + 0x7b0#64) 0x40 ∗ cbdUninit22 sp 0x7f0 ∗ cbdUninit32 sp 0x2ed0 ∗
      ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6)
    (e2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
  · refine Reaches.mono_pre (by try dsimp only [e2CbdSubAtom]; sep_perm)
      (@step_e2_cbd2_sub _ _ rb0 _ _
        (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ R') _
        hsp hrsp hr19 hp6 fun rbMid => ?_)
    let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre ?_
      (step_e2_spill_sub
        (R := ptsToUninit (sp + 0x7b0#64) 0x40 ∗ ptsTo (sp + 0x5760#64) .full prf6 ∗
          ptsTo (sp + 0x5800#64) .full prf6 ∗ R')
        rbMid' (PolyVec128 (neonCbd2Poly16 prf6)) hsp hrsp fun rbSp =>
        Reaches.mono_pre (by dsimp only [e2CbdSubAtom, rbMid']; sep_perm) (hDone rbSp))
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) ∗ _) ?_
    rw [h590_mid]; sep_perm
  · rw [cbdSpill30Slots_eq_vec32SlotsFrom sp 0x590, ← ptsToUninit_eq_cbdUninit22 sp 0x7f0,
        ← ptsToUninit_eq_cbdUninit32 sp 0x2ed0]
    have hm7b0 : (ptsToUninit (sp + 0x7b0#64) 0x40 ∗ ptsToUninit (sp + 0x7f0#64) 0x160) =
        ptsToUninit (sp + 0x7b0#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (uninit_split_off sp 0x7b0 0x40 0x160).symm
    refine Reaches.mono_pre (by rw [← hm7b0]; sep_perm : _ ⊢
      ptsTo (sp + 0x5760#64) .full prf6 ∗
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
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)) ?_
    refine Reaches.bupd_left
      ((AtomSep.sepConj_mono_left _
        (by simpa [hp6] using AtomSep.ptsTo_uninit_of_full (sp + 0x5760#64) prf6)).trans
        (AtomSep.bupd_frame_r _ _)) ?_
    exact Reaches.mono_pre (by sep_perm) (hNext rbSp hb6 hr6)

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1
