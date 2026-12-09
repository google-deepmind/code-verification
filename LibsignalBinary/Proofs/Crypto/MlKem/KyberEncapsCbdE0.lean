/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# `e1[0..3]` & `e2` AdvSIMD `cbd2` Proofs for `neon::kyber_encapsulate` (`KyberEncapsCbdE0`)

Exports `encCbd2CstSlots` (`[spF + 0x850 .. 0x9b0)`), the 4-iteration `e1[0..3]` `cbd2` loop
`step_enc_e1_cbd2_loop` (`+0x599c .. +0x6044`), and the `e2` `cbd2` + 32-vector spill
`step_enc_e2_cbd2_and_spill` (`+0x60c0 .. +0x67ec`) via `AutoCbdEngine` + `AutoCbdMacros`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0

open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  pass_hNext uninit_split_off
  cbdUninit8 cbdUninit32 ptsToUninit_eq_cbdUninit8 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPairsUninit cbdPairsPts
  cbdPoly32Slots_eq_polyVecSlots cbdPairsUninit_eq_ptsToUninit cbdPairsPts_eq_polyVecSlots
  cbd2CstSlotsEnc cbd2CstSlotsEnc_to_uninit cbdScratch25Uninit ptsToUninit_eq_cbdScratch25)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (cbd_e1_loop4_generic)

/-! ## 1. Spilled `cbd2` `.rodata` Constants (`[sp + 0x850 .. 0x9b0)`) -/

@[expose] def encCbd2CstSlots (sp : BitVec 64) : SepProp := cbd2CstSlotsEnc sp 0x850

theorem encCbd2CstSlots_to_uninit (sp : BitVec 64) :
    encCbd2CstSlots sp ⊢ |==> ptsToUninit (sp + 0x850#64) 0x160 :=
  cbd2CstSlotsEnc_to_uninit sp 0x850

/-! ## 2. `e1[0..3]` 4-Iteration AdvSIMD `cbd2` Loop (`+0x599c .. +0x6044`, Sub-Atom `5100`) -/

@[expose] def encE1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x599c 0x06a8

@[expose] def encE1CbdSubAtom : CodeAtom := subAtom 5100 encE1CbdBytes

private theorem encE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x599c) (len := 0x06a8)
    (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

mk_cbd_e1_steps step_enc_e1_partA step_enc_e1_partB step_enc_e1_half
  step_enc_e1_copy step_enc_e1_zero
  encE1CbdSubAtom encE1CbdBytes 5100
  cbd2CstSlotsEnc 0x850 cbdScratch25Uninit 0x6c0
  0x3250 0x68c0 0x70e0 0x7f0 0x7d0 x21 4 3

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts polyVecSlots hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_enc_e1_body step_enc_e1_iter
  step_enc_e1_zero step_enc_e1_half step_enc_e1_copy
  encE1CbdSubAtom cbd2CstSlotsEnc 0x850 cbdScratch25Uninit 0x6c0
  0x3250 0x68c0 0x70e0 0x7f0 x21 4 3

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`kyberEncapsNeonAtom +0x599c .. +0x6044`). -/
theorem step_enc_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x70e0#64)
    (hr19 : rb0.x19 = sp + 0x68c0#64) (hr21 : rb0.x21 = sp + 0x3250#64)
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
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6044#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x72e0#64, x10 := 4#64, x11 := sp + 0x6ec0#64,
            x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          polyVecSlots (sp + 0x68c0#64) .full (neonCbd2Poly16 prf4) ∗
          polyVecSlots (sp + 0x6ac0#64) .full (neonCbd2Poly16 prf5) ∗
          polyVecSlots (sp + 0x6cc0#64) .full (neonCbd2Poly16 prf6) ∗
          polyVecSlots (sp + 0x6ec0#64) .full (neonCbd2Poly16 prf7) ∗
          ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
          ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗
        ptsToUninit (sp + 0x68c0#64) 0x200 ∗ ptsToUninit (sp + 0x6ac0#64) 0x200 ∗
        ptsToUninit (sp + 0x6cc0#64) 0x200 ∗ ptsToUninit (sp + 0x6ec0#64) 0x200 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4; have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6; have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_eq_cbdScratch25 sp 0x6c0, ptsToUninit_eq_cbdUninit32 sp 0x3250,
      cbdPairsUninit_eq_ptsToUninit sp 0x68c0, cbdPairsUninit_eq_ptsToUninit sp 0x6ac0,
      cbdPairsUninit_eq_ptsToUninit sp 0x6cc0, cbdPairsUninit_eq_ptsToUninit sp 0x6ec0]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗ cbdUninit32 sp 0x3250 ∗
        cbdPairsUninit sp 0x68c0 ∗ cbdPairsUninit sp 0x6ac0 ∗
        cbdPairsUninit sp 0x6cc0 ∗ cbdPairsUninit sp 0x6ec0 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x72e0#64, x10 := 4#64, x11 := sp + 0x6ec0#64,
        x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗ cbdUninit32 sp 0x3250 ∗
      cbdPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      cbdPairsPts sp 0x6cc0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      cbdPairsPts sp 0x6ec0 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
      ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
      ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7)
    (encE1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [encE1CbdSubAtom, encCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop4_generic (code := encE1CbdSubAtom) (stagOff := 0x3250) (dstBase := 0x68c0)
        (prfBase := 0x70e0) (x13A := 0x7f0) (Cst := cbd2CstSlotsEnc sp 0x850)
        (Scratch := cbdScratch25Uninit sp 0x6c0) rb0 hp4 hp5 hp6 hp7
        (fun iter rb bs Rf hsp' h19' _ h21' h8' h9' hbs' =>
          step_enc_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h21'.trans hr21) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [encE1CbdSubAtom, encCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_polyVecSlots sp 0x68c0, cbdPairsPts_eq_polyVecSlots sp 0x6ac0,
        cbdPairsPts_eq_polyVecSlots sp 0x6cc0, cbdPairsPts_eq_polyVecSlots sp 0x6ec0,
        ← ptsToUninit_eq_cbdScratch25 sp 0x6c0, ← ptsToUninit_eq_cbdUninit32 sp 0x3250]
    exact Reaches.mono_pre (by sep_perm) (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)

end SubCombineE1

/-! ## 3. `e2` AdvSIMD `cbd2` & 32-Vector Spill (`+0x60c0 .. +0x67ec`, Sub-Atom `5101`) -/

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

mk_cbd_e2_steps step_enc_e2_partA step_enc_e2_partB step_enc_e2_half
  encE2CbdSubAtom encE2CbdBytes 5101
  cbd2CstSlotsEnc 0x850 cbdScratch25Uninit 0x6c0
  0x3250 0x7f0 0x7d0 0x00d0 0x01f4 0x0610 0x0614

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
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
          cbdPoly32Slots sp 0x5d0 vecs ∗ cbdUninit32 sp 0x3250 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2CbdSubAtom.id + 0x0614#64)
      (CodeAtomLoaded encE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdUninit32 sp 0x5d0 ∗ cbdPoly32Slots sp 0x3250 vecs ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [encE2CbdSubAtom]; rw [hrb]; dsimp only [cbdUninit32, cbdPoly32Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x072c
  bupd_match_state [cbdPoly32Slots, cbdUninit32] (fun rbSp =>
    CodeAtomLoaded (subAtom 5101 encE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      cbdPoly32Slots sp 0x5d0 vecs ∗ cbdUninit32 sp 0x3250 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32 cbdUninit8 polyVecSlots
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e2_zero_comb step_enc_e2_zero step_enc_e2_cbd2_sub step_enc_e2_half
  encE2CbdSubAtom encE2CbdBytes 5101
  cbd2CstSlotsEnc 0x850 cbdScratch25Uninit 0x6c0
  0x3250 0x7f0 0x70e0 0x8010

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
      (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ cbdScratch25Uninit sp 0x6c0) := by
    rw [show (0x280 : Nat) = 0xf0 + 0x190 from rfl, uninit_split_off sp 0x5d0 0xf0 0x190,
        ptsToUninit_eq_cbdScratch25 sp 0x6c0]
  have h5d0_mid : (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ cbdScratch25Uninit sp 0x6c0) =
      (cbdUninit32 sp 0x5d0 ∗ ptsToUninit (sp + 0x7d0#64) 0x80) := by
    rw [← h5d0_pre, show (0x280 : Nat) = 0x200 + 0x80 from rfl,
        uninit_split_off sp 0x5d0 0x200 0x80, ptsToUninit_eq_cbdUninit32 sp 0x5d0]
  rw [h5d0_pre, ptsToUninit_eq_cbdUninit32 sp 0x3250, ptsToUninit_eq_cbdUninit8 sp 0x8010]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdUninit32 sp 0x3250 ∗ cbdUninit8 sp 0x8010 ∗ ptsTo (sp + 0x70e0#64) .full prf8 ∗
        ptsToUninit (sp + 0x5d0#64) 0xf0) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x072c)
    (ExitPre := fun rbSp =>
      regsOwn { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64,
        x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
        x21 := sp + 0x70e0#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      cbdPoly32Slots sp 0x5d0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗ cbdUninit32 sp 0x3250 ∗
      ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
      ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8)
    (encE2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
  · refine Reaches.mono_pre (by try dsimp only [encE2CbdSubAtom, encCbd2CstSlots]; sep_perm)
      (@step_enc_e2_cbd2_sub _ _ rb0 _ _
        (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ R') _
        hsp hrsp hr19 hp8 fun rbMid => ?_)
    let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre ?_
      (step_enc_e2_spill_sub
        (R := ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
          ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8 ∗ R')
        rbMid' (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp =>
        Reaches.mono_pre (by dsimp only [encE2CbdSubAtom, rbMid']; sep_perm) (hDone rbSp))
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ cbdScratch25Uninit sp 0x6c0) ∗ _) ?_
    rw [h5d0_mid]; dsimp only [encCbd2CstSlots]; sep_perm
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    rw [cbdPoly32Slots_eq_polyVecSlots sp 0x5d0, ← ptsToUninit_eq_cbdUninit32 sp 0x3250]
    let rbOut : MachineRegs := { rb0 with
      x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64,
      x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
      x21 := sp + 0x70e0#64,
      pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd }
    exact Reaches.mono_pre (by sep_perm) (hNext rbOut hb8 hr8 hrsp rfl rfl rfl rfl rfl rfl)

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0
