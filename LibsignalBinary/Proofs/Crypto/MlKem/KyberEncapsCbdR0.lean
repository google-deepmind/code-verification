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
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

/-!
# Single-Iteration `rHat` AdvSIMD `cbd2` (`+0x4154 .. +0x4748`) for `neon::kyber_encapsulate` (`KyberEncapsCbdR0`)

Verifies `kyberEncapsNeonAtom` `+0x4154 .. +0x4748` (Sub-Atom `5120`): samples `neonCbd2Poly16 bs`
from `ptsTo inPtr .full bs` (`128` B) into `ptsTo (sp + 0x3250#64) .full (poly16Bytes (neonCbd2Poly16 bs))`
while saving and restoring `x8` via `[x29, #-0x48]` (`sp + 0x80d8`), preserving all hoisted
`EncBinomConsts` GPRs (`x3..x7`, `x8`, `x10..x16`, `x20..x28`, `x30`) and hoisted SIMD spill slots
`[sp + 0x6a0 .. 0x6c0)` for `Ntt1024FwdBinom.kyber_encaps_fwd_binom_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR0

open Arm64.Process (ProcessOutcome)
open Carbon (Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn sepConj_assoc subPState)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
)
open CryptoGames.MLKEM (bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (poly16Bytes bytesToPoly16_poly16Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 (
  encCbd2CstSlots encCbdScratchUninit ptsToUninit_6c0_eq_cbdScratch
  encCbdHalf0Slots encCbdHalf1Slots encCbdUninit32 encSpPolySlots
  ptsToUninit_3250_eq_cbdUninit32 encCbdHalves_eq_spPolySlots encSpPolySlots_eq_ptsTo
)

private theorem pass_hNext {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {c rest : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ r', r' = r → Reaches onExit pc (c ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (c ∗ regsOwn r ∗ rest) post := h r rfl

@[expose] def encRhatCbdBytes : List (BitVec 8) :=
  kyber_slice_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
    0x4154 0x05f4

@[expose] def encRhatCbdSubAtom : CodeAtom := subAtom 5120 encRhatCbdBytes

private theorem encRhatCbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encRhatCbdSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x4154) (len := 0x05f4)
    (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

private theorem step_enc_rhat_iter0 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (init0 : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64) (hr19 : rb0.x19 = sp + 0x3250#64)
    (hr0 : rb0.x0 = 0#64) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0x100#64, x2 := sp + 0x3250#64, x9 := curPtr + 0x40#64,
            pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encCbdHalf0Slots sp init0 ∗ ptsTo curPtr .full bs64 ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x29 := sp + 0x8120#64, x19 := sp + 0x3250#64, x0 := 0#64, x9 := curPtr } := by
    cases rb0; simp_all
  dsimp only [encRhatCbdSubAtom]; rw [hrb]
  dsimp only [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf0Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05f0
  bupd_match_state [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf0Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5120 encRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := 0x100#64, x2 := sp + 0x3250#64, x9 := curPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
      encCbdHalf0Slots sp (hwCbd2OutVec bs64) ∗
      ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encRhatCbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_rhat_iter1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (init1 : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64) (hr19 : rb0.x19 = sp + 0x3250#64)
    (hr0 : rb0.x0 = 0x100#64) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x05f4#64)
        (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := curPtr + 0x40#64,
            pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encCbdHalf1Slots sp init1 ∗ ptsTo curPtr .full bs64 ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x29 := sp + 0x8120#64, x19 := sp + 0x3250#64, x0 := 0x100#64, x9 := curPtr } := by
    cases rb0; simp_all
  dsimp only [encRhatCbdSubAtom]; rw [hrb]
  dsimp only [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf1Slots]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05f0
  bupd_match_state [encCbd2CstSlots, encCbdScratchUninit, encCbdHalf1Slots] (fun rbSB =>
    CodeAtomLoaded (subAtom 5120 encRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := curPtr + 0x40#64,
        pstate := subPState 0x200#64 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
      encCbdHalf1Slots sp (hwCbd2OutVec bs64) ∗
      ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R)
  rotate_right 1
  · sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encRhatCbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem samplePolyCbd2_size (bs : List (BitVec 8)) : (samplePolyCbd2 bs).size = 256 := by
  simp [samplePolyCbd2]

section SubCombineR
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  encCbd2CstSlots encCbdScratchUninit encCbdHalf0Slots encCbdHalf1Slots encSpPolySlots
  samplePolyCbd2 neonCbd2Poly16

private theorem step_enc_rhat_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64)
    (hr19 : rb0.x19 = sp + 0x3250#64) (hr1 : rb0.x1 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x05f4#64)
        (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
          (regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encSpPolySlots sp 0x3250 (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x80d8#64) 8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id)
      (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
        (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
          encCbdUninit32 sp ∗ ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x80d8#64) 8) ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x29 := sp + 0x8120#64, x19 := sp + 0x3250#64, x1 := inPtr } := by
    cases rb0; simp_all
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  dsimp only [encRhatCbdSubAtom]
  rw [sepConj_assoc (regsOwn rb0), ptsTo_split128_64 inPtr .full hbs, hrb]
  dsimp only [encCbdUninit32]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [encCbdHalf0Slots, encCbdHalf1Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5120 encRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
      encCbdHalf0Slots sp (fun _ => 0#128) ∗ ptsTo inPtr .full (bs.take 64) ∗
      ptsToUninit (sp + 0x80d8#64) 8 ∗
      (encCbdHalf1Slots sp (fun _ => 0#128) ∗ ptsTo (inPtr + 0x40#64) .full (bs.drop 64) ∗ R))
  rotate_right 1
  · refine step_enc_rhat_iter0
      ({ rb0 with
        x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
        pstate := _, fpsr := _, simd := _ })
      (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl ht64 fun rbSB0 => ?_
    refine Reaches.mono_pre (by dsimp only; sep_perm)
      (step_enc_rhat_iter1
        ({ rb0 with
          x0 := 0x100#64, x2 := sp + 0x3250#64, x9 := inPtr + 0x40#64, x18 := rb0.x17 + 1#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl hd64
        (R := encCbdHalf0Slots sp (hwCbd2OutVec (bs.take 64)) ∗
          ptsTo inPtr .full (bs.take 64) ∗ R) fun rbSB1 => ?_)
    have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre ?_
      (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only
    rw [hp80, ← encCbdHalves_eq_spPolySlots sp, ptsTo_split128_64 inPtr .full hbs]; sep_perm
  close_bupd_eqs

/-- Full `rHat` `cbd2` block (`kyberEncapsNeonAtom +0x4154 .. +0x4748`), preserving all hoisted
    `EncBinomConsts` GPRs (`x3..x7`, `x8`, `x10..x16`, `x20..x28`, `x30`) and `[sp + 0x6a0 .. 0x6c0)`. -/
theorem step_enc_rhat_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64)
    (hr19 : rb0.x19 = sp + 0x3250#64) (hr1 : rb0.x1 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      let inBs := poly16Bytes (neonCbd2Poly16 bs)
      inBs.length = 512 →
      (samplePolyCbd2 bs).size = 256 →
      PolyBounded16 3 (bytesToPoly16 inBs) →
      PolyRepresents (bytesToPoly16 inBs) (samplePolyCbd2 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
          ptsTo (sp + 0x3250#64) .full inBs ∗
          ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  have ⟨hb2, hrep⟩ := neonCbd2Poly16_spec hbs
  have hb3 : PolyBounded16 3 (neonCbd2Poly16 bs) :=
    ⟨hb2.1, fun i hi => ⟨by have := (hb2.2 i hi).1; omega, by have := (hb2.2 i hi).2; omega⟩⟩
  have hfsz : (samplePolyCbd2 bs).size = 256 := samplePolyCbd2_size bs
  have hconv : bytesToPoly16 (poly16Bytes (neonCbd2Poly16 bs)) = neonCbd2Poly16 bs :=
    bytesToPoly16_poly16Bytes hb2.1
  rw [ptsToUninit_6c0_eq_cbdScratch sp, ptsToUninit_3250_eq_cbdUninit32 sp]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ encCbdScratchUninit sp ∗
        encCbdUninit32 sp ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x80d8#64) 8) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x05f4)
    (encRhatCbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_enc_rhat_cbd2_sub rb0 hsp hrsp hr29 hr19 hr1 hbs hDone)
    fun rbS' => ?_
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [encSpPolySlots_eq_ptsTo sp 0x3250, ← ptsToUninit_6c0_eq_cbdScratch sp]
  exact Reaches.mono_pre (by sep_perm)
    (hNext rbS' (by simp) hfsz (hconv.symm ▸ hb3) (hconv.symm ▸ hrep))

end SubCombineR

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR0
