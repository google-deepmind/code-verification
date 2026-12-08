/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine

/-!
# `sHat` & `eHat` NEON `cbd2` Steppers (`FromSeedCbd`)

Collapsed `AutoCbdEngine` / `hwCbd2PartA` + `Fin 2` `partB` steppers for both `sHat`
(`+0x37f8 .. +0x3dd0`, `step_cbd2S`) and `eHat` (`+0x500c .. +0x55e4`, `step_cbd2E`) in
`generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs SimdRegs Reaches
  ptsTo ptsToUninit regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom cbd2CstSlots vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbdCstNtt cbd2CstSlots_eq_ntt_dec cbdScratch23Uninit ptsToUninit_eq_cbdScratch23
  cbdPoly32Slots_eq_poly32Bytes reaches_with_vecSlots reaches_restore_vecSlots
  reaches_poly32_to_cbdUninit32 cbdSPartARegs cbdEPartARegs cbd_two_halves_dq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext cbdUninit32 cbdHalfSlots cbdPoly32Slots cbd2CstSlotsDec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

/-! ## 1. `sHat` NEON `cbd2` (`+0x37f8 .. +0x3dd0`, Sub-Atom `99201`) -/

private def subCbd2SBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
    0x37f8 0x5d8

def subCbd2S : CodeAtom := subAtom 99201 subCbd2SBytes

private theorem step_cbd2S_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + 0x01b4#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn (cbdSPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x9 := curPtr } := by
    cases rb0; simp_all
  dsimp only [subCbd2S]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 99201 subCbd2SBytes) plSub ∗
      regsOwn (cbdSPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdSPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
private theorem step_cbd2S_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64)
    (hr19 : rb0.x19 = sp + 0x4410#64) (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x4410 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x4410 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x01b4#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn (cbdSPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x4410 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  let x3In := BitVec.ofNat 64 (0x100 * half.val)
  let x3Out := BitVec.ofNat 64 (0x100 * (half.val + 1))
  let dstOff := 0x4410 + 0x100 * half.val
  rcases fin2_cases half with rfl | rfl
  all_goals
    dsimp only [x3In, x3Out, dstOff, Nat.reduceMul, Nat.reduceAdd] at *
    have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x19 := sp + 0x4410#64, x3 := x3In } := by
      cases rb0; simp_all [x3In]
    dsimp only [subCbd2S]; unfold cbdSPartARegs; rw [hrb]
    dsimp only [x3In, cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlots, Nat.reduceAdd]
    ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d4
    bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlots] (fun rbSB =>
      CodeAtomLoaded (subAtom 99201 subCbd2SBytes) plSub ∗
        regsOwn { rb0 with
          x3 := x3Out, x5 := sp + BitVec.ofNat 64 dstOff, x9 := nextPtr,
          pstate := subPState x3Out 0x200#64, simd := rbSB.simd } ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp dstOff (hwCbd2OutVec bs64) ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
    rotate_right 1
    · dsimp only [x3Out, dstOff, Nat.mul_zero, Nat.add_zero,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      sym_branch hbr
      dsimp only [subCbd2S, Nat.reduceEqDiff, ↓reduceIte] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; exact Entails.refl _
    close_bupd_eqs

private theorem step_cbd2S_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr19 : rb0.x19 = sp + 0x4410#64)
    (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x4410 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x4410 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x4410 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_cbd2S_partA (dq := dq) (oldX8 := oldX8)
      (R := cbdScratch23Uninit sp 0x600 ∗ cbdHalfSlots sp (0x4410 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_cbd2S_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr19 hr3 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombineS
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_cbd2S_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr4 : rb0.x4 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2S.id + 0x0090#64)
        (CodeAtomLoaded subCbd2S plSub ∗
          regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x4410 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x4410 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2S.id)
      (CodeAtomLoaded subCbd2S plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x4410 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x4 := inPtr } := by cases rb0; simp_all
  dsimp only [subCbd2S]; rw [hrb]; unfold cbdUninit32
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 99201 subCbd2SBytes) plSub ∗
      regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x4410 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x4410 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [subCbd2S]; exact Entails.refl _
  close_bupd_eqs

/-- Complete `sHat` `cbd2` (`+0x37f8 .. +0x3dd0`): zeroes `sp + 0x4410 .. 0x4610` and runs both
`64`-byte half-iterations to produce `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))`. -/
theorem step_cbd2S {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x19 : rb.x19 = sp + 0x4410#64) (hrb_x4 : rb.x4 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3dd0#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x4510#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes zInit) ∗ Frame) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_restore_vecSlots (sp := sp) (f := s23) 0x600 0 23 (by decide) ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_poly32_to_cbdUninit32 (sp := sp) 0x4410 (by decide) (z := zInit) ?_)
  rw [cbd2CstSlots_eq_ntt_dec sp, show (16 * 23 : Nat) = 0x170 from rfl,
      ptsToUninit_eq_cbdScratch23 sp 0x600]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := cbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdUninit32 sp 0x4410 ∗ ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗ Frame)
      subCbd2S rfl generateKeypairAtom_len (by decide +kernel) fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x770) (Scratch := cbdScratch23Uninit sp 0x600)
      (ExtraIn := ptsTo (sp + 0x7508#64) .full (leBytes64 old7508))
      (ExtraOut := ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8))
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      (mkInit := fun rbH => { rb with x2 := rb.x1 + 1#64, x3 := 0#64, x9 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x4410#64, x9 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x4510#64, x9 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_cbd2S_zero rb hsp16 hrb_sp hrb_x4 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_cbd2S_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (oldX8 := old7508) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0#64, x9 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x19 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_cbd2S_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (oldX8 := rb.x8) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x4410#64,
                     x9 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x19 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subCbd2S rfl hlink (endOff := 0x3dd0) (by decide)
    (P' := cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
      cbdPoly32Slots sp 0x4410 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ cbdCstNtt sp ∗ Frame) ?_
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x600, cbdPoly32Slots_eq_poly32Bytes sp 0x4410]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_with_vecSlots (sp := sp) 0x600 23 (by decide) (by decide) fun s23' => ?_)
  refine Reaches.mono_pre ?_ (hcont rb1'.simd s23')
  rw [cbd2CstSlots_eq_ntt_dec sp]; sep_perm

end SubCombineS

/-! ## 2. `eHat` NEON `cbd2` (`+0x500c .. +0x55e4`, Sub-Atom `99202`) -/

private def subCbd2EBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
    0x500c 0x5d8

def subCbd2E : CodeAtom := subAtom 99202 subCbd2EBytes

private theorem step_cbd2E_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + 0x01b4#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn (cbdEPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x0090#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x9 := curPtr } := by
    cases rb0; simp_all
  dsimp only [subCbd2E]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 99202 subCbd2EBytes) plSub ∗
      regsOwn (cbdEPartARegs rb0 rbS (sp + 0x720#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x770 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdEPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
private theorem step_cbd2E_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64)
    (hr20 : rb0.x20 = sp + 0x2730#64) (hr18 : rb0.x18 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x2730 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x2730 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x01b4#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x720#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x2730 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  let x18In := BitVec.ofNat 64 (0x100 * half.val)
  let x18Out := BitVec.ofNat 64 (0x100 * (half.val + 1))
  let dstOff := 0x2730 + 0x100 * half.val
  rcases fin2_cases half with rfl | rfl
  all_goals
    dsimp only [x18In, x18Out, dstOff, Nat.reduceMul, Nat.reduceAdd] at *
    have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x7550#64, x20 := sp + 0x2730#64, x18 := x18In } := by
      cases rb0; simp_all [x18In]
    dsimp only [subCbd2E]; unfold cbdEPartARegs; rw [hrb]
    dsimp only [x18In, cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlots, Nat.reduceAdd]
    ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d4
    bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlots] (fun rbSB =>
      CodeAtomLoaded (subAtom 99202 subCbd2EBytes) plSub ∗
        regsOwn { rb0 with
          x18 := x18Out, x2 := sp + BitVec.ofNat 64 dstOff, x9 := nextPtr,
          pstate := subPState x18Out 0x200#64, simd := rbSB.simd } ∗
        cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp dstOff (hwCbd2OutVec bs64) ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R)
    rotate_right 1
    · dsimp only [x18Out, dstOff, Nat.mul_zero, Nat.add_zero,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      sym_branch hbr
      dsimp only [subCbd2E, Nat.reduceEqDiff, ↓reduceIte] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; exact Entails.refl _
    close_bupd_eqs

private theorem step_cbd2E_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x7550#64) (hr20 : rb0.x20 = sp + 0x2730#64)
    (hr18 : rb0.x18 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x2730 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
          cbdHalfSlots sp (0x2730 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id + 0x0090#64)
      (CodeAtomLoaded subCbd2E plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdHalfSlots sp (0x2730 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 oldX8) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_cbd2E_partA (dq := dq) (oldX8 := oldX8)
      (R := cbdScratch23Uninit sp 0x600 ∗ cbdHalfSlots sp (0x2730 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_cbd2E_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr20 hr18 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombineE
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_cbd2E_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr1 : rb0.x1 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subCbd2E.id + 0x0090#64)
        (CodeAtomLoaded subCbd2E plSub ∗
          regsOwn { rb0 with x0 := rb0.x17 + 1#64, x18 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x2730 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x2730 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subCbd2E.id)
      (CodeAtomLoaded subCbd2E plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x2730 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x1 := inPtr } := by cases rb0; simp_all
  dsimp only [subCbd2E]; rw [hrb]; unfold cbdUninit32
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 99202 subCbd2EBytes) plSub ∗
      regsOwn { rb0 with x0 := rb0.x17 + 1#64, x18 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x2730 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x2730 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [subCbd2E]; exact Entails.refl _
  close_bupd_eqs

/-- Complete `eHat` `cbd2` (`+0x500c .. +0x55e4`): zeroes `sp + 0x2730 .. 0x2930` and runs both
`64`-byte half-iterations to produce `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))`. -/
theorem step_cbd2E {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x7550#64)
    (hrb_x20 : rb.x20 = sp + 0x2730#64) (hrb_x1 : rb.x1 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x55e4#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗
       cbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes zInit) ∗ Frame) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_restore_vecSlots (sp := sp) (f := s23) 0x600 0 23 (by decide) ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_poly32_to_cbdUninit32 (sp := sp) 0x2730 (by decide) (z := zInit) ?_)
  rw [cbd2CstSlots_eq_ntt_dec sp, show (16 * 23 : Nat) = 0x170 from rfl,
      ptsToUninit_eq_cbdScratch23 sp 0x600]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := cbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
        cbdUninit32 sp 0x2730 ∗ ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗ Frame)
      subCbd2E rfl generateKeypairAtom_len (by decide +kernel) fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x770) (Scratch := cbdScratch23Uninit sp 0x600)
      (ExtraIn := ptsTo (sp + 0x7508#64) .full (leBytes64 old7508))
      (ExtraOut := ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8))
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      (mkInit := fun rbH => { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x0 := rb.x17 + 1#64, x18 := 0x100#64, x2 := sp + 0x2730#64, x9 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64, x9 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_cbd2E_zero rb hsp16 hrb_sp hrb_x1 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_cbd2E_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (oldX8 := old7508) (R := R'')
          ({ rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x20 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_cbd2E_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (oldX8 := rb.x8) (R := R'')
          ({ rb with x0 := rb.x17 + 1#64, x18 := 0x100#64, x2 := sp + 0x2730#64,
                     x9 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x20 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subCbd2E rfl hlink (endOff := 0x55e4) (by decide)
    (P' := cbd2CstSlotsDec sp 0x770 ∗ cbdScratch23Uninit sp 0x600 ∗
      cbdPoly32Slots sp 0x2730 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ cbdCstNtt sp ∗ Frame) ?_
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x600, cbdPoly32Slots_eq_poly32Bytes sp 0x2730]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_with_vecSlots (sp := sp) 0x600 23 (by decide) (by decide) fun s23' => ?_)
  refine Reaches.mono_pre ?_ (hcont rb1'.simd s23')
  rw [cbd2CstSlots_eq_ntt_dec sp]; sep_perm

end SubCombineE

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd
