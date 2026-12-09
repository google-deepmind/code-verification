/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd

/-!
# Single-Iteration `sHat` NEON `cbd2` (`KyberKeyGenNoiseSCbd`)

Proves `kg_noiseS_cbd_ok : KgNoiseSCbdSpec` for `+0x3b4c .. +0x4124` (`0x5d8` B, 374 instructions)
of `kyberKeyGenNeonAtom` using `AutoCbdEngine` and `FromSeedCbdBase`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs Reaches
  ptsTo ptsToUninit regsOwn subPState sepConj_mono sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  reaches_enter_named_subAtom reaches_exit_named_subAtom poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbd2CstSlotsLitDec cbd2CstSlotsLitDec_eq_dec cbdScratch23Uninit ptsToUninit_eq_cbdScratch23
  cbdPoly32Slots_eq_poly32Bytes cbdKgSPartARegs cbd_two_halves_dq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSLoopHdrOff kgNoiseSPostCbdOff KgSLoopInv KgNoiseSCbdSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbd2CstSlotsDec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def subKgCbd2SBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x3b4c 0x5d8

private def subKgCbd2S : CodeAtom := subAtom 99211 subKgCbd2SBytes

private def kgCbdCstNtt (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128)

private theorem kgCbd2CstSlots_eq_ntt_dec (sp : BitVec 64) :
    kgCbd2CstSlots sp = (kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0) := by
  rw [← cbd2CstSlotsLitDec_eq_dec sp 0x7f0]
  dsimp only [kgCbd2CstSlots, kgCbdCstNtt, cbd2CstSlotsLitDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [AtomSep.sepConj_assoc]

private theorem step_kg_cbd2S_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64) (hr10 : rb0.x10 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x01b4#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn (cbdKgSPartARegs rb0 rbS (sp + 0x7a0#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        ptsTo curPtr dq bs64 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x63a0#64, x10 := curPtr } := by
    cases rb0; simp_all
  dsimp only [subKgCbd2S]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 99211 subKgCbd2SBytes) plSub ∗
      regsOwn (cbdKgSPartARegs rb0 rbS (sp + 0x7a0#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdKgSPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
private theorem step_kg_cbd2S_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64)
    (hr20 : rb0.x20 = sp + 0x0950#64) (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x0950 + 0x100 * half.val), x10 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlots sp (0x0950 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x6358#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x01b4#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn (cbdKgSPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp (0x0950 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  let x3In := BitVec.ofNat 64 (0x100 * half.val)
  let x3Out := BitVec.ofNat 64 (0x100 * (half.val + 1))
  let dstOff := 0x0950 + 0x100 * half.val
  rcases fin2_cases half with rfl | rfl
  all_goals
    dsimp only [x3In, x3Out, dstOff, Nat.reduceMul, Nat.reduceAdd] at *
    have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x63a0#64, x20 := sp + 0x0950#64, x3 := x3In } := by
      cases rb0; simp_all [x3In]
    dsimp only [subKgCbd2S]; unfold cbdKgSPartARegs; rw [hrb]
    dsimp only [x3In, cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlots, Nat.reduceAdd]
    ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d4
    bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfSlots] (fun rbSB =>
      CodeAtomLoaded (subAtom 99211 subKgCbd2SBytes) plSub ∗
        regsOwn { rb0 with
          x3 := x3Out, x5 := sp + BitVec.ofNat 64 dstOff, x10 := nextPtr,
          pstate := subPState x3Out 0x200#64, simd := rbSB.simd } ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp dstOff (hwCbd2OutVec bs64) ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
    rotate_right 1
    · dsimp only [x3Out, dstOff, Nat.mul_zero, Nat.add_zero,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      sym_branch hbr
      dsimp only [subKgCbd2S, Nat.reduceEqDiff, ↓reduceIte] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; exact Entails.refl _
    close_bupd_eqs

private theorem step_kg_cbd2S_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64) (hr20 : rb0.x20 = sp + 0x0950#64)
    (hr3 : rb0.x3 = BitVec.ofNat 64 (0x100 * half.val)) (hr10 : rb0.x10 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with
            x3 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x5 := sp + BitVec.ofNat 64 (0x0950 + 0x100 * half.val), x10 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlots sp (0x0950 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x0090#64)
      (CodeAtomLoaded subKgCbd2S plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp (0x0950 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_cbd2S_partA (dq := dq)
      (R := cbdScratch23Uninit sp 0x680 ∗ cbdHalfSlots sp (0x0950 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr10 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_kg_cbd2S_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr20 hr3 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombine
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kg_cbd2S_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr4 : rb0.x4 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2S.id + 0x0090#64)
        (CodeAtomLoaded subKgCbd2S plSub ∗
          regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x10 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x0950 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x0950 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2S.id)
      (CodeAtomLoaded subKgCbd2S plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x0950 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x4 := inPtr } := by cases rb0; simp_all
  dsimp only [subKgCbd2S]; rw [hrb]; unfold cbdUninit32
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 99211 subKgCbd2SBytes) plSub ∗
      regsOwn { rb0 with x2 := rb0.x1 + 1#64, x3 := 0#64, x10 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x0950 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x0950 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [subKgCbd2S]; exact Entails.refl _
  close_bupd_eqs

/-- Discharges `KgNoiseSCbdSpec` (`+0x3b4c → +0x4124`). -/
theorem kg_noiseS_cbd_ok : KgNoiseSCbdSpec := by
  constructor
  intro onExit pl _hpl sp prfPtr outPtr idx dq bs rb R post
    hbs hsp16 _hsp_bnd _hprf_bnd hinv hx1 hx4 hx9 hcont
  dsimp only [kgNoiseSLoopHdrOff, kgNoiseSPostCbdOff] at hcont ⊢
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  have hctx : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl := by
    conv => lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    exact sepConj_mono (ctx_kyberKeyGenNeon pl) (Entails.refl _)
  refine Reaches.mono_pre (by
    exact (by sep_perm : _ ⊢ KyberKeyGenLoadedCtx pl ∗ _).trans
      ((sepConj_mono hctx (Entails.refl _)).trans (by sep_perm))) ?_
  rw [kgCbd2CstSlots_eq_ntt_dec sp, ptsToUninit_eq_cbdScratch23 sp 0x680,
      ptsToUninit_eq_cbdUninit32 sp 0x0950]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := KyberKeyGenLoadedCtx pl ∗ kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        cbdScratch23Uninit sp 0x680 ∗ cbdUninit32 sp 0x0950 ∗
        ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      subKgCbd2S rfl kyberKeyGenNeonAtom_len (by decide +kernel) fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x7f0) (Scratch := cbdScratch23Uninit sp 0x680)
      (ExtraIn := ptsToUninit (sp + 0x6358#64) 8) (ExtraOut := ptsToUninit (sp + 0x6358#64) 8)
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ kgCbdCstNtt sp ∗ R)
      (mkInit := fun rbH => { rb with x2 := rb.x1 + 1#64, x3 := 0#64, x10 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x0950#64, x10 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64, x10 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_kg_cbd2S_zero rb hsp16 hinv.hsp hx4 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_kg_cbd2S_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0#64, x10 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hinv.hsp hinv.hx29 hinv.hx20 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_kg_cbd2S_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (R := R'')
          ({ rb with x2 := rb.x1 + 1#64, x3 := 0x100#64, x5 := sp + 0x0950#64,
                     x10 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hinv.hsp hinv.hx29 hinv.hx20 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subKgCbd2S rfl hlink (endOff := 0x4124) (by decide)
    (P' := cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
      cbdPoly32Slots sp 0x0950 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ KyberKeyGenLoadedCtx pl ∗ kgCbdCstNtt sp ∗ R) ?_
  let rb' : MachineRegs :=
    { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x0a50#64,
              x10 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd }
  have hinv' : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' := by
    rcases hinv with ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
      hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    exact ⟨hsp, hx29, hx0, hx6, hx7, hx8, hx11, hx12, hx13, hx14, hx15, hx16, hx17,
      hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x680, cbdPoly32Slots_eq_poly32Bytes sp 0x0950]
  refine Reaches.mono_pre ?_ (hcont rb' hinv' hx1 (by simp [rb', hx1]) hx4 hx9)
  rw [kgCbd2CstSlots_eq_ntt_dec sp]
  exact (sepConj_elim_right _ _).trans (by sep_perm)

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd
