/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRefill
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step

/-!
# `encapsulate1_serialized` Phase 1: 3-Row `SampleNTT` Matrix Loop (`Encaps1SampleRow`)

Composes `Encaps1SampleRefill.step_sample_row_to_026c` (`+0x0504 -> +0x026c`) with
`Encaps1SampleRowCopy` (`+0x026c -> +0x0504 / +0x3280`) across rows `r ∈ {0, 1, 2}` under
`Shake128MatrixTerminates seed 3` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRow

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Entails Reaches StackBelow
  regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Poly16 zeroPoly Shake128MatrixTerminates sampleNtt sampleMatrixWith bytesToPoly16
)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx polySlots128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (
  seedDupVec seedDupSlots sampleNttConstSlots sampleNttOuterRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  free_leBytes64 free_leBytes128 free_packHalfwords272
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRefill (step_sample_row_to_026c)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy (
  rejSlot_exit_poly_spec spSlots16 ptsTo_packHalfwordsLE_eq_spSlots16
  ptsTo_zero_1536_eq_vecSlots vecSlotsFrom_eq_polySlots128_off
  step_copy_hdr step_copy_col0 step_copy_col1 step_copy_col2
)

attribute [local irreducible] PolyVec128

private theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

private theorem free_row_temps (sp : BitVec 64) {hws0 hws1 hws2 : List (BitVec 16)}
    (hh0 : hws0.length = 272) (hh1 : hws1.length = 272) (hh2 : hws2.length = 272) :
    (ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
     ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
     ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
     ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
     ptsToUninit (sp + 0x1730#64) 0x360 ∗
     ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
     ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
     ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64)) ⊢
    |==> (ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18) := by
  have f0 := free_packHalfwords272 (sp + 0x10d0#64) hws0 hh0
  have f1 := free_packHalfwords272 (sp + 0x12f0#64) hws1 hh1
  have f2 := free_packHalfwords272 (sp + 0x1510#64) hws2 hh2
  have c0 := free_leBytes64 (sp + 0x30c0#64) 256#64
  have c1 := free_leBytes64 (sp + 0x30c8#64) 256#64
  have c2 := free_leBytes64 (sp + 0x30d0#64) 256#64
  have h1 : (ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
             ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
             ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2)) ⊢
      |==> ptsToUninit (sp + 0x10d0#64) 0x660 := by
    refine AtomSep.goal_bupd_trans _ _ _
      (Entails.trans (AtomSep.sepConj_mono f0
        (Entails.trans (AtomSep.sepConj_mono f1 f2) (AtomSep.bupd_sepConj _ _)))
        (AtomSep.bupd_sepConj _ _))
      (Entails.trans ?_ (AtomSep.bupd_intro _))
    apply Entails.of_eq
    have m2 : (ptsToUninit (sp + 0x12f0#64) 544 ∗ ptsToUninit (sp + 0x1510#64) 544) =
        ptsToUninit (sp + 0x12f0#64) 1088 := by
      rw [show sp + 0x1510#64 = (sp + 0x12f0#64) + 544#64 by rw [BitVec.add_assoc]; rfl]
      exact (ptsToUninit_add (by decide)).symm
    rw [m2, show sp + 0x12f0#64 = (sp + 0x10d0#64) + 544#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (by decide)).symm
  have h2 : (ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
             ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
             ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64)) ⊢
      |==> ptsToUninit (sp + 0x30c0#64) 0x18 := by
    refine AtomSep.goal_bupd_trans _ _ _
      (Entails.trans (AtomSep.sepConj_mono c0
        (Entails.trans (AtomSep.sepConj_mono c1 c2) (AtomSep.bupd_sepConj _ _)))
        (AtomSep.bupd_sepConj _ _))
      (Entails.trans ?_ (AtomSep.bupd_intro _))
    apply Entails.of_eq
    have m2 : (ptsToUninit (sp + 0x30c8#64) 8 ∗ ptsToUninit (sp + 0x30d0#64) 8) =
        ptsToUninit (sp + 0x30c8#64) 16 := by
      rw [show sp + 0x30d0#64 = (sp + 0x30c8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
      exact (ptsToUninit_add (by decide)).symm
    rw [m2, show sp + 0x30c8#64 = (sp + 0x30c0#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (by decide)).symm
  have hreord :
      (ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
       ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
       ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
       ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
       ptsToUninit (sp + 0x1730#64) 0x360 ∗
       ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
       ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
       ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64)) ⊢
      ((ptsToUninit (sp + 0x1a0#64) 0xf30 ∗ ptsToUninit (sp + 0x1730#64) 0x360) ∗
       (ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2)) ∗
       (ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64))) := by sep_perm
  refine Entails.trans hreord ?_
  refine AtomSep.goal_bupd_trans _ _ _
    (Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro _)
      (Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj _ _)))
      (AtomSep.bupd_sepConj _ _))
    (Entails.trans ?_ (AtomSep.bupd_intro _))
  have hm_1a0 :
      (ptsToUninit (sp + 0x1a0#64) 0xf30 ∗ ptsToUninit (sp + 0x10d0#64) 0x660 ∗
       ptsToUninit (sp + 0x1730#64) 0x360) = ptsToUninit (sp + 0x1a0#64) 0x18f0 := by
    have m2 : (ptsToUninit (sp + 0x10d0#64) 0x660 ∗ ptsToUninit (sp + 0x1730#64) 0x360) =
        ptsToUninit (sp + 0x10d0#64) 0x9c0 := by
      rw [show sp + 0x1730#64 = (sp + 0x10d0#64) + 0x660#64 by rw [BitVec.add_assoc]; rfl]
      exact (ptsToUninit_add (by decide)).symm
    rw [m2, show sp + 0x10d0#64 = (sp + 0x1a0#64) + 0xf30#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (by decide)).symm
  rw [← hm_1a0]
  sep_perm

private theorem step_sample_full_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rbP : MachineRegs) {sp rowBase : BitVec 64} {capSub r : Nat}
    {seed : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hr : r < 3) (hseed : seed.length = 32) (hterm : Shake128MatrixTerminates seed 3)
    (hrowBase : rowBase = sp + BitVec.ofNat 64 (0x1ad0 + 0x600 * r))
    (hcont : ∀ (rbNext : MachineRegs) (a0 a1 a2 : Poly16),
      let aTrans := sampleMatrixWith sampleNtt 3 seed false
      (PolyBounded16 4095 a0 ∧ PolyBounded16 4095 a1 ∧ PolyBounded16 4095 a2) →
      (PolyRepresents a0 ((aTrans.getD r #[]).getD 0 zeroPoly) ∧
       PolyRepresents a1 ((aTrans.getD r #[]).getD 1 zeroPoly) ∧
       PolyRepresents a2 ((aTrans.getD r #[]).getD 2 zeroPoly)) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if r = 2 then 0x3280#64 else 0x504#64))
        (Encaps1LoadedCtx pl ∗
          regsOwn (sampleNttOuterRegs rbNext pl sp (BitVec.ofNat 64 (r + 1))) ∗
          StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
          ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
          polySlots128 rowBase .full (PolyVec128 a0) ∗
          polySlots128 (rowBase + 0x200#64) .full (PolyVec128 a1) ∗
          polySlots128 (rowBase + 0x400#64) .full (PolyVec128 a2) ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
        ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
        ptsTo rowBase .full (List.replicate 1536 0#8) ∗ Q) post := by
  refine step_sample_row_to_026c (Q := ptsTo rowBase .full (List.replicate 1536 0#8) ∗ Q)
    hpl rbP hsp hsp_bnd hr hseed hterm
    fun rbDone extraDone hws0 hws1 hws2 hspD hx8D hx19D hx20D hx21D hx22D hx23D hx24D hx25D hx26D hx27D hx28D hx29D hcl0 hcl1 hcl2 => ?_
  obtain ⟨ha0_b, ha0_r⟩ := rejSlot_exit_poly_spec hseed hr (by decide : 0 < 3) hcl0
  obtain ⟨ha1_b, ha1_r⟩ := rejSlot_exit_poly_spec hseed hr (by decide : 1 < 3) hcl1
  obtain ⟨ha2_b, ha2_r⟩ := rejSlot_exit_poly_spec hseed hr (by decide : 2 < 3) hcl2
  let a0 := bytesToPoly16 ((packHalfwordsLE hws0).take 512)
  let a1 := bytesToPoly16 ((packHalfwordsLE hws1).take 512)
  let a2 := bytesToPoly16 ((packHalfwordsLE hws2).take 512)
  have hs0 : ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) =
      (spSlots16 sp (PolyVec128 a0) 0x10d0 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512)) :=
    ptsTo_packHalfwordsLE_eq_spSlots16 sp 0x10d0 hcl0.1.1
  have hs1 : ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) =
      (spSlots16 sp (PolyVec128 a1) 0x12f0 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x12f0 + 512)) .full ((packHalfwordsLE hws1).drop 512)) :=
    ptsTo_packHalfwordsLE_eq_spSlots16 sp 0x12f0 hcl1.1.1
  have hs2 : ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) =
      (spSlots16 sp (PolyVec128 a2) 0x1510 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x1510 + 512)) .full ((packHalfwordsLE hws2).drop 512)) :=
    ptsTo_packHalfwordsLE_eq_spSlots16 sp 0x1510 hcl2.1.1
  have hs0_unfold : spSlots16 sp (PolyVec128 a0) 0x10d0 0 32 =
      (ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗
       ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗
       spSlots16 sp (PolyVec128 a0) 0x10f0 2 30) := by
    dsimp only [spSlots16, Nat.reduceAdd, Nat.reduceMod]; rfl
  rw [hs0, hs0_unfold, hs1, hs2, ptsTo_zero_1536_eq_vecSlots rowBase]
  refine reaches_of_entails
    (step_copy_hdr hr hsp hrowBase hspD hx8D hx22D
      (fun rb1 hs_1 hx8_1 hx9_1 hx19_1 hx20_1 hx21_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hpst_1 hv0_1 hv1_1 => ?_))
    (by invntt_frame)
  refine reaches_of_entails
    (step_copy_col0 hsp hs_1 hx9_1 hv0_1 hv1_1
      (fun rb2 hs_2 hx8_2 hx9_2 hx19_2 hx20_2 hx21_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hpst_2 => ?_))
    (by invntt_frame)
  refine reaches_of_entails
    (step_copy_col1 hsp hs_2 hx9_2
      (fun rb3 hs_3 hx8_3 hx9_3 hx19_3 hx20_3 hx21_3 hx23_3 hx24_3 hx25_3 hx26_3 hx27_3 hx28_3 hx29_3 hpst_3 => ?_))
    (by invntt_frame)
  refine reaches_of_entails
    (step_copy_col2 hr hsp hs_3
      (hx8_3.trans (hx8_2.trans hx8_1)) hx9_3
      (hx19_3.trans (hx19_2.trans (hx19_1.trans hx19D)))
      (hx20_3.trans (hx20_2.trans (hx20_1.trans hx20D)))
      (hx21_3.trans (hx21_2.trans (hx21_1.trans hx21D)))
      (hx23_3.trans (hx23_2.trans (hx23_1.trans hx23D)))
      (hx24_3.trans (hx24_2.trans (hx24_1.trans hx24D)))
      (hx25_3.trans (hx25_2.trans (hx25_1.trans hx25D)))
      (hx26_3.trans (hx26_2.trans (hx26_1.trans hx26D)))
      (hx27_3.trans (hx27_2.trans (hx27_1.trans hx27D)))
      (hx28_3.trans (hx28_2.trans (hx28_1.trans hx28D)))
      (hx29_3.trans (hx29_2.trans (hx29_1.trans hx29D)))
      (hpst_3.trans (hpst_2.trans hpst_1))
      (fun rb4 hrb4 => ?_))
    (by invntt_frame)
  rw [vecSlotsFrom_eq_polySlots128_off rowBase (PolyVec128 a0) 0,
      vecSlotsFrom_eq_polySlots128_off rowBase (PolyVec128 a1) 0x200,
      vecSlotsFrom_eq_polySlots128_off rowBase (PolyVec128 a2) 0x400,
      BitVec.add_zero]
  have hs0_back :
      (ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗
       ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗
       spSlots16 sp (PolyVec128 a0) 0x10f0 2 30 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512)) =
      ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) := by
    let d0 := ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512)
    change (ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗
      (ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗
       (spSlots16 sp (PolyVec128 a0) 0x10f0 2 30 ∗ d0))) = _
    rw [← AtomSep.sepConj_assoc _ _ d0, ← AtomSep.sepConj_assoc _ _ d0, ← hs0_unfold, ← hs0]
  have hs1_back :
      (spSlots16 sp (PolyVec128 a1) 0x12f0 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x12f0 + 512)) .full ((packHalfwordsLE hws1).drop 512)) =
      ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) := hs1.symm
  have hs2_back :
      (spSlots16 sp (PolyVec128 a2) 0x1510 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x1510 + 512)) .full ((packHalfwordsLE hws2).drop 512)) =
      ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) := hs2.symm
  have hpre_free :
      (Encaps1LoadedCtx pl ∗ regsOwn rb4 ∗
       spSlots16 sp (PolyVec128 a2) 0x1510 0 32 ∗
       polySlots128 (rowBase + 0x400#64) .full (PolyVec128 a2) ∗
       spSlots16 sp (PolyVec128 a1) 0x12f0 0 32 ∗
       polySlots128 (rowBase + 0x200#64) .full (PolyVec128 a1) ∗
       spSlots16 sp (PolyVec128 a0) 0x10f0 2 30 ∗
       polySlots128 rowBase .full (PolyVec128 a0) ∗
       ptsTo (sp + 0x10d0#64) .full (leBytes128 (PolyVec128 a0 0)) ∗
       ptsTo (sp + 0x10e0#64) .full (leBytes128 (PolyVec128 a0 1)) ∗
       StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
       ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
       ptsTo (sp + BitVec.ofNat 64 (0x10d0 + 512)) .full ((packHalfwordsLE hws0).drop 512) ∗
       ptsTo (sp + BitVec.ofNat 64 (0x12f0 + 512)) .full ((packHalfwordsLE hws1).drop 512) ∗
       ptsTo (sp + BitVec.ofNat 64 (0x1510 + 512)) .full ((packHalfwordsLE hws2).drop 512) ∗
       ptsToUninit (sp + 0x1730#64) 0x360 ∗
       ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
       ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
       ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗
       ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗ Q) ⊢
      ((ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64)) ∗
       (Encaps1LoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
        ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
        polySlots128 rowBase .full (PolyVec128 a0) ∗
        polySlots128 (rowBase + 0x200#64) .full (PolyVec128 a1) ∗
        polySlots128 (rowBase + 0x400#64) .full (PolyVec128 a2) ∗ Q)) := by
    rw [← hs0_back, ← hs1_back, ← hs2_back]
    invntt_frame
  refine Reaches.bupd_left
    (Entails.trans hpre_free
      (AtomSep.goal_bupd_trans _ _ _
        (Entails.trans (AtomSep.sepConj_mono (free_row_temps sp hcl0.1.1 hcl1.1.1 hcl2.1.1)
          (AtomSep.bupd_intro _)) (AtomSep.bupd_sepConj _ _))
        (Entails.trans (by rw [← hrb4]; invntt_frame) (AtomSep.bupd_intro _))))
    (hcont rb4 a0 a1 a2 ⟨ha0_b, ha1_b, ha2_b⟩ ⟨ha0_r, ha1_r, ha2_r⟩)

private theorem free_sampleNttConstSlots (sp : BitVec 64) (seed : List (BitVec 8)) :
    sampleNttConstSlots sp seed ⊢ |==> ptsToUninit (sp + 0x28#64) 0x178 := by
  unfold sampleNttConstSlots seedDupSlots
  have f28 := free_leBytes64 (sp + 0x28#64) (sp + 0xdc8#64)
  have f30 : ptsTo (sp + 0x30#64) .full libcrux_ml_kem_cst16_off20Atom.bytes ⊢ |==> ptsToUninit (sp + 0x30#64) 16 :=
    AtomSep.stackFrame_ptsTo_to_uninit_len (by decide)
  have f40 : ptsTo (sp + 0x40#64) .full libcrux_ml_kem_cst16_off10Atom.bytes ⊢ |==> ptsToUninit (sp + 0x40#64) 16 :=
    AtomSep.stackFrame_ptsTo_to_uninit_len (by decide)
  have f58 := free_leBytes64 (sp + 0x58#64) ((sp + 0x8b0#64) + 11#64)
  have f150 : ptsTo (sp + 0x150#64) .full libcrux_ml_kem_cst16_off0Atom.bytes ⊢ |==> ptsToUninit (sp + 0x150#64) 16 :=
    AtomSep.stackFrame_ptsTo_to_uninit_len (by decide)
  have f160 := free_leBytes128 (sp + 0x160#64) (seedDupVec seed 3)
  have f170 := free_leBytes128 (sp + 0x170#64) (seedDupVec seed 2)
  have f180 := free_leBytes128 (sp + 0x180#64) (seedDupVec seed 1)
  have f190 := free_leBytes128 (sp + 0x190#64) (seedDupVec seed 0)
  have step_all :=
    Entails.trans (AtomSep.sepConj_mono f28
      (Entails.trans (AtomSep.sepConj_mono f30
        (Entails.trans (AtomSep.sepConj_mono f40
          (Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro (ptsToUninit (sp + 0x50#64) 8))
            (Entails.trans (AtomSep.sepConj_mono f58
              (Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro (ptsToUninit (sp + 0x60#64) 0xf0))
                (Entails.trans (AtomSep.sepConj_mono f150
                  (Entails.trans (AtomSep.sepConj_mono f160
                    (Entails.trans (AtomSep.sepConj_mono f170
                      (Entails.trans (AtomSep.sepConj_mono f180 f190) (AtomSep.bupd_sepConj _ _)))
                      (AtomSep.bupd_sepConj _ _)))
                    (AtomSep.bupd_sepConj _ _)))
                  (AtomSep.bupd_sepConj _ _)))
                (AtomSep.bupd_sepConj _ _)))
              (AtomSep.bupd_sepConj _ _)))
            (AtomSep.bupd_sepConj _ _)))
          (AtomSep.bupd_sepConj _ _)))
        (AtomSep.bupd_sepConj _ _)))
      (AtomSep.bupd_sepConj _ _)
  refine AtomSep.goal_bupd_trans _ _ _ step_all (Entails.trans ?_ (AtomSep.bupd_intro _))
  apply Entails.of_eq
  have spu : ∀ (off m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit (sp + BitVec.ofNat 64 off) (m + n) =
        (ptsToUninit (sp + BitVec.ofNat 64 off) m ∗
         ptsToUninit (sp + BitVec.ofNat 64 (off + m)) n) := by
    intro off m n hn
    rw [ptsToUninit_add hn, BitVec.add_assoc, ← BitVec.ofNat_add]
  symm
  rw [spu 0x28 8 0x170 (by decide),
      spu 0x30 16 0x160 (by decide),
      spu 0x40 16 0x150 (by decide),
      spu 0x50 8 0x148 (by decide),
      spu 0x58 8 0x140 (by decide),
      spu 0x60 0xf0 0x50 (by decide),
      spu 0x150 16 0x40 (by decide),
      spu 0x160 16 0x30 (by decide),
      spu 0x170 16 0x20 (by decide),
      spu 0x180 16 16 (by decide)]

private theorem split_uninit_2cd0_sample (sp : BitVec 64) :
    ptsToUninit (sp + 0x2cd0#64) 0x1530 =
      (ptsToUninit (sp + 0x2cd0#64) 0x3f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18 ∗
       ptsToUninit (sp + 0x30d8#64) 0x5e8 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
       ptsToUninit (sp + 0x38b8#64) 0x948) := by
  have ao : ∀ (m k : Nat), (sp + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (m + k) := by
    intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show (0x1530 : Nat) = 0x3f0 + 0x1140 from rfl, ptsToUninit_add (by decide), ao 0x2cd0 0x3f0,
      show (0x1140 : Nat) = 0x18 + 0x1128 from rfl, ptsToUninit_add (by decide), ao 0x30c0 0x18,
      show (0x1128 : Nat) = 0x5e8 + 0xb40 from rfl, ptsToUninit_add (by decide), ao 0x30d8 0x5e8,
      show (0xb40 : Nat) = 0x1f8 + 0x948 from rfl, ptsToUninit_add (by decide), ao 0x36c0 0x1f8]

private theorem split_zeros_4608 (sp : BitVec 64) :
    ptsTo (sp + 0x1ad0#64) .full (List.replicate 4608 0#8) =
      (ptsTo (sp + 0x1ad0#64) .full (List.replicate 1536 0#8) ∗
       ptsTo (sp + 0x20d0#64) .full (List.replicate 1536 0#8) ∗
       ptsTo (sp + 0x26d0#64) .full (List.replicate 1536 0#8)) := by
  have hz : List.replicate 4608 (0#8 : BitVec 8) =
      List.replicate 1536 0#8 ++ (List.replicate 1536 0#8 ++ List.replicate 1536 0#8) := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]
  rw [hz, ptsTo_append (by simp only [List.length_append, List.length_replicate]; decide),
      ptsTo_append (by simp only [List.length_replicate]; decide)]
  simp only [List.length_replicate]
  rw [show (sp + 0x1ad0#64) + BitVec.ofNat 64 1536 = sp + 0x20d0#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x20d0#64) + BitVec.ofNat 64 1536 = sp + 0x26d0#64 by rw [BitVec.add_assoc]; rfl]

/-- Complete Phase 1 (`+0x0504 .. +0x3280`): executes all 3 rows of `SampleNTT` (`SHAKE-128` +
`rej_uniform` + refill + `3 × 512`-B matrix copy) under `Shake128MatrixTerminates seed 3`,
producing `a00 .. a22` at `[sp + 0x1ad0 .. sp + 0x2cd0)` and freeing all `SampleNTT` scratch
slots into `ptsToUninit (sp + 0x28#64) 0x1a68 ∗ ptsToUninit (sp + 0x2cd0#64) 0x1530`. -/
theorem step_ser_phase1_sample {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {capSub : Nat}
    {seed : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hseed : seed.length = 32) (hterm : Shake128MatrixTerminates seed 3)
    (hcont : ∀ (rb' : MachineRegs) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Poly16),
      let aTrans := sampleMatrixWith sampleNtt 3 seed false
      rb'.sp = sp → rb'.x29 = sp + 0x4240#64 →
      (PolyBounded16 4095 a00 ∧ PolyBounded16 4095 a01 ∧ PolyBounded16 4095 a02 ∧
       PolyBounded16 4095 a10 ∧ PolyBounded16 4095 a11 ∧ PolyBounded16 4095 a12 ∧
       PolyBounded16 4095 a20 ∧ PolyBounded16 4095 a21 ∧ PolyBounded16 4095 a22) →
      (PolyRepresents a00 ((aTrans.getD 0 #[]).getD 0 zeroPoly) ∧
       PolyRepresents a01 ((aTrans.getD 0 #[]).getD 1 zeroPoly) ∧
       PolyRepresents a02 ((aTrans.getD 0 #[]).getD 2 zeroPoly)) →
      (PolyRepresents a10 ((aTrans.getD 1 #[]).getD 0 zeroPoly) ∧
       PolyRepresents a11 ((aTrans.getD 1 #[]).getD 1 zeroPoly) ∧
       PolyRepresents a12 ((aTrans.getD 1 #[]).getD 2 zeroPoly)) →
      (PolyRepresents a20 ((aTrans.getD 2 #[]).getD 0 zeroPoly) ∧
       PolyRepresents a21 ((aTrans.getD 2 #[]).getD 1 zeroPoly) ∧
       PolyRepresents a22 ((aTrans.getD 2 #[]).getD 2 zeroPoly)) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3280#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp capSub ∗
          ptsToUninit (sp + 0x28#64) 0x1a68 ∗
          polySlots128 (sp + 0x1ad0#64) .full (PolyVec128 a00) ∗
          polySlots128 (sp + 0x1cd0#64) .full (PolyVec128 a01) ∗
          polySlots128 (sp + 0x1ed0#64) .full (PolyVec128 a02) ∗
          polySlots128 (sp + 0x20d0#64) .full (PolyVec128 a10) ∗
          polySlots128 (sp + 0x22d0#64) .full (PolyVec128 a11) ∗
          polySlots128 (sp + 0x24d0#64) .full (PolyVec128 a12) ∗
          polySlots128 (sp + 0x26d0#64) .full (PolyVec128 a20) ∗
          polySlots128 (sp + 0x28d0#64) .full (PolyVec128 a21) ∗
          polySlots128 (sp + 0x2ad0#64) .full (PolyVec128 a22) ∗
          ptsToUninit (sp + 0x2cd0#64) 0x1530 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp 0#64) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
        ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        ptsTo (sp + 0x1ad0#64) .full (List.replicate 4608 0#8) ∗
        ptsToUninit (sp + 0x2cd0#64) 0x1530 ∗ R) post := by
  rw [split_zeros_4608 sp, split_uninit_2cd0_sample sp]
  refine reaches_of_entails
    (step_sample_full_row (r := 0) (rowBase := sp + 0x1ad0#64)
      hpl rbP hsp hsp_bnd (by decide) hseed hterm rfl
      (fun rb1 a00 a01 a02 hb0 hr0 => ?_))
    (by invntt_frame)
  simp only [Nat.reduceEqDiff, ↓reduceIte,
    show (sp + 0x1ad0#64) + 0x200#64 = sp + 0x1cd0#64 by rw [BitVec.add_assoc]; rfl,
    show (sp + 0x1ad0#64) + 0x400#64 = sp + 0x1ed0#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_of_entails
    (step_sample_full_row (r := 1) (rowBase := sp + 0x20d0#64)
      hpl rb1 hsp hsp_bnd (by decide) hseed hterm rfl
      (fun rb2 a10 a11 a12 hb1 hr1 => ?_))
    (by invntt_frame)
  simp only [Nat.reduceEqDiff, ↓reduceIte,
    show (sp + 0x20d0#64) + 0x200#64 = sp + 0x22d0#64 by rw [BitVec.add_assoc]; rfl,
    show (sp + 0x20d0#64) + 0x400#64 = sp + 0x24d0#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_of_entails
    (step_sample_full_row (r := 2) (rowBase := sp + 0x26d0#64)
      hpl rb2 hsp hsp_bnd (by decide) hseed hterm rfl
      (fun rb3 a20 a21 a22 hb2 hr2 => ?_))
    (by invntt_frame)
  simp only [↓reduceIte,
    show (sp + 0x26d0#64) + 0x200#64 = sp + 0x28d0#64 by rw [BitVec.add_assoc]; rfl,
    show (sp + 0x26d0#64) + 0x400#64 = sp + 0x2ad0#64 by rw [BitVec.add_assoc]; rfl]
  let rbFin := sampleNttOuterRegs rb3 pl sp 3#64
  have hm_28 : (ptsToUninit (sp + 0x28#64) 0x178 ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0) =
      ptsToUninit (sp + 0x28#64) 0x1a68 := by
    rw [show sp + 0x1a0#64 = (sp + 0x28#64) + 0x178#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (by decide)).symm
  have hpull_cst :
      (Encaps1LoadedCtx pl ∗ regsOwn rbFin ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
       ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
       ptsToUninit (sp + 0x30c0#64) 0x18 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
       polySlots128 (sp + 0x26d0#64) .full (PolyVec128 a20) ∗
       polySlots128 (sp + 0x28d0#64) .full (PolyVec128 a21) ∗
       polySlots128 (sp + 0x2ad0#64) .full (PolyVec128 a22) ∗
       polySlots128 (sp + 0x20d0#64) .full (PolyVec128 a10) ∗
       polySlots128 (sp + 0x22d0#64) .full (PolyVec128 a11) ∗
       polySlots128 (sp + 0x24d0#64) .full (PolyVec128 a12) ∗
       polySlots128 (sp + 0x1ad0#64) .full (PolyVec128 a00) ∗
       polySlots128 (sp + 0x1cd0#64) .full (PolyVec128 a01) ∗
       polySlots128 (sp + 0x1ed0#64) .full (PolyVec128 a02) ∗
       ptsToUninit (sp + 0x2cd0#64) 0x3f0 ∗
       ptsToUninit (sp + 0x30d8#64) 0x5e8 ∗
       ptsToUninit (sp + 0x38b8#64) 0x948 ∗ R) ⊢
      (sampleNttConstSlots sp seed ∗
       (ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        (ptsToUninit (sp + 0x2cd0#64) 0x3f0 ∗ ptsToUninit (sp + 0x30c0#64) 0x18 ∗
         ptsToUninit (sp + 0x30d8#64) 0x5e8 ∗ ptsToUninit (sp + 0x36c0#64) 0x1f8 ∗
         ptsToUninit (sp + 0x38b8#64) 0x948) ∗
        Encaps1LoadedCtx pl ∗ regsOwn rbFin ∗ StackBelow sp capSub ∗
        polySlots128 (sp + 0x1ad0#64) .full (PolyVec128 a00) ∗
        polySlots128 (sp + 0x1cd0#64) .full (PolyVec128 a01) ∗
        polySlots128 (sp + 0x1ed0#64) .full (PolyVec128 a02) ∗
        polySlots128 (sp + 0x20d0#64) .full (PolyVec128 a10) ∗
        polySlots128 (sp + 0x22d0#64) .full (PolyVec128 a11) ∗
        polySlots128 (sp + 0x24d0#64) .full (PolyVec128 a12) ∗
        polySlots128 (sp + 0x26d0#64) .full (PolyVec128 a20) ∗
        polySlots128 (sp + 0x28d0#64) .full (PolyVec128 a21) ∗
        polySlots128 (sp + 0x2ad0#64) .full (PolyVec128 a22) ∗ R)) := by invntt_frame
  refine Reaches.bupd_left
    (Entails.trans hpull_cst
      (AtomSep.goal_bupd_trans _ _ _
        (Entails.trans (AtomSep.sepConj_mono (free_sampleNttConstSlots sp seed) (AtomSep.bupd_intro _))
          (AtomSep.bupd_sepConj _ _))
        (Entails.trans ?_ (AtomSep.bupd_intro _))))
    (hcont rbFin a00 a01 a02 a10 a11 a12 a20 a21 a22 rfl rfl
      ⟨hb0.1, hb0.2.1, hb0.2.2, hb1.1, hb1.2.1, hb1.2.2, hb2.1, hb2.2.1, hb2.2.2⟩
      hr0 hr1 hr2)
  rw [← split_uninit_2cd0_sample sp, ← AtomSep.sepConj_assoc, hm_28]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRow
