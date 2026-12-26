/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveConstants
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveCollisions
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnionCore
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs

/-!
# Shallow VCVio Security Combiner for One-Key PQXDH `KeyInd` (`WordRAMVM` Milestone 1)

**Checked by Lean (0-TCB).** Assembles the complete DSL-free, WordRAM-free shallow VCVio security
bound `pqxdhKeyInd_shallow_security` for one-key random-oracle PQXDH `KeyInd` directly in terms of
the three creation-order shallow reductions (`sigReductionKeyInd1KeyActive`,
`shcrReductionKeyInd1KeyActive`, `fgKeyInd1KeyGapDhActiveAdv4`), and exports the drop-in bridge
`pqxdhKeyIndAbstractδAt_of_ram_witnesses` directly targeting `PqxdhKeyIndAbstractδAt D_red S`.
-/

set_option autoImplicit false

open scoped ENNReal
open OracleComp
open MainSecurity (Fits GameAdvRAMWithin RAMWidthOK RAMWordWindow ramWireMax)
open SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv
  GapDhWithSignReal GapDhWithSign_ne_top GapSigEufCma GapSigEufCmaAdv GapSigEufCmaReal
  GapSigEufCma_ne_top KemDeltaCorrect KemShCr KemShCrAdv KemShCrReal KemShCr_ne_top
  KeyInd1KeyRoAdvantage KeyInd1KeyRoAdvantageReal KeyInd1KeyRoAdvantage_ne_top KeyIndAdversary
  Primitives QueryBudget Setup activeIdCount activeOpkCount activeSendCount activeSendOpkCount
  activeSpkCount keyIndSpec pqxdhKeyIndBoundActive pqxdhKeyIndBoundActiveReal)
open SignalPqxdh.Security (gdhPrimQueryBudget gdhQueryBudget kemDecapsFailureTermActiveReal
  ofReal_pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndAdvantageBoundActiveδ
  pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndAdvantageBoundActiveδ_mono_δ primQueryBudget)
open SignalPqxdh.Security.Abstract (GapDhNativeRAMWithin GapSigNativeRAMWithin InSecGapDh
  InSecGapSig InSecKemShCr KemShCrNativeRAMWithin PqxdhKeyIndAbstractδAt SetupFits32
  SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhKeyIndInSecBoundδ pqxdhTimeH ramWireMin)
open Proofs.SignalPqxdh.Security (keyInd1KeyAdvG3
  keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key runKeyIndShCrSim1Key)
open Proofs.SignalPqxdh.Security.PqxdhDelta (hasBadKemCorrRecords)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (fgActiveTotalIndexCount)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (
  fgKeyInd1KeyGapDhActiveAdv4 shcrReductionKeyInd1KeyActive sigReductionKeyInd1KeyActive)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveCollisions (
  keyInd1Key_hop_G0_G0_1_active_le keyInd1Key_hop_G2_G2_1_active_le)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths (
  keyIndActiveLengths_of_runKeyIndFgSim1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop (
  keyInd1Key_hop_G0_1_G2_active_le)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop (
  ki1KeyActiveHopG0G3_of_active_hops prob_hasBadKemCorrRecords_1Key_le_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop (
  prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active
  prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (
  prob_badKeyIndFgDh2OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt (
  prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion (
  keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key
  prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs)

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShallowCombiner

public section

/-! ## 1. `InSec*` projection and monotonicity helpers -/

theorem le_inSecGapSig {P : Primitives} {w T D q_sig q_ddh q_prim : ℕ} {A : GapSigEufCmaAdv}
    (hQ : A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim)
    (hR : GapSigNativeRAMWithin w T D A) :
    GapSigEufCma P P.isValidDhTriple A ≤ InSecGapSig P w T D q_sig q_ddh q_prim :=
  le_iSup_of_le A (le_iSup_of_le hQ (le_iSup_of_le hR le_rfl))

theorem le_inSecKemShCr {P : Primitives} {w T D q_prim : ℕ} {A : KemShCrAdv}
    (hQ : A.Bounded ∧ A.q_prim ≤ q_prim)
    (hR : KemShCrNativeRAMWithin w T D A) :
    KemShCr P A ≤ InSecKemShCr P w T D q_prim :=
  le_iSup_of_le A (le_iSup_of_le hQ (le_iSup_of_le hR le_rfl))

theorem le_inSecGapDh {P : Primitives} {w T D q_ddh q_sig q_prim : ℕ} {A : GapDhWithSignAdv}
    (hQ : A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim)
    (hR : GapDhNativeRAMWithin w T D A) :
    GapDhWithSign P P.isValidDhTriple P.pow8 A ≤ InSecGapDh P w T D q_ddh q_sig q_prim :=
  le_iSup_of_le A (le_iSup_of_le hQ (le_iSup_of_le hR le_rfl))

theorem pqxdhKeyIndAdvantageBoundActiveδ_mono {S : Setup} {q_on : ℕ}
    {δ s₁ s₂ k₁ k₂ g₁ g₂ : ℝ≥0∞}
    (hs : s₁ ≤ s₂) (hk : k₁ ≤ k₂) (hg : g₁ ≤ g₂) :
    pqxdhKeyIndAdvantageBoundActiveδ S q_on δ s₁ k₁ g₁ ≤
      pqxdhKeyIndAdvantageBoundActiveδ S q_on δ s₂ k₂ g₂ := by
  unfold pqxdhKeyIndAdvantageBoundActiveδ pqxdhKeyIndBoundActive
  dsimp only
  gcongr

/-! ## 2. Complete shallow VCVio security bound for PQXDH `KeyInd` -/

/-- Complete DSL-free shallow VCVio security bound for one-key random-oracle PQXDH `KeyInd`,
stated directly in terms of `sigReductionKeyInd1KeyActive`, `shcrReductionKeyInd1KeyActive`, and
`fgKeyInd1KeyGapDhActiveAdv4`. -/
theorem pqxdhKeyInd_shallow_security (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyRoAdvantage S P A.1 ≤
      pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
        (GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A))
        (KemShCr P (shcrReductionKeyInd1KeyActive S b A))
        (GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A)) := by
  let δR := (min δ 1).toReal
  have h03 :=
    ki1KeyActiveHopG0G3_of_active_hops S
      (keyInd1Key_hop_G0_G0_1_active_le S)
      (keyInd1Key_hop_G0_1_G2_active_le S)
      (keyInd1Key_hop_G2_G2_1_active_le S)
      (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl)
      P hP b A
  have hC := keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key S P hP b A
  rw [← keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key S P A.1] at hC
  have hG :=
    prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs S P b A
      (fun x hx =>
        let h := keyIndActiveLengths_of_runKeyIndFgSim1Key S P b A x hx
        ⟨h.principals_le, h.spkBundles_le, h.opkEntries_le, h.sessions_le, h.sessionsOpk_le⟩)
      (fun pOrd hpOrd spkOrd hspkOrd =>
        prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active S b P hP A pOrd hpOrd spkOrd hspkOrd)
      (fun sOrd hsOrd spkOrd hspkOrd =>
        prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active S b P hP A sOrd hsOrd spkOrd hspkOrd)
      (fun _sOrd hsOrd _pOrd hpOrd =>
        prob_badKeyIndFgDh2OrdAt_1Key_le_gapDhWithSign_active S P hP b A hsOrd hpOrd)
      (fun _sOpkOrd hsOrd _opkOrd hoOrd =>
        prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active S b P hP A hsOrd hoOrd)
  have hCorr : (𝒟[runKeyIndShCrSim1Key S P A.1 >>= fun x =>
      pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δR :=
    prob_hasBadKemCorrRecords_1Key_le_active S P δR hδ.min_one_real b A
  have hTot : (fgActiveTotalIndexCount S b.q_on : ℝ) =
      (activeSpkCount S b.q_on : ℝ) * ((activeIdCount S b.q_on : ℝ) + (activeSendCount S b.q_on : ℝ)) +
      (activeIdCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) +
      (activeOpkCount S b.q_on : ℝ) * (activeSendOpkCount S b.q_on : ℝ) := by
    unfold fgActiveTotalIndexCount; push_cast; ring
  rw [hTot] at hG
  have hNonneg : 0 ≤ KeyInd1KeyRoAdvantageReal S P A.1 := ENNReal.toReal_nonneg
  have hG3Nonneg : 0 ≤ keyInd1KeyAdvG3 S P A.1 := ENNReal.toReal_nonneg
  have hTri := abs_sub_le (KeyInd1KeyRoAdvantageReal S P A.1) (keyInd1KeyAdvG3 S P A.1) 0
  rw [sub_zero, abs_of_nonneg hNonneg, sub_zero, abs_of_nonneg hG3Nonneg] at hTri
  have hReal : (KeyInd1KeyRoAdvantage S P A.1).toReal ≤
      pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on δR
        (GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A)).toReal
        (KemShCr P (shcrReductionKeyInd1KeyActive S b A)).toReal
        (GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A)).toReal := by
    dsimp only at h03
    simp only [KeyInd1KeyRoAdvantageReal, GapSigEufCmaReal, KemShCrReal, GapDhWithSignReal]
      at h03 hG hTri
    unfold pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndBoundActiveReal
      kemDecapsFailureTermActiveReal
    dsimp only
    set_option exponentiation.threshold 512 in
    linarith
  have hd : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal (KeyInd1KeyRoAdvantage_ne_top S P A.1),
    ofReal_pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on hd
      (GapSigEufCma_ne_top P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A))
      (KemShCr_ne_top P (shcrReductionKeyInd1KeyActive S b A))
      (GapDhWithSign_ne_top P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A))]
    at hOfReal
  exact hOfReal.trans (pqxdhKeyIndAdvantageBoundActiveδ_mono_δ (min_le_left δ 1))

/-! ## 3. Drop-in Word-RAM witness bridge to `PqxdhKeyIndAbstractδAt` -/

/-- Drop-in bridge from Word-RAM witness realizations of the three shallow VCVio `KeyInd`
reductions (`sigReductionKeyInd1KeyActive`, `shcrReductionKeyInd1KeyActive`,
`fgKeyInd1KeyGapDhActiveAdv4`) directly to `PqxdhKeyIndAbstractδAt D_red S`. -/
theorem pqxdhKeyIndAbstractδAt_of_ram_witnesses (D_red : ℕ) (S : Setup)
    (hSig : SetupFits32 S →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := n + 2 ^ 18
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∃ sigAdv : GapSigEufCmaAdv,
            (sigAdv.Bounded ∧
              sigAdv.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              sigAdv.q_ddh ≤ gdhQueryBudget S b ∧
              sigAdv.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH D_red D_A) sigAdv ∧
            GapSigEufCma P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A) ≤
              GapSigEufCma P P.isValidDhTriple sigAdv)
    (hShcr : SetupFits32 S →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := n + 2 ^ 18
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∃ shcrAdv : KemShCrAdv,
            (shcrAdv.Bounded ∧ shcrAdv.q_prim ≤ primQueryBudget S b) ∧
            KemShCrNativeRAMWithin w (2 * pqxdhTimeH S b b.q_ro T_A nIO)
              (pqxdhDescH D_red D_A) shcrAdv ∧
            KemShCr P (shcrReductionKeyInd1KeyActive S b A) ≤ KemShCr P shcrAdv)
    (hGdh : SetupFits32 S →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := n + 2 ^ 18
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∃ gdhAdv : GapDhWithSignAdv,
            (gdhAdv.Bounded ∧
              gdhAdv.q_ddh ≤ gdhQueryBudget S b ∧
              gdhAdv.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
              gdhAdv.q_prim ≤ gdhPrimQueryBudget S b) ∧
            GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH D_red D_A) gdhAdv ∧
            GapDhWithSign P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) ≤
              GapDhWithSign P P.isValidDhTriple P.pow8 gdhAdv) :
    PqxdhKeyIndAbstractδAt D_red S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA
  obtain ⟨sigAdv, hSigQ, hSigR, hSigLe⟩ :=
    hSig hS P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
  obtain ⟨shcrAdv, hShcrQ, hShcrR, hShcrLe⟩ :=
    hShcr hS P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
  obtain ⟨gdhAdv, hGdhQ, hGdhR, hGdhLe⟩ :=
    hGdh hS P hP hSpqr b w n T_A D_A hw hn hnMax hOK hDA A hA
  refine (pqxdhKeyInd_shallow_security S P hP δ hδ b A).trans ?_
  unfold pqxdhKeyIndInSecBoundδ
  exact pqxdhKeyIndAdvantageBoundActiveδ_mono
    (hSigLe.trans (le_inSecGapSig hSigQ hSigR))
    (hShcrLe.trans (le_inSecKemShCr hShcrQ hShcrR))
    (hGdhLe.trans (le_inSecGapDh hGdhQ hGdhR))

/-- Monotonicity of `PqxdhKeyIndAbstractδAt` in the reduction advice budget `D_red`. -/
theorem pqxdhKeyIndAbstractδAt_mono {D₁ D₂ : ℕ} {S : Setup} (hD : D₁ ≤ D₂)
    (h : PqxdhKeyIndAbstractδAt D₁ S) : PqxdhKeyIndAbstractδAt D₂ S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA
  refine (h hS P hP hSpqr δ hδ b w n T_A D_A hw hn hnMax hOK hDA A hA).trans ?_
  have hDesc : pqxdhDescH D₁ D_A ≤ pqxdhDescH D₂ D_A := by
    unfold pqxdhDescH
    exact Nat.add_le_add_right (Nat.add_le_add_left hD _) _
  unfold pqxdhKeyIndInSecBoundδ
  refine pqxdhKeyIndAdvantageBoundActiveδ_mono ?_ ?_ ?_
  · refine iSup_le fun B => iSup_le fun hB =>
      iSup_le fun ⟨g, ⟨Sp, r, p, dOut, hBits, hRun⟩, hRunEq⟩ => ?_
    exact le_inSecGapSig hB ⟨g, ⟨Sp, r, p, dOut, Nat.le_trans hBits hDesc, hRun⟩, hRunEq⟩
  · refine iSup_le fun B => iSup_le fun hB =>
      iSup_le fun ⟨ch, fi, ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hT, hBits, hRun⟩, hCh, hFi⟩ => ?_
    exact le_inSecKemShCr hB ⟨ch, fi,
      ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hT, Nat.le_trans hBits hDesc, hRun⟩, hCh, hFi⟩
  · refine iSup_le fun B => iSup_le fun hB =>
      iSup_le fun ⟨g, ⟨Sp, r, p, dOut, hBits, hRun⟩, hRunEq⟩ => ?_
    exact le_inSecGapDh hB ⟨g, ⟨Sp, r, p, dOut, Nat.le_trans hBits hDesc, hRun⟩, hRunEq⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShallowCombiner
