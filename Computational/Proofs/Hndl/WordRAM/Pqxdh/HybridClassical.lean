/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveCollisions
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrEval
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigEval
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyStop
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhEq
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrEq
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigEq
import Computational.Proofs.SignalPqxdh.Delta.KeyInd.Coupling
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingD
import Computational.Proofs.SignalPqxdh.Security.RoKemHop1Key
import Computational.Proofs.SignalPqxdh.Security.SigHop1Key
import Computational.Proofs.SignalPqxdh.Security.SigHop1KeyA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# Classical DH Security Half for the Hybrid `min` Companion (`KeyInd1KeyHybridRo`)

Untrusted, proof-side only (`std3` axioms only). Proves that `KeyInd1KeyHybridRo S P A.1`
(random-oracle handshake with simultaneous classical DH and post-quantum PQSPK freshness checks)
satisfies the exact same activity-bounded classical security inequality as `KeyInd1KeyRoAdvantage`,
evaluated at the exact same kind-split compiled reductions
`(pqxdhKeyInd1KeyKindCostedSims S).eval.{sig, shcr, gdh}`:

1. **G0 → G3 abort hops (§1):**
   Applies `abs_sub_boolBias_abort_or_le` four times on top of the base hybrid abort
   `!(keyInd1KeyAllTestedClean P st && allTestedHndl P st)` to bound
   `|KeyInd1KeyHybridRoReal - hybridAdvG3|` by the already-proved active collision, signature,
   and `KemShCr` bounds on `runKeyInd1KeySim` / `runKeyInd1KeyShCrSim`.
2. **G3 → G3.5 coupling (§2):**
   Extends `KeyInd1KeyGapDh.kiCoupling1Key` to `finalizeKeyIndHybridG3` using the fact that
   `allTestedHndl P st` depends only on non-`roCache` state fields (invariant under `randLens`,
   `roLens`, and `LazyTagCacheAgree`) and `isKeyIndG3Abort` forces `finalizeKeyIndHybridG3 = $ᵗ Bool`.
3. **Final classical bound (`keyInd1KeyHybridRo_le_classical`, §3):**
   Combines §1–§2 with `KeyInd1KeyActiveGapDhUnion` and `KeyInd1KeyKind{Sig,Shcr,GapDh}Eq`.
-/

public section

set_option autoImplicit false

open scoped MeasureTheory
open Proofs.SignalPqxdh.Security (KeyIndAdvCutoffState KeyIndLazyState LazyTagCacheAgree badKemShCrProbKeyInd1Key badKeyIndFgAny4 badKeyIndFgAny_runKeyIndAdvG3Sim1Key_eq_runKeyIndFgSim1Key evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true hasBadKemShCrRecords isKeyIndG3Abort lazyStop lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false lazyTagCacheAgree_empty map_base_fullKeyInd1KeyShCrImpl_false map_proj_simulateQ pqxdhKeyInd1KeyShCrImpl pqxdhKeyIndAdvG3Impl1Key pqxdhKeyIndAdvTagImpl1Key pqxdhKeyIndAdvTestImpl1Key pqxdhKeyIndShCrImpl1Key randLens relCoupled_pqxdhKeyIndAdvTagImpl1Key_false_false_step relEagerTag_empty resolveLazyBase resolveLazyShCr resolveRespEntry resolveSessionEntry roLens runKeyInd1KeyShCrSim runKeyIndAdvG3Sim1Key runKeyIndAdvG3Sim1Key_shCr runKeyIndShCrSim1Key simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv simulateQ_relCoupled_or_stop two_mul_toReal_uniformBool_bind_eq_add_fg validTagState_of_mem_support_simulateQ1Key withAdvRoCache withSecbAdv withShCrRoCache)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key)
open Proofs.SignalPqxdh.Security.PqxdhDelta (evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false hasBadKemCorrRecords hasBadKemCorrRecords_runKeyIndAdvG3Sim1Key_eq_runKeyIndShCrSim1Key ki1KeyStop)
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignReal GapDhWithSign_ne_top GapSigEufCma GapSigEufCmaReal GapSigEufCma_ne_top KemDeltaCorrect KemDeltaCorrectReal KemShCr KemShCrReal KemShCr_ne_top KeyIndAdversary KeyIndInitiatorEntry KeyIndRespEntry KeyIndState Primitives PrincipalEntry QueryBudget Setup SpkBundleEntry activeDhCount activeIdCount activeOpkCount activeSendCount activeSendOpkCount activeSpkCount isKeyIndInitStillFresh isKeyIndRespStillFresh keyIndSpec pqxdhKeyIndBoundActiveReal pqxdhKeyIndImpl1KeyRo)
open SignalPqxdh.Security (abs_sub_boolBias_abort_or_le allHonestEcPksKeyInd allInitDh2sKeyInd badSigNoCollProbKeyInd1Key ecCollProbKeyInd1Key hasBadSigKeyInd hasDuplicateBytes hasDuplicateBytes_append_of_left hasEcPkCollisionKeyInd hasKemPkCollisionKeyInd kemCollProbKeyInd1Key kemDecapsFailureTermActiveReal keyInd1KeyAllTestedClean noPrinPkColl ofReal_pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndAdvantageBoundActiveδ pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndAdvantageBoundActiveδ_mono_δ runKeyInd1KeySim)
open SignalPqxdh.Security.Abstract (KeyInd1KeyHybridRo pqxdhKeyInd1KeyHybridExpForHandshake)
open SignalPqxdh.Security.RoKem (KeyIndShCrState)

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.HybridClassical

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveCollisions
  (ecCollProbKeyInd1Key_active_le kemCollProbKeyInd1Key_active_le)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
  (prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active
   prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
  (prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
  (prob_badKeyIndFgDh2OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
  (prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
  (keyIndActiveLengths_of_runKeyIndFgSim1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
  (fgActiveTotalIndexCount pqxdhKeyInd1KeyActiveCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrEval
  (kemShCrReal_shcrKeyInd1KeyActiveAtomicProg_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
  (badKemShCrProbKeyInd1Key_le_kemShCr_active prob_hasBadKemCorrRecords_1Key_le_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigEval
  (gapSigEufCmaReal_sigKeyInd1KeyActiveAtomicProg_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop
  (badSigNoCollProbKeyInd1Key_le_gapSigEufCma_active)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhEq
  (gapDhWithSignReal_keyInd1KeyKind_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrEq
  (kemShCrReal_keyInd1KeyKind_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigEq
  (gapSigEufCmaReal_keyInd1KeyKind_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
  (gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq)

/-! ## §1. Hybrid G0 → G3 Experiments & Abort Hops -/

private def allTestedHndl {S : Setup} (P : Primitives) (st : KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
    !s.tested || isKeyIndInitStillFresh P false st.principals st.spkBundles st.respSessions s) &&
  st.respSessions.all (fun r =>
    !r.tested || isKeyIndRespStillFresh P false st.principals st.spkBundles st.sessions r)

private def hybridClean {S : Setup} (P : Primitives) (st : KeyIndState S) : Bool :=
  keyInd1KeyAllTestedClean P st && allTestedHndl P st

private def hybridExp0 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeySim S P A >>= fun (secb, b', st) =>
    if !hybridClean P st then $ᵗ Bool else pure (b' == secb)

private def hybridExp0_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeySim S P A >>= fun (secb, b', st) =>
    if !hybridClean P st || hasEcPkCollisionKeyInd P st then $ᵗ Bool else pure (b' == secb)

private def hybridExp2 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeySim S P A >>= fun (secb, b', st) =>
    if (!hybridClean P st || hasEcPkCollisionKeyInd P st) || hasBadSigKeyInd st then
      $ᵗ Bool
    else pure (b' == secb)

private def hybridExp2_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeySim S P A >>= fun (secb, b', st) =>
    if ((!hybridClean P st || hasEcPkCollisionKeyInd P st) || hasBadSigKeyInd st) ||
       hasKemPkCollisionKeyInd st then
      $ᵗ Bool
    else pure (b' == secb)

private def hybridExp2_5ShCr (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeyShCrSim S P A >>= fun (secb, b', hst) =>
    let st := hst.base
    if ((!hybridClean P st || hasEcPkCollisionKeyInd P st) || hasBadSigKeyInd st) ||
       hasKemPkCollisionKeyInd st then
      $ᵗ Bool
    else pure (b' == secb)

private def finalizeKeyIndHybridG3 (S : Setup) (P : Primitives)
    (secb b' : Bool) (hst : KeyIndShCrState S) : ProbComp Bool :=
  if isKeyIndG3Abort P hst || !allTestedHndl P hst.base then
    $ᵗ Bool
  else
    pure (b' == secb)

private def hybridExp3 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeyShCrSim S P A >>= fun (secb, b', hst) =>
    finalizeKeyIndHybridG3 S P secb b' hst

private noncomputable def hybridAdv0 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[hybridExp0 S P A].boolBias).toReal

private noncomputable def hybridAdv0_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[hybridExp0_1 S P A].boolBias).toReal

private noncomputable def hybridAdv2 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[hybridExp2 S P A].boolBias).toReal

private noncomputable def hybridAdv2_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[hybridExp2_1 S P A].boolBias).toReal

private noncomputable def hybridAdv3 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[hybridExp3 S P A].boolBias).toReal

private theorem hybridExp0_eq (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hybridExp0 S P A = pqxdhKeyInd1KeyHybridExpForHandshake S P (pqxdhKeyIndImpl1KeyRo S P) A := by
  simp [hybridExp0, pqxdhKeyInd1KeyHybridExpForHandshake, runKeyInd1KeySim, hybridClean,
    keyInd1KeyAllTestedClean, allTestedHndl, bind_assoc]

private theorem hybridExp2_5ShCr_eq (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hybridExp2_5ShCr S P A = hybridExp2_1 S P A := by
  unfold hybridExp2_5ShCr hybridExp2_1 runKeyInd1KeyShCrSim runKeyInd1KeySim
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro secb
  have hsim := map_proj_simulateQ (SignalPqxdh.Security.RoKem.ShCrState.base (S := S) (Base := KeyIndState S))
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndShCrState S) ProbComp) + pqxdhKeyInd1KeyShCrImpl false S P)
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndState S) ProbComp) + pqxdhKeyIndImpl1KeyRo S P)
    (map_base_fullKeyInd1KeyShCrImpl_false S P)
    A.run { base := SignalPqxdh.KeyIndState.empty S secb }
  rw [← hsim, bind_map_left]
  rfl

private theorem hybridExp3_abort_eq (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    hybridExp3 S P A =
      (runKeyInd1KeyShCrSim S P A >>= fun (secb, b', hst) =>
        let st := hst.base
        if (((!hybridClean P st || hasEcPkCollisionKeyInd P st) || hasBadSigKeyInd st) ||
            hasKemPkCollisionKeyInd st) ||
           hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs then
          $ᵗ Bool
        else pure (b' == secb)) := by
  have hCond : ∀ a b c d e f : Bool,
      ((!a || c || d || e || f) || !b) =
      ((((!(a && b) || c) || d) || e) || f) := by
    intro a b c d e f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  unfold hybridExp3 finalizeKeyIndHybridG3 isKeyIndG3Abort hybridClean keyInd1KeyAllTestedClean
  congr 1; funext ⟨secb, b', hst⟩
  dsimp only
  rw [hCond]

private theorem hybrid_hop_G0_G3_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let n_id := activeIdCount S b.q_on
    let n_spk := activeSpkCount S b.q_on
    let n_send := activeSendCount S b.q_on
    let n_dh := activeDhCount S b.q_on
    |hybridAdv0 S P A.1 - hybridAdv3 S P A.1| ≤
      (n_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple
        ((pqxdhKeyInd1KeyKindCostedSims S).eval.sig b A) +
      ((n_dh * (n_dh - 1) + n_send * (n_send - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 +
      (n_spk : ℝ) * (n_send : ℝ) * KemShCrReal P
        ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A) +
      ((n_spk * (n_spk - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 256 := by
  dsimp only
  have h01 : |hybridAdv0 S P A.1 - hybridAdv0_1 S P A.1| ≤ ecCollProbKeyInd1Key S P A.1 :=
    abs_sub_boolBias_abort_or_le (runKeyInd1KeySim S P A.1)
      (fun (_, _, st) => !hybridClean P st)
      (fun (_, _, st) => hasEcPkCollisionKeyInd P st)
      (fun (secb, b', _) => pure (b' == secb))
  have h12 : |hybridAdv0_1 S P A.1 - hybridAdv2 S P A.1| ≤ badSigNoCollProbKeyInd1Key S P A.1 := by
    have h2eq : hybridExp2 S P A.1 =
        (runKeyInd1KeySim S P A.1 >>= fun (secb, b', st) =>
          if (!hybridClean P st || hasEcPkCollisionKeyInd P st) ||
             (hasBadSigKeyInd st && noPrinPkColl P st.principals) then
            $ᵗ Bool
          else pure (b' == secb)) := by
      unfold hybridExp2
      congr 1; funext ⟨secb, b', st⟩; dsimp only
      have hOr :
          ((!hybridClean P st || hasEcPkCollisionKeyInd P st) || hasBadSigKeyInd st) =
          ((!hybridClean P st || hasEcPkCollisionKeyInd P st) ||
            (hasBadSigKeyInd st && noPrinPkColl P st.principals)) := by
        cases hnp : noPrinPkColl P st.principals
        · have hdup : hasDuplicateBytes (st.principals.map (fun (_, e) => P.pow8 e.ikAPk)) = true := by
            unfold noPrinPkColl at hnp; simpa using hnp
          have hcoll : hasDuplicateBytes (allHonestEcPksKeyInd P st) = true := by
            unfold allHonestEcPksKeyInd
            simp only [SignalPqxdh.Security.HasKeyIndState.toKeyIndState, List.append_assoc]
            exact hasDuplicateBytes_append_of_left _ _ hdup
          have hec : hasEcPkCollisionKeyInd P st = true := by
            unfold hasEcPkCollisionKeyInd; simp [hcoll]
          simp [hec]
        · simp
      rw [hOr]
    unfold hybridAdv0_1 hybridAdv2 badSigNoCollProbKeyInd1Key
    rw [h2eq]
    exact abs_sub_boolBias_abort_or_le (runKeyInd1KeySim S P A.1)
      (fun (_, _, st) => !hybridClean P st || hasEcPkCollisionKeyInd P st)
      (fun (_, _, st) => hasBadSigKeyInd st && noPrinPkColl P st.principals)
      (fun (secb, b', _) => pure (b' == secb))
  have h2_21 : |hybridAdv2 S P A.1 - hybridAdv2_1 S P A.1| ≤ kemCollProbKeyInd1Key S P A.1 :=
    abs_sub_boolBias_abort_or_le (runKeyInd1KeySim S P A.1)
      (fun (_, _, st) => (!hybridClean P st || hasEcPkCollisionKeyInd P st) || hasBadSigKeyInd st)
      (fun (_, _, st) => hasKemPkCollisionKeyInd st)
      (fun (secb, b', _) => pure (b' == secb))
  have h21_3 : |hybridAdv2_1 S P A.1 - hybridAdv3 S P A.1| ≤ badKemShCrProbKeyInd1Key S P A.1 := by
    unfold hybridAdv2_1 hybridAdv3 badKemShCrProbKeyInd1Key
    rw [← hybridExp2_5ShCr_eq S P A.1, hybridExp3_abort_eq S P A.1]
    exact abs_sub_boolBias_abort_or_le (runKeyInd1KeyShCrSim S P A.1)
      (fun (_, _, hst) =>
        ((!hybridClean P hst.base || hasEcPkCollisionKeyInd P hst.base) ||
          hasBadSigKeyInd hst.base) ||
        hasKemPkCollisionKeyInd hst.base)
      (fun (_, _, hst) => hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs)
      (fun (secb, b', _) => pure (b' == secb))
  have hEc := ecCollProbKeyInd1Key_active_le S P hP b A
  have hSig := badSigNoCollProbKeyInd1Key_le_gapSigEufCma_active S P hP b A
  have hKem := kemCollProbKeyInd1Key_active_le S P hP b A
  have hShcr := badKemShCrProbKeyInd1Key_le_kemShCr_active S P hP b A
  dsimp only at hEc hSig hKem hShcr
  rw [gapSigEufCmaReal_keyInd1KeyKind_eq P S b A,
    gapSigEufCmaReal_sigKeyInd1KeyActiveAtomicProg_eq S P b A,
    kemShCrReal_keyInd1KeyKind_eq P S b A,
    kemShCrReal_shcrKeyInd1KeyActiveAtomicProg_eq S P b A]
  have hCast : ((activeSpkCount S b.q_on * activeSendCount S b.q_on : ℕ) : ℝ) *
      KemShCrReal P (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.shcrReductionKeyInd1KeyActive S b A) =
      (activeSpkCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) *
      KemShCrReal P (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.shcrReductionKeyInd1KeyActive S b A) := by
    push_cast; ring
  rw [hCast] at hShcr
  have ht1 := abs_sub_le (hybridAdv0 S P A.1) (hybridAdv0_1 S P A.1) (hybridAdv2 S P A.1)
  have ht2 := abs_sub_le (hybridAdv0 S P A.1) (hybridAdv2 S P A.1) (hybridAdv2_1 S P A.1)
  have ht3 := abs_sub_le (hybridAdv0 S P A.1) (hybridAdv2_1 S P A.1) (hybridAdv3 S P A.1)
  set_option exponentiation.threshold 512 in
  linarith

/-! ## §2. Hybrid G3 → G3.5 Coupling & Active Gap-DH Bound -/

private theorem finalizeKeyIndHybridG3_of_isKeyIndG3Abort (S : Setup) (P : Primitives)
    (secb b' : Bool) (hst : KeyIndShCrState S) (hA : isKeyIndG3Abort P hst = true) :
    finalizeKeyIndHybridG3 S P secb b' hst = $ᵗ Bool := by
  simp [finalizeKeyIndHybridG3, hA]

private theorem finalizeKeyIndHybridG3_withShCrRoCache (S : Setup) (P : Primitives)
    (secb b' : Bool) (c : List (Bytes × SignalPqxdh.DRKey)) (hst : KeyIndShCrState S) :
    finalizeKeyIndHybridG3 S P secb b' (withShCrRoCache c hst) =
      finalizeKeyIndHybridG3 S P secb b' hst := rfl

private theorem isKeyIndInitStillFresh_resolveLazy {S : Setup} (P : Primitives) (useRo : Bool)
    (prins : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (resps : List (KeyIndRespEntry S)) (roCache randCache : List (Bytes × SignalPqxdh.DRKey))
    (s : KeyIndInitiatorEntry S) :
    isKeyIndInitStillFresh P useRo prins spks
        (resps.map (resolveRespEntry roCache randCache))
        (resolveSessionEntry roCache randCache s) =
      isKeyIndInitStillFresh P useRo prins spks resps s := by
  unfold isKeyIndInitStillFresh
  simp only [List.all_map]
  rfl

private theorem isKeyIndRespStillFresh_resolveLazy {S : Setup} (P : Primitives) (useRo : Bool)
    (prins : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (sess : List (KeyIndInitiatorEntry S)) (roCache randCache : List (Bytes × SignalPqxdh.DRKey))
    (r : KeyIndRespEntry S) :
    isKeyIndRespStillFresh P useRo prins spks
        (sess.map (resolveSessionEntry roCache randCache))
        (resolveRespEntry roCache randCache r) =
      isKeyIndRespStillFresh P useRo prins spks sess r := by
  unfold isKeyIndRespStillFresh
  simp only [List.any_map, List.all_map]
  rfl

private theorem allTestedHndl_resolveLazyBase {S : Setup} (P : Primitives)
    (randCache : List (Bytes × SignalPqxdh.DRKey)) (st : KeyIndState S) :
    allTestedHndl P (resolveLazyBase randCache st) = allTestedHndl P st := by
  unfold allTestedHndl resolveLazyBase
  simp only [List.all_map]
  congr 1
  · congr 1; funext s
    exact congrArg (!s.tested || ·)
      (isKeyIndInitStillFresh_resolveLazy P false st.principals st.spkBundles
        st.respSessions st.roCache randCache s)
  · congr 1; funext r
    exact congrArg (!r.tested || ·)
      (isKeyIndRespStillFresh_resolveLazy P false st.principals st.spkBundles
        st.sessions st.roCache randCache r)

private theorem isKeyIndG3Abort_resolveLazyShCr {S : Setup} (P : Primitives)
    (randCache : List (Bytes × SignalPqxdh.DRKey)) (hst : KeyIndShCrState S) :
    isKeyIndG3Abort P (resolveLazyShCr randCache hst) = isKeyIndG3Abort P hst := by
  have hInit := fun s => isKeyIndInitStillFresh_resolveLazy P true hst.base.principals
    hst.base.spkBundles hst.base.respSessions hst.base.roCache randCache s
  have hResp := fun r => isKeyIndRespStillFresh_resolveLazy P true hst.base.principals
    hst.base.spkBundles hst.base.sessions hst.base.roCache randCache r
  have hEc : hasEcPkCollisionKeyInd P (resolveLazyBase randCache hst.base) =
      hasEcPkCollisionKeyInd P hst.base := by
    unfold hasEcPkCollisionKeyInd allHonestEcPksKeyInd allInitDh2sKeyInd resolveLazyBase
    simp only [SignalPqxdh.Security.HasKeyIndState.toKeyIndState, List.map_map]
    rfl
  have hSig : hasBadSigKeyInd (resolveLazyBase randCache hst.base) =
      hasBadSigKeyInd hst.base := by
    unfold hasBadSigKeyInd resolveLazyBase
    simp only [SignalPqxdh.Security.HasKeyIndState.toKeyIndState, List.any_map]
    rfl
  have hKem : hasKemPkCollisionKeyInd (resolveLazyBase randCache hst.base) =
      hasKemPkCollisionKeyInd hst.base := rfl
  have hClean :
      (((resolveLazyBase randCache hst.base).sessions.all fun s =>
          !s.tested ||
            isKeyIndInitStillFresh P true (resolveLazyBase randCache hst.base).principals
              (resolveLazyBase randCache hst.base).spkBundles
              (resolveLazyBase randCache hst.base).respSessions s) &&
        ((resolveLazyBase randCache hst.base).respSessions.all fun r =>
          !r.tested ||
            isKeyIndRespStillFresh P true (resolveLazyBase randCache hst.base).principals
              (resolveLazyBase randCache hst.base).spkBundles
              (resolveLazyBase randCache hst.base).sessions r)) =
      ((hst.base.sessions.all fun s =>
          !s.tested ||
            isKeyIndInitStillFresh P true hst.base.principals hst.base.spkBundles
              hst.base.respSessions s) &&
        (hst.base.respSessions.all fun r =>
          !r.tested ||
            isKeyIndRespStillFresh P true hst.base.principals hst.base.spkBundles
              hst.base.sessions r)) := by
    unfold resolveLazyBase
    simp only [List.all_map, Function.comp_def]
    congr 1
    · congr 1; funext s; exact congrArg (!s.tested || ·) (hInit s)
    · congr 1; funext r; exact congrArg (!r.tested || ·) (hResp r)
  unfold isKeyIndG3Abort resolveLazyShCr
  dsimp only
  simp only [hEc, hSig, hKem, hClean]

private theorem finalizeKeyIndHybridG3_resolveLazyShCr (S : Setup) (P : Primitives)
    (secb b' : Bool) (randCache : List (Bytes × SignalPqxdh.DRKey)) (hst : KeyIndShCrState S) :
    finalizeKeyIndHybridG3 S P secb b' (resolveLazyShCr randCache hst) =
      finalizeKeyIndHybridG3 S P secb b' hst := by
  unfold finalizeKeyIndHybridG3
  rw [isKeyIndG3Abort_resolveLazyShCr, show (resolveLazyShCr randCache hst).base =
    resolveLazyBase randCache hst.base from rfl, allTestedHndl_resolveLazyBase]

private theorem finalizeKeyIndHybridG3_eq_of_lazyTagCacheAgree {S : Setup} (P : Primitives)
    (b : Bool) (lst5 lst6 : KeyIndLazyState S) (hAg : LazyTagCacheAgree lst5 lst6) :
    finalizeKeyIndHybridG3 S P true b lst5.adv.shCr =
      finalizeKeyIndHybridG3 S P true b lst6.adv.shCr := by
  have hView : (withAdvRoCache [] lst5.adv).shCr = (withAdvRoCache [] lst6.adv).shCr :=
    congrArg Proofs.SignalPqxdh.Security.KeyIndAdvCutoffState.shCr hAg.1
  dsimp only [withAdvRoCache] at hView
  rw [← finalizeKeyIndHybridG3_withShCrRoCache S P true b ([] : List (Bytes × SignalPqxdh.DRKey))
        lst5.adv.shCr,
      ← finalizeKeyIndHybridG3_withShCrRoCache S P true b ([] : List (Bytes × SignalPqxdh.DRKey))
        lst6.adv.shCr,
      hView]

private theorem evalDist_simulateQ_testImpl1Key_hybridG3_eq_tagImpl1Key_false_false
    {S : Setup} (testReal : Bool) (P : Primitives) (secb : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    let initTrue : KeyIndAdvCutoffState S :=
      { shCr := { base := SignalPqxdh.KeyIndState.empty S true }, advRoLog := [] }
    let fullTest := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key testReal S P
    let full00 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false testReal S P
    𝒟[(simulateQ fullTest oa).run initTrue >>=
        fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.shCr] =
      𝒟[(simulateQ full00 oa).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
        fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.adv.shCr] := by
  intro initTrue fullTest full00
  rw [evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true testReal P
    (fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.shCr)
    (fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.adv.shCr)
    (fun _ _ _ ⟨hEq, _⟩ => by
      subst hEq
      exact congrArg evalDist (finalizeKeyIndHybridG3_resolveLazyShCr S P secb _ _ _))
    oa initTrue (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) (relEagerTag_empty S)]
  exact evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false testReal P oa
    (Proofs.SignalPqxdh.Security.CacheLens.IsInvariant.of_cache_indep (randLens S) _ (fun _ _ _ => rfl))
    (Proofs.SignalPqxdh.Security.CacheLens.IsInvariant.of_cache_indep (roLens S) _ (fun _ _ _ => rfl))
    (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S)

private def hybridBranch (secb : Bool) (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp Bool :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvG3Impl1Key S P
  (simulateQ impl A.run).run { shCr := { base := SignalPqxdh.KeyIndState.empty S secb }, advRoLog := [] } >>=
    fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.shCr

private theorem hybridAdv3_eq_abs_sub_branch (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    hybridAdv3 S P A =
      |(𝒟[hybridBranch true S P A] {true}).toReal -
       (𝒟[hybridBranch false S P A] {true}).toReal| := by
  have hImpl : pqxdhKeyInd1KeyShCrImpl false S P = pqxdhKeyIndShCrImpl1Key false S P := by
    funext q; cases q <;> rfl
  have hRun : runKeyInd1KeyShCrSim S P A = runKeyIndShCrSim1Key S P A := by
    unfold runKeyInd1KeyShCrSim runKeyIndShCrSim1Key; rw [hImpl]
  have hExp : hybridExp3 S P A =
      ($ᵗ Bool >>= fun secb =>
        let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvG3Impl1Key S P
        (simulateQ impl A.run).run
            { shCr := { base := SignalPqxdh.KeyIndState.empty S secb }, advRoLog := [] } >>=
          fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.shCr) := by
    unfold hybridExp3
    rw [hRun, ← runKeyIndAdvG3Sim1Key_shCr S P A, bind_map_left]
    unfold runKeyIndAdvG3Sim1Key
    simp only [bind_assoc, pure_bind, Prod.map, id_eq]
  have hDist :
      𝒟[hybridExp3 S P A] =
      𝒟[do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if secb then hybridBranch true S P A else hybridBranch false S P A
        return (secb == z)] := by
    rw [hExp]
    unfold hybridBranch
    simp only [bind_assoc]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
    cases secb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', finalHst⟩ _ => ?_
      unfold finalizeKeyIndHybridG3
      split_ifs
      · have hSwap : (($ᵗ Bool : ProbComp Bool) >>= fun z => pure (z == false)) =
            (($ᵗ Bool : ProbComp Bool) >>= fun z => pure (false == z)) := by
          congr 1; funext z; cases z <;> rfl
        exact ((congrArg evalDist hSwap).symm.trans
          (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformBool_beq false).evalDist_eq).symm
      · cases b' <;> simp
    | true =>
      simp only [↓reduceIte]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', finalHst⟩ _ => ?_
      unfold finalizeKeyIndHybridG3
      split_ifs
      · have hSwapT : (($ᵗ Bool : ProbComp Bool) >>= fun z => pure (z == true)) =
            (($ᵗ Bool : ProbComp Bool) >>= fun z => pure (true == z)) := by
          congr 1; funext z; cases z <;> rfl
        exact ((congrArg evalDist hSwapT).symm.trans
          (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformBool_beq true).evalDist_eq).symm
      · cases b' <;> simp
  unfold hybridAdv3
  rw [hDist, evalDist_boolBias_bind_uniformBool, MeasureTheory.Measure.toReal_boolDist]

private theorem hybridCoupling (S : Setup) (P : Primitives) (maxLen : ℕ)
    (A : KeyIndAdversary S)
    (hStop :
      ∀ (testReal : Bool),
        let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (KeyIndLazyState S) ProbComp) +
          pqxdhKeyIndAdvTagImpl1Key false false testReal S P
        ∀ p ∈ support ((simulateQ full A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S)),
          lazyStop p.2.adv = true →
          badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog = true ∨
          isKeyIndG3Abort P p.2.adv.shCr = true ∨
          hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs = true) :
    hybridAdv3 S P A ≤
      2 * (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
        pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal +
      (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal := by
  let initFalse : KeyIndAdvCutoffState S :=
    { shCr := { base := SignalPqxdh.KeyIndState.empty S false }, advRoLog := [] }
  let initTrue : KeyIndAdvCutoffState S :=
    { shCr := { base := SignalPqxdh.KeyIndState.empty S true }, advRoLog := [] }
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvG3Impl1Key S P
  let implF := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key false S P
  let implT := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key true S P
  let fullF := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false false S P
  let fullT := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false true S P
  have hUnifTrue : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = (1 / 2 : ℝ≥0∞) := by simp
  have hRel := (simulateQ_relCoupled_or_stop
      (pqxdhKeyIndAdvTagImpl1Key false false false S P)
      (pqxdhKeyIndAdvTagImpl1Key false false true S P)
      LazyTagCacheAgree (fun s => lazyStop s.adv) (fun s => lazyStop s.adv)
      (fun q s5 hStop5 _ hy =>
        lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false false P q s5 hStop5 hy)
      (fun q s6 hStop6 _ hy =>
        lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false true P q s6 hStop6 hy)
      (relCoupled_pqxdhKeyIndAdvTagImpl1Key_false_false_step P)
      A.run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S)
      (lazyTagCacheAgree_empty S)).and_support
  have hSym := hRel.evalDist_bind_le_sym_half
    (fun p5 => badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog ||
      hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)
    (fun p6 => badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog ||
      hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)
    (fun p5 => finalizeKeyIndHybridG3 S P true p5.1 p5.2.adv.shCr)
    (fun p6 => finalizeKeyIndHybridG3 S P true p6.1 p6.2.adv.shCr)
    (by
      rintro p5 p6 ⟨⟨hEq, hAg⟩ | ⟨hs5, hs6⟩, hp5, hp6⟩
      · left
        rw [hEq, finalizeKeyIndHybridG3_eq_of_lazyTagCacheAgree P p6.1 p5.2 p6.2 hAg]
      · right
        constructor
        · rcases hStop false p5 hp5 hs5 with hb5 | ha5 | hc5
          · exact Or.inl (by simp [hb5])
          · exact Or.inr (by
              rw [finalizeKeyIndHybridG3_of_isKeyIndG3Abort S P true p5.1 p5.2.adv.shCr ha5,
                  hUnifTrue])
          · exact Or.inl (by simp [hc5])
        · rcases hStop true p6 hp6 hs6 with hb6 | ha6 | hc6
          · exact Or.inl (by simp [hb6])
          · exact Or.inr (by
              rw [finalizeKeyIndHybridG3_of_isKeyIndG3Abort S P true p6.1 p6.2.adv.shCr ha6,
                  hUnifTrue])
          · exact Or.inl (by simp [hc6]))
  have hOrF := Proofs.SignalPqxdh.Security.PqxdhDelta.KICoupling.evalDist_bind_pure_or_le
    ((simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S))
    (fun p5 => badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog)
    (fun p5 => hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)
  have hOrT := Proofs.SignalPqxdh.Security.PqxdhDelta.KICoupling.evalDist_bind_pure_or_le
    ((simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S))
    (fun p6 => badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog)
    (fun p6 => hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)
  have hSym1 :
      𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
          fun p5 => finalizeKeyIndHybridG3 S P true p5.1 p5.2.adv.shCr] {true} ≤
        𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
          fun p6 => finalizeKeyIndHybridG3 S P true p6.1 p6.2.adv.shCr] {true} +
        (1 / 2 : ℝ≥0∞) *
        ((𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog)] {true} +
          𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog)] {true}) +
         (𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)] {true} +
          𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)] {true})) := by
    calc 𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => finalizeKeyIndHybridG3 S P true p5.1 p5.2.adv.shCr] {true}
        ≤ _ := hSym.1
      _ ≤ 𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => finalizeKeyIndHybridG3 S P true p6.1 p6.2.adv.shCr] {true} +
          (1 / 2 : ℝ≥0∞) * (𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog)] {true} +
           𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)] {true}) +
          (1 / 2 : ℝ≥0∞) * (𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog)] {true} +
           𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)] {true}) :=
          add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hOrF zero_le) _)
            (mul_le_mul_of_nonneg_left hOrT zero_le)
      _ = _ := by ring
  have hSym2 :
      𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
          fun p6 => finalizeKeyIndHybridG3 S P true p6.1 p6.2.adv.shCr] {true} ≤
        𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
          fun p5 => finalizeKeyIndHybridG3 S P true p5.1 p5.2.adv.shCr] {true} +
        (1 / 2 : ℝ≥0∞) *
        ((𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog)] {true} +
          𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog)] {true}) +
         (𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)] {true} +
          𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)] {true})) := by
    calc 𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => finalizeKeyIndHybridG3 S P true p6.1 p6.2.adv.shCr] {true}
        ≤ _ := hSym.2
      _ ≤ 𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => finalizeKeyIndHybridG3 S P true p5.1 p5.2.adv.shCr] {true} +
          (1 / 2 : ℝ≥0∞) * (𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog)] {true} +
           𝒟[(simulateQ fullF A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p5 => pure (hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)] {true}) +
          (1 / 2 : ℝ≥0∞) * (𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog)] {true} +
           𝒟[(simulateQ fullT A.run).run (Proofs.SignalPqxdh.Security.KeyIndLazyState.empty S) >>=
            fun p6 => pure (hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)] {true}) :=
          add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hOrF zero_le) _)
            (mul_le_mul_of_nonneg_left hOrT zero_le)
      _ = _ := by ring
  rw [← evalDist_simulateQ_testImpl1Key_hybridG3_eq_tagImpl1Key_false_false false P true A.run,
      ← evalDist_simulateQ_testImpl1Key_hybridG3_eq_tagImpl1Key_false_false true P true A.run,
      ← evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false false P maxLen A.run,
      ← evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false true P maxLen A.run,
      ← evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false false P A.run,
      ← evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false true P A.run]
    at hSym1 hSym2
  have hBrF : hybridBranch false S P A =
      ((simulateQ implF A.run).run initTrue >>= fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.shCr) := by
    unfold hybridBranch
    have hInit : initFalse = withSecbAdv false initTrue := rfl
    change ((simulateQ impl A.run).run initFalse >>= _) = _
    rw [hInit, simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv false P A.run initTrue, bind_map_left]
    rfl
  have hBrT : hybridBranch true S P A =
      ((simulateQ implT A.run).run initTrue >>= fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.shCr) := by
    unfold hybridBranch
    have hInit : initTrue = withSecbAdv true initTrue := rfl
    change ((simulateQ impl A.run).run initTrue >>= _) = _
    conv_lhs => rw [hInit]
    rw [simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv true P A.run initTrue, bind_map_left]
    rfl
  have hBadF : ((simulateQ implF A.run).run initTrue >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)) =
      ((simulateQ impl A.run).run initFalse >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)) := by
    have hInit : initFalse = withSecbAdv false initTrue := rfl
    rw [hInit, simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv false P A.run initTrue, bind_map_left]
    rfl
  have hBadT : ((simulateQ implT A.run).run initTrue >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)) =
      ((simulateQ impl A.run).run initTrue >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)) := by
    have hInit : initTrue = withSecbAdv true initTrue := rfl
    conv_rhs => rw [hInit]
    rw [simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv true P A.run initTrue, bind_map_left]
    rfl
  have hCorrF : ((simulateQ implF A.run).run initTrue >>= fun p =>
      pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)) =
      ((simulateQ impl A.run).run initFalse >>= fun p =>
      pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)) := by
    have hInit : initFalse = withSecbAdv false initTrue := rfl
    rw [hInit, simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv false P A.run initTrue, bind_map_left]
    rfl
  have hCorrT : ((simulateQ implT A.run).run initTrue >>= fun p =>
      pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)) =
      ((simulateQ impl A.run).run initTrue >>= fun p =>
      pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)) := by
    have hInit : initTrue = withSecbAdv true initTrue := rfl
    conv_rhs => rw [hInit]
    rw [simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv true P A.run initTrue, bind_map_left]
    rfl
  rw [← hBrF, ← hBrT, hBadF, hBadT, hCorrF, hCorrT] at hSym1 hSym2
  have hBadSum :
      2 * (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
        pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal =
      (𝒟[(simulateQ impl A.run).run initFalse >>= fun p =>
        pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true}).toReal +
      (𝒟[(simulateQ impl A.run).run initTrue >>= fun p =>
        pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true}).toReal := by
    rw [← badKeyIndFgAny_runKeyIndAdvG3Sim1Key_eq_runKeyIndFgSim1Key]
    unfold runKeyIndAdvG3Sim1Key; simp only [bind_assoc, pure_bind]
    exact two_mul_toReal_uniformBool_bind_eq_add_fg (fun secb =>
      (simulateQ impl A.run).run
        { shCr := { base := SignalPqxdh.KeyIndState.empty S secb }, advRoLog := [] } >>=
        fun p => pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog))
  have hCorrSum :
      2 * (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal =
      (𝒟[(simulateQ impl A.run).run initFalse >>= fun p =>
        pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true}).toReal +
      (𝒟[(simulateQ impl A.run).run initTrue >>= fun p =>
        pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true}).toReal := by
    rw [← hasBadKemCorrRecords_runKeyIndAdvG3Sim1Key_eq_runKeyIndShCrSim1Key]
    unfold runKeyIndAdvG3Sim1Key; simp only [bind_assoc, pure_bind]
    exact two_mul_toReal_uniformBool_bind_eq_add_fg (fun secb =>
      (simulateQ impl A.run).run
        { shCr := { base := SignalPqxdh.KeyIndState.empty S secb }, advRoLog := [] } >>=
        fun p => pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs))
  have hfF : 𝒟[hybridBranch false S P A] {true} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have hfT : 𝒟[hybridBranch true S P A] {true} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have hfBF : 𝒟[(simulateQ impl A.run).run initFalse >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hfBT : 𝒟[(simulateQ impl A.run).run initTrue >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hfCF : 𝒟[(simulateQ impl A.run).run initFalse >>= fun p =>
      pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hfCT : 𝒟[(simulateQ impl A.run).run initTrue >>= fun p =>
      pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true} ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have hfBad : _ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfBF, hfBT⟩
  have hfCorr : _ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfCF, hfCT⟩
  have hfTot : _ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfBad, hfCorr⟩
  have hfHalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hfHalfTot : (1 / 2 : ℝ≥0∞) *
      ((𝒟[(simulateQ impl A.run).run initFalse >>= fun p =>
          pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true} +
        𝒟[(simulateQ impl A.run).run initTrue >>= fun p =>
          pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true}) +
       (𝒟[(simulateQ impl A.run).run initFalse >>= fun p =>
          pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true} +
        𝒟[(simulateQ impl A.run).run initTrue >>= fun p =>
          pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true})) ≠ ⊤ :=
    ENNReal.mul_ne_top hfHalf hfTot
  have hHalfToReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have h1r := (ENNReal.toReal_le_toReal hfF (ENNReal.add_ne_top.mpr ⟨hfT, hfHalfTot⟩)).mpr hSym1
  have h2r := (ENNReal.toReal_le_toReal hfT (ENNReal.add_ne_top.mpr ⟨hfF, hfHalfTot⟩)).mpr hSym2
  rw [ENNReal.toReal_add hfT hfHalfTot, ENNReal.toReal_mul, hHalfToReal,
      ENNReal.toReal_add hfBad hfCorr,
      ENNReal.toReal_add hfBF hfBT, ENNReal.toReal_add hfCF hfCT] at h1r
  rw [ENNReal.toReal_add hfF hfHalfTot, ENNReal.toReal_mul, hHalfToReal,
      ENNReal.toReal_add hfBad hfCorr,
      ENNReal.toReal_add hfBF hfBT, ENNReal.toReal_add hfCF hfCT] at h2r
  have hFgNonneg : 0 ≤ (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
      pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal :=
    ENNReal.toReal_nonneg
  rw [hybridAdv3_eq_abs_sub_branch]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ## §3. Headline Classical Security Bound for `KeyInd1KeyHybridRo` -/

/-- **Classical DH security half for the hybrid `min` companion (`KeyInd1KeyHybridRo`):**
bounds `KeyInd1KeyHybridRo S P A.1` by the exact same activity-bounded classical bound as
`KeyInd1KeyRoAdvantage`, evaluated on the exact same compiled kind-split reductions
`(pqxdhKeyInd1KeyKindCostedSims S).eval.{sig, shcr, gdh}`. -/
theorem keyInd1KeyHybridRo_le_classical (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHybridRo S P A.1 ≤
      pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
        (GapSigEufCma P P.isValidDhTriple ((pqxdhKeyInd1KeyKindCostedSims S).eval.sig b A))
        (KemShCr P ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A))
        (GapDhWithSign P P.isValidDhTriple P.pow8 ((pqxdhKeyInd1KeyKindCostedSims S).eval.gdh b A)) := by
  let δR := (min δ 1).toReal
  have hδR : KemDeltaCorrectReal P δR := hδ.min_one_real
  have h03 := hybrid_hop_G0_G3_le S P hP b A
  have hC := hybridCoupling S P b.q_ro A.1 fun testReal p hp hS =>
    ki1KeyStop S P hP b.q_ro p.2.adv
      (validTagState_of_mem_support_simulateQ1Key P false false testReal b A p hp) hS
  have hG := prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs S P b A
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
  have hCorr :
      (𝒟[runKeyIndShCrSim1Key S P A.1 >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
        (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δR :=
    prob_hasBadKemCorrRecords_1Key_le_active S P δR hδR b A
  have hGdhEq :
      GapDhWithSignReal P P.isValidDhTriple P.pow8
          ((pqxdhKeyInd1KeyKindCostedSims S).eval.gdh b A) =
        GapDhWithSignReal P P.isValidDhTriple P.pow8
          (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow.fgKeyInd1KeyGapDhActiveAdv4 S b A) := by
    rw [gapDhWithSignReal_keyInd1KeyKind_eq P S b A,
      gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq]
  rw [← hGdhEq] at hG
  have hTot :
      (fgActiveTotalIndexCount S b.q_on : ℝ) =
      (activeSpkCount S b.q_on : ℝ) *
        ((activeIdCount S b.q_on : ℝ) + (activeSendCount S b.q_on : ℝ)) +
      (activeIdCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) +
      (activeOpkCount S b.q_on : ℝ) * (activeSendOpkCount S b.q_on : ℝ) := by
    unfold fgActiveTotalIndexCount; push_cast; ring
  rw [hTot] at hG
  have hTerm : (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δR =
      kemDecapsFailureTermActiveReal S b.q_on δR := rfl
  have hNonneg0 : 0 ≤ hybridAdv0 S P A.1 := ENNReal.toReal_nonneg
  have hNonneg3 : 0 ≤ hybridAdv3 S P A.1 := ENNReal.toReal_nonneg
  have htri := abs_sub_le (hybridAdv0 S P A.1) (hybridAdv3 S P A.1) 0
  rw [sub_zero, abs_of_nonneg hNonneg0, sub_zero, abs_of_nonneg hNonneg3] at htri
  have hReal : (KeyInd1KeyHybridRo S P A.1).toReal ≤
      pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on δR
        (GapSigEufCma P P.isValidDhTriple ((pqxdhKeyInd1KeyKindCostedSims S).eval.sig b A)).toReal
        (KemShCr P ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A)).toReal
        (GapDhWithSign P P.isValidDhTriple P.pow8 ((pqxdhKeyInd1KeyKindCostedSims S).eval.gdh b A)).toReal := by
    have h0eq : hybridAdv0 S P A.1 = (KeyInd1KeyHybridRo S P A.1).toReal := by
      unfold hybridAdv0 KeyInd1KeyHybridRo; rw [hybridExp0_eq]
    rw [h0eq] at h03 htri
    simp only [GapSigEufCmaReal, KemShCrReal, GapDhWithSignReal] at h03 hG
    unfold pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndBoundActiveReal
    dsimp only at h03 ⊢
    set_option exponentiation.threshold 512 in
    linarith
  have hd : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hHybridNeTop : KeyInd1KeyHybridRo S P A.1 ≠ ⊤ := MeasureTheory.Measure.boolBias_ne_top _
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal hHybridNeTop,
    ofReal_pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on hd
      (GapSigEufCma_ne_top P P.isValidDhTriple _)
      (KemShCr_ne_top P _)
      (GapDhWithSign_ne_top P P.isValidDhTriple P.pow8 _)] at hOfReal
  exact hOfReal.trans (pqxdhKeyIndAdvantageBoundActiveδ_mono_δ (min_le_left δ 1))

end Computational.Proofs.Hndl.WordRAM.Pqxdh.HybridClassical
