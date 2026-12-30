/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyIndDefs
import Computational.Proofs.SignalPqxdh.Delta.KeyInd.CorrAt
import Computational.Proofs.SignalPqxdh.Delta.KeyInd.Coupling
import Computational.Proofs.SignalPqxdh.Delta.KeyInd.Stop
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# One-Key PQXDH `G3 -> G3.5` Hop under Imperfect KEM Correctness
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-! ## `G3 -> G3.5` coupling -/

theorem evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false
    {S : Setup} (testReal : Bool) (P : Primitives) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    let initTrue : KeyIndAdvCutoffState S := { shCr := { base := KeyIndState.empty S true }, advRoLog := [] }
    let fullTest := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndAdvCutoffState S) ProbComp) +
      pqxdhKeyIndAdvTestImpl1Key testReal S P
    let full00 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
      pqxdhKeyIndAdvTagImpl1Key false false testReal S P
    𝒟[(_root_.simulateQ fullTest oa).run initTrue >>=
        fun p => pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] =
      𝒟[(_root_.simulateQ full00 oa).run (KeyIndLazyState.empty S) >>=
        fun p => pure (hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs)] := by
  intro initTrue fullTest full00
  rw [evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true testReal P
    (fun p => pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs))
    (fun p => pure (hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs))
    (fun _ _ _ ⟨hEq, _⟩ => by subst hEq; rfl) oa initTrue (KeyIndLazyState.empty S) (relEagerTag_empty S)]
  exact evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false testReal P oa
    (KICoupling.isInvariant_randLens_hasBadKemCorrRecords S P)
    (KICoupling.isInvariant_roLens_hasBadKemCorrRecords S P) (KeyIndLazyState.empty S)

theorem hasBadKemCorrRecords_runKeyIndAdvG3Sim1Key_eq_runKeyIndShCrSim1Key
    (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    (runKeyIndAdvG3Sim1Key S P A >>= fun x =>
      pure (hasBadKemCorrRecords S P x.2.2.shCr.initKemRecs x.2.2.shCr.recvKemRecs)) =
    (runKeyIndShCrSim1Key S P A >>= fun x =>
      pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)) := by
  rw [← runKeyIndAdvG3Sim1Key_shCr S P A, bind_map_left]
  rfl

private theorem ennreal_sym_split {a b x1 x2 y1 y2 z1 z2 : ℝ≥0∞}
    (h1 : a ≤ b + (1 / 2 : ℝ≥0∞) * x1 + (1 / 2 : ℝ≥0∞) * x2)
    (h2 : b ≤ a + (1 / 2 : ℝ≥0∞) * x1 + (1 / 2 : ℝ≥0∞) * x2)
    (hx1 : x1 ≤ y1 + z1) (hx2 : x2 ≤ y2 + z2)
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hy1 : y1 ≠ ⊤) (hy2 : y2 ≠ ⊤) (hz1 : z1 ≠ ⊤) (hz2 : z2 ≠ ⊤) :
    |a.toReal - b.toReal| ≤ (1 / 2 : ℝ) * ((y1.toReal + y2.toReal) + (z1.toReal + z2.toReal)) := by
  have hS : ∀ u v, u ≤ v + (1 / 2 : ℝ≥0∞) * x1 + (1 / 2 : ℝ≥0∞) * x2 →
      u ≤ v + (1 / 2 : ℝ≥0∞) * ((y1 + y2) + (z1 + z2)) := fun u v huv =>
    huv.trans <| (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hx1 zero_le) _)
      (mul_le_mul_of_nonneg_left hx2 zero_le)).trans_eq (by ring)
  have hY : y1 + y2 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hy1, hy2⟩
  have hZ : z1 + z2 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hz1, hz2⟩
  have hT : (y1 + y2) + (z1 + z2) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hY, hZ⟩
  have hHT : (1 / 2 : ℝ≥0∞) * ((y1 + y2) + (z1 + z2)) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hT
  have hHalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have h1r := (ENNReal.toReal_le_toReal ha (ENNReal.add_ne_top.mpr ⟨hb, hHT⟩)).mpr (hS a b h1)
  have h2r := (ENNReal.toReal_le_toReal hb (ENNReal.add_ne_top.mpr ⟨ha, hHT⟩)).mpr (hS b a h2)
  rw [ENNReal.toReal_add hb hHT, ENNReal.toReal_mul, hHalf, ENNReal.toReal_add hY hZ,
    ENNReal.toReal_add hy1 hy2, ENNReal.toReal_add hz1 hz2] at h1r
  rw [ENNReal.toReal_add ha hHT, ENNReal.toReal_mul, hHalf, ENNReal.toReal_add hY hZ,
    ENNReal.toReal_add hy1 hy2, ENNReal.toReal_add hz1 hz2] at h2r
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem keyIndAdvG3_1Key_le_prob_badKeyIndFgAny_add_corr_of_tagImpl_false_false_relCoupled
    (S : Setup) (P : Primitives) (maxLen : ℕ) (A : KeyIndAdversary S)
    (R : Bool × KeyIndLazyState S → Bool × KeyIndLazyState S → Prop)
    (hRel :
      let fullF := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
        pqxdhKeyIndAdvTagImpl1Key false false false S P
      let fullT := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
        pqxdhKeyIndAdvTagImpl1Key false false true S P
      RelCoupled R ((simulateQ fullF A.run).run (KeyIndLazyState.empty S))
        ((simulateQ fullT A.run).run (KeyIndLazyState.empty S)))
    (hFin : ∀ p5 p6, R p5 p6 →
      𝒟[finalizeKeyIndG3 S P true p5.1 p5.2.adv.shCr] {true} =
        𝒟[finalizeKeyIndG3 S P true p6.1 p6.2.adv.shCr] {true} ∨
      (((badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog ||
          hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs) = true ∨
        𝒟[finalizeKeyIndG3 S P true p5.1 p5.2.adv.shCr] {true} = (1 / 2 : ℝ≥0∞)) ∧
       ((badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog ||
          hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs) = true ∨
        𝒟[finalizeKeyIndG3 S P true p6.1 p6.2.adv.shCr] {true} = (1 / 2 : ℝ≥0∞)))) :
    keyIndAdvG3_1Key S P A ≤
      2 * (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
        pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal +
      (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal := by
  let initFalse : KeyIndAdvCutoffState S := { shCr := { base := KeyIndState.empty S false }, advRoLog := [] }
  let initTrue : KeyIndAdvCutoffState S := { shCr := { base := KeyIndState.empty S true }, advRoLog := [] }
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndAdvCutoffState S) ProbComp) +
      pqxdhKeyIndAdvG3Impl1Key S P
  let implOf := fun b =>
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndAdvCutoffState S) ProbComp) +
          pqxdhKeyIndAdvTestImpl1Key b S P
  let fullOf := fun b =>
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
          pqxdhKeyIndAdvTagImpl1Key false false b S P
  have hSym := hRel.evalDist_bind_le_sym_half
    (fun p5 => badKeyIndFgAny4 P maxLen p5.2.adv.shCr.base p5.2.adv.advRoLog ||
      hasBadKemCorrRecords S P p5.2.adv.shCr.initKemRecs p5.2.adv.shCr.recvKemRecs)
    (fun p6 => badKeyIndFgAny4 P maxLen p6.2.adv.shCr.base p6.2.adv.advRoLog ||
      hasBadKemCorrRecords S P p6.2.adv.shCr.initKemRecs p6.2.adv.shCr.recvKemRecs)
    (fun p5 => finalizeKeyIndG3 S P true p5.1 p5.2.adv.shCr)
    (fun p6 => finalizeKeyIndG3 S P true p6.1 p6.2.adv.shCr) hFin
  have hOr : ∀ b, 𝒟[(simulateQ (fullOf b) A.run).run (KeyIndLazyState.empty S) >>= fun p =>
      pure (badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog ||
        hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs)] {true} ≤
      𝒟[(simulateQ (fullOf b) A.run).run (KeyIndLazyState.empty S) >>= fun p =>
        pure (badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog)] {true} +
      𝒟[(simulateQ (fullOf b) A.run).run (KeyIndLazyState.empty S) >>= fun p =>
        pure (hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs)] {true} :=
    fun b => KICoupling.evalDist_bind_pure_or_le _ _ _
  have hAbs := ennreal_sym_split hSym.1 hSym.2 (hOr false) (hOr true)
    (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _)
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← evalDist_simulateQ_testImpl1Key_finalizeKeyIndG3_eq_tagImpl1Key_false_false false P true A.run,
    ← evalDist_simulateQ_testImpl1Key_finalizeKeyIndG3_eq_tagImpl1Key_false_false true P true A.run,
    ← evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false false P maxLen A.run,
    ← evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false true P maxLen A.run,
    ← evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false false P A.run,
    ← evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false true P A.run] at hAbs
  have hSecb : ∀ (b : Bool) (g : Bool × KeyIndAdvCutoffState S → ProbComp Bool),
      (∀ p, g (p.1, withSecbAdv b p.2) = g p) →
      ((simulateQ (implOf b) A.run).run initTrue >>= g) =
        ((simulateQ impl A.run).run { shCr := { base := KeyIndState.empty S b }, advRoLog := [] } >>= g) := by
    intro b g hg
    have hInit : ({ shCr := { base := KeyIndState.empty S b }, advRoLog := [] } : KeyIndAdvCutoffState S) =
        withSecbAdv b initTrue := by cases b <;> rfl
    conv_rhs => rw [hInit, simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv b P A.run initTrue, bind_map_left]
    exact bind_congr fun p => (hg p).symm
  have hBr : ∀ b, keyIndAdvG3Branch1Key b S P A =
      ((simulateQ (implOf b) A.run).run initTrue >>= fun p => finalizeKeyIndG3 S P true p.1 p.2.shCr) := by
    intro b
    unfold keyIndAdvG3Branch1Key
    simp only [finalizeKeyIndG3Post_eq_finalizeKeyIndG3_true]
    exact (hSecb b _ fun _ => rfl).symm
  rw [← hBr false, ← hBr true,
    hSecb false (fun p => pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)) (fun _ => rfl),
    hSecb true (fun p => pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)) (fun _ => rfl),
    hSecb false (fun p => pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)) (fun _ =>
        rfl),
    hSecb true (fun p => pure (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)) (fun _ =>
        rfl)] at hAbs
  have hBadSum : 2 *
      (𝒟[runKeyIndFgSim1Key S P A >>= fun x => pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)]
          {true}).toReal =
      (𝒟[(simulateQ impl A.run).run initFalse >>= fun p => pure
          (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true}).toReal +
      (𝒟[(simulateQ impl A.run).run initTrue >>= fun p => pure
          (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] {true}).toReal := by
    rw [← badKeyIndFgAny_runKeyIndAdvG3Sim1Key_eq_runKeyIndFgSim1Key]
    unfold runKeyIndAdvG3Sim1Key
    simp only [bind_assoc, pure_bind]
    exact two_mul_toReal_uniformBool_bind_eq_add_fg _
  have hCorrSum : 2 *
      (𝒟[runKeyIndShCrSim1Key S P A >>= fun x => pure
          (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal =
      (𝒟[(simulateQ impl A.run).run initFalse >>= fun p => pure
          (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true}).toReal +
      (𝒟[(simulateQ impl A.run).run initTrue >>= fun p => pure
          (hasBadKemCorrRecords S P p.2.shCr.initKemRecs p.2.shCr.recvKemRecs)] {true}).toReal := by
    rw [← hasBadKemCorrRecords_runKeyIndAdvG3Sim1Key_eq_runKeyIndShCrSim1Key]
    unfold runKeyIndAdvG3Sim1Key
    simp only [bind_assoc, pure_bind]
    exact two_mul_toReal_uniformBool_bind_eq_add_fg _
  have hFgNonneg : 0 ≤ (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
      pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal := ENNReal.toReal_nonneg
  rw [keyIndAdvG3_1Key_eq_abs_sub_branch, abs_sub_comm]
  linarith

/-- One-key `G3 -> G3.5` coupling bound with the KEM correctness bad event `hasBadKemCorrRecords`. -/
theorem kiCoupling1Key (S : Setup) (P : Primitives) (maxLen : ℕ) (A : KeyIndAdversary S)
    (hStop :
      ∀ (testReal : Bool),
        let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
          pqxdhKeyIndAdvTagImpl1Key false false testReal S P
        ∀ p ∈ support ((simulateQ full A.run).run (KeyIndLazyState.empty S)),
          lazyStop p.2.adv = true →
          badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog = true ∨
          isKeyIndG3Abort P p.2.adv.shCr = true ∨
          hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs = true) :
    keyIndAdvG3_1Key S P A ≤
      2 * (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
        pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal +
      (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal := by
  let fullF := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
      pqxdhKeyIndAdvTagImpl1Key false false false S P
  let fullT := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndLazyState S) ProbComp) +
      pqxdhKeyIndAdvTagImpl1Key false false true S P
  apply keyIndAdvG3_1Key_le_prob_badKeyIndFgAny_add_corr_of_tagImpl_false_false_relCoupled S P maxLen A
    (fun p5 p6 => ((p5.1 = p6.1 ∧ LazyTagCacheAgree p5.2 p6.2) ∨
        (lazyStop p5.2.adv = true ∧ lazyStop p6.2.adv = true)) ∧
      p5 ∈ support ((simulateQ fullF A.run).run (KeyIndLazyState.empty S)) ∧
      p6 ∈ support ((simulateQ fullT A.run).run (KeyIndLazyState.empty S)))
  · exact (simulateQ_relCoupled_or_stop (pqxdhKeyIndAdvTagImpl1Key false false false S P)
      (pqxdhKeyIndAdvTagImpl1Key false false true S P) LazyTagCacheAgree (fun s => lazyStop s.adv) (fun s =>
          lazyStop s.adv)
      (fun q s5 h _ hy => lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false false P q s5 h hy)
      (fun q s6 h _ hy => lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false true P q s6 h hy)
      (relCoupled_pqxdhKeyIndAdvTagImpl1Key_false_false_step P) A.run
      (KeyIndLazyState.empty S) (KeyIndLazyState.empty S) (lazyTagCacheAgree_empty S)).and_support
  · have hOne : ∀ (b : Bool) p,
      p ∈ support ((simulateQ (if b then fullT else fullF) A.run).run (KeyIndLazyState.empty S)) →
        lazyStop p.2.adv = true →
        (badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog ||
          hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs) = true ∨
        𝒟[finalizeKeyIndG3 S P true p.1 p.2.adv.shCr] {true} = (1 / 2 : ℝ≥0∞) := fun b p hp hs => by
      rcases hStop b p (by cases b <;> exact hp) hs with hb | ha | hc
      · exact Or.inl (by simp [hb])
      · exact Or.inr (by rw [finalizeKeyIndG3_of_isKeyIndG3Abort S P true p.1 p.2.adv.shCr ha]; simp)
      · exact Or.inl (by simp [hc])
    rintro p5 p6 ⟨⟨hEq, hAg⟩ | ⟨hs5, hs6⟩, hp5, hp6⟩
    · exact Or.inl (by rw [hEq, finalizeKeyIndG3_eq_of_lazyTagCacheAgree P p6.1 p5.2 p6.2 hAg])
    · exact Or.inr ⟨hOne false p5 hp5 hs5, hOne true p6 hp6 hs6⟩

/-! ## Single-slot KEM correctness reduction -/

def pqxdhKeyIndShCrCachedImpl1Key (checkG2 : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndShCrState S) ProbComp) where
  toFun
  | .initPrin u => liftKeyIndShCrBase (pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
  | q => pqxdhKeyIndShCrCachedImpl checkG2 S P q

theorem pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin (checkG2 : Bool) (S : Setup)
    (P : Primitives) (q : KeyIndQuery S) (hNe : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndShCrCachedImpl1Key checkG2 S P q = pqxdhKeyIndShCrCachedImpl checkG2 S P q := by
  cases q with | initPrin u => exact False.elim (hNe u rfl) | _ => rfl

def tryPauseKeyIndQuery1Key (S : Setup) (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) : Option (PausedShCrKem S (KeyIndState S)) :=
  match gq, cont with
  | .initiateOPK u i bundle, cont =>
    if bundle.opkB?.isNone then none
    else tryPause2 P KeyIndState.principals (pqxdhKeyIndShCrCachedImpl1Key true S P)
      (preCheckKeyInd S P (.sendOPK u i) u bundle) (.sendOPK u i) bundle
      (finishKeyIndBase S P (.sendOPK u i) bundle) sIdx cont hst
  | .initiateNoOPK u i bundle, cont =>
    if bundle.opkB?.isSome then none
    else tryPause2 P KeyIndState.principals (pqxdhKeyIndShCrCachedImpl1Key true S P)
      (preCheckKeyInd S P (.sendNoOPK u i) u bundle) (.sendNoOPK u i) bundle
      (finishKeyIndBase S P (.sendNoOPK u i) bundle) sIdx cont hst
  | _, _ => none

def shcrChoosePkKeyInd1KeyAt (S : Setup) (P : Primitives) (bIdx sIdx : Nat) (A : KeyIndAdversary S) :
    Bytes → Bytes → ProbComp (Bytes × (Bytes → Bytes → ProbComp Bytes)) :=
  shcrChoosePkGenericAt P ($ᵗ Bool >>= fun secb => pure (KeyIndState.empty S secb))
    (pqxdhKeyIndShCrCachedImpl1Key true S P) (tryPauseKeyIndQuery1Key S P) bIdx sIdx A.run

private theorem keyIndQuery_initOrNe {S : Setup} (q : KeyIndQuery S) :
    (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
  cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr fun _ h => nomatch h

theorem pqxdhKeyIndImpl1KeyReal_initPrin_preserves_spkBundles (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (st : KeyIndState S) :
    ∀ y ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run st), y.2.spkBundles = st.spkBundles := by
  intro y hy
  unfold pqxdhKeyIndImpl1KeyReal at hy
  dsimp only at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  split_ifs at hy
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨_, _, rfl⟩
    rfl

theorem pqxdhKeyIndImpl1KeyReal_initPrin_commutes_cache (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (st : KeyIndState S) :
    CommutesRel (cacheKeyIndAdvKeys S P) st
      (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) := by
  unfold CommutesRel pqxdhKeyIndImpl1KeyReal cacheKeyIndAdvKeys
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp [StateT.run_pure, StateT.run_set, StateT.run_monadLift, Prod.map, map_eq_bind_pure_comp,
      bind_assoc]

theorem pqxdhKeyIndShCrCachedImpl1Key_false_commutes_cache (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    CommutesRel (cacheShCrAdvKeys S P) hst
      (pqxdhKeyIndShCrCachedImpl1Key false S P q) (pqxdhKeyIndShCrImpl1Key false S P q) := by
  rcases keyIndQuery_initOrNe q with ⟨u, rfl⟩ | hNe
  · exact CommutesRel.liftKeyIndShCrBase_cache S P hst _ _ (pqxdhKeyIndImpl1KeyReal_initPrin_commutes_cache S P u
      hst.base)
  · rw [pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin false S P q hNe,
      pqxdhKeyIndShCrImpl1Key_eq_of_ne_initPrin false S P q hNe]
    exact pqxdhKeyIndShCrCachedImpl_false_commutes_cache S P q hst

theorem pqxdhKeyIndShCrCachedImpl1Key_clearFalse (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl1Key false S P q).run hst), clearShCrTarget x.2 = x.2 := by
  rcases keyIndQuery_initOrNe q with ⟨u, rfl⟩ | hNe
  · exact liftShCrBase_clearFalse (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) hst hClear
  · rw [pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin false S P q hNe]
    exact pqxdhKeyIndShCrCachedImpl_clearFalse S P q hst hClear

theorem pqxdhKeyIndShCrCachedImpl1Key_afterGen (S : Setup) (P : Primitives) (bIdx : Nat)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) (hClear : clearShCrTarget hst = hst)
    (hGen : hasGeneratedTargetBundle S bIdx hst.base.spkBundles) :
    (∀ pk sk, (pqxdhKeyIndShCrCachedImpl1Key true S P q).run (setShCrTarget hst bIdx pk sk) =
      Prod.map id (fun s' =>
          setShCrTarget s' bIdx pk sk) <$> (pqxdhKeyIndShCrCachedImpl1Key false S P q).run hst) ∧
    (∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl1Key false S P q).run hst),
      hasGeneratedTargetBundle S bIdx x.2.base.spkBundles) := by
  rcases keyIndQuery_initOrNe q with ⟨u, rfl⟩ | hNe
  · exact liftShCrBase_afterGen KeyIndState.spkBundles (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) bIdx hst
      (pqxdhKeyIndImpl1KeyReal_initPrin_preserves_spkBundles S P u hst.base) hGen
  · rw [pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin true S P q hNe,
      pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin false S P q hNe]
    exact pqxdhKeyIndShCrCachedImpl_afterGen S P bIdx q hst hClear hGen

theorem pqxdhKeyIndShCrCachedImpl1Key_beforeGen (S : Setup) (P : Primitives) (bIdx : Nat)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) (hClear : clearShCrTarget hst = hst)
    (hNotGen : ¬ hasGeneratedTargetBundle S bIdx hst.base.spkBundles) :
    (∀ pk sk, (pqxdhKeyIndShCrCachedImpl1Key true S P q).run (setShCrTarget hst bIdx pk sk) =
      Prod.map id (fun s' =>
          setShCrTarget s' bIdx pk sk) <$> (pqxdhKeyIndShCrCachedImpl1Key false S P q).run hst) ∨
    ((∀ obs : (keyIndSpec S).Range q × KeyIndShCrState S → ProbComp Bool,
      𝒟[sampleKemKeyGen P >>= fun pair =>
        (pqxdhKeyIndShCrCachedImpl1Key true S P q).run (setShCrTarget hst bIdx pair.1 pair.2) >>=
          fun x => obs (x.1, clearShCrTarget x.2)] =
      𝒟[(pqxdhKeyIndShCrCachedImpl1Key false S P q).run hst >>= obs]) ∧
     (∀ pk sk, ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl1Key true S P q).run (setShCrTarget hst bIdx pk sk)),
       x.2 = setShCrTarget (clearShCrTarget x.2) bIdx pk sk ∧
       hasGeneratedTargetBundle S bIdx (clearShCrTarget x.2).base.spkBundles)) := by
  rcases keyIndQuery_initOrNe q with ⟨u, rfl⟩ | hNe
  · exact Or.inl (liftShCrBase_setShCrTarget (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) hst bIdx)
  · rw [pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin true S P q hNe,
      pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin false S P q hNe]
    exact pqxdhKeyIndShCrCachedImpl_beforeGen S P bIdx q hst hClear hNotGen

theorem pqxdhKeyIndShCrCachedImpl1Key_validStep (S : Setup) (P : Primitives) (bIdx : Nat)
    (pk sk : Bytes) (q : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hV : ValidTargetRecv KeyIndState.spkBundles bIdx pk sk hst) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl1Key true S P q).run hst),
      ValidTargetRecv KeyIndState.spkBundles bIdx pk sk x.2 := by
  rcases keyIndQuery_initOrNe q with ⟨u, rfl⟩ | hNe
  · exact liftShCrBase_validStep KeyIndState.spkBundles (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) bIdx pk sk hst
      (pqxdhKeyIndImpl1KeyReal_initPrin_preserves_spkBundles S P u hst.base) hV
  · rw [pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin true S P q hNe]
    exact pqxdhKeyIndShCrCachedImpl_validStep S P bIdx pk sk q hst hV

theorem pqxdhKeyIndShCrCachedImpl1Key_sendStep (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl1Key true S P q).run hst),
      hst.sendCount ≤ x.2.sendCount ∧
      (∀ i ∈ x.2.initKemRecs, i ∈ hst.initKemRecs ∨
        (i.sendIdx = hst.sendCount ∧ hst.sendCount < x.2.sendCount)) := by
  rcases keyIndQuery_initOrNe q with ⟨u, rfl⟩ | hNe
  · exact liftShCrBase_sendStep (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) hst
  · rw [pqxdhKeyIndShCrCachedImpl1Key_eq_of_ne_initPrin true S P q hNe]
    exact pqxdhKeyIndShCrCachedImpl_sendStep S P q hst

theorem pqxdhKeyIndShCrCachedImpl1Key_pauseNone (S : Setup) (P : Primitives) (sIdx : Nat)
    (gq : KeyIndQuery S) (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (hLe : hst.sendCount ≤ sIdx)
    (hNone : tryPauseKeyIndQuery1Key S P sIdx gq cont hst = none) :
    ∀ x ∈ support ((pqxdhKeyIndShCrCachedImpl1Key true S P gq).run hst), x.2.sendCount ≤ sIdx := by
  cases gq with
  | initPrin u => exact liftShCrBase_pauseNone (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) sIdx hst hLe
  | initiateOPK u i bundle =>
    dsimp only [tryPauseKeyIndQuery1Key] at hNone
    change ∀ x ∈ support ((if bundle.opkB?.isNone then pure .noneResp else runKeyIndShCrInitiate true S P
        (.sendOPK u i) u bundle).run hst), _
    split_ifs at hNone ⊢
    · intro x hx
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hLe
    · exact runShCrInitiate2_pauseNone P KeyIndState.principals (pqxdhKeyIndShCrCachedImpl1Key true S P)
        KeyIndResponse.noneResp (preCheckKeyInd S P (.sendOPK u i) u bundle) (.sendOPK u i) bundle
        (finishKeyIndBase S P (.sendOPK u i) bundle) sIdx cont hst hLe hNone
  | initiateNoOPK u i bundle =>
    dsimp only [tryPauseKeyIndQuery1Key] at hNone
    change ∀ x ∈ support ((if bundle.opkB?.isSome then pure .noneResp else runKeyIndShCrInitiate true S P
        (.sendNoOPK u i) u bundle).run hst), _
    split_ifs at hNone ⊢
    · intro x hx
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hLe
    · exact runShCrInitiate2_pauseNone P KeyIndState.principals (pqxdhKeyIndShCrCachedImpl1Key true S P)
        KeyIndResponse.noneResp (preCheckKeyInd S P (.sendNoOPK u i) u bundle) (.sendNoOPK u i) bundle
        (finishKeyIndBase S P (.sendNoOPK u i) bundle) sIdx cont hst hLe hNone
  | _ => exact pqxdhKeyIndShCrCachedImpl_pauseNone S P sIdx _ cont hst hLe rfl

theorem pqxdhKeyIndShCrCachedImpl1Key_pauseSome (S : Setup) (P : Primitives) (bIdx sIdx : Nat)
    (pk sk : Bytes) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (paused : PausedShCrKem S (KeyIndState S))
    (hV : ValidTargetRecv KeyIndState.spkBundles bIdx pk sk hst)
    (hSome : tryPauseKeyIndQuery1Key S P sIdx gq cont hst = some paused) :
    ∃ (noneOut : (keyIndSpec S).Range gq)
      (postKem : Bytes → Bytes → ProbComp ((keyIndSpec S).Range gq × KeyIndShCrState S)),
      (∀ ss ct, paused.resume ss ct =
        (postKem ss ct >>= fun y =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndShCrState S) ProbComp) +
            pqxdhKeyIndShCrCachedImpl1Key true S P) (cont y.1)).run y.2)) ∧
      (∀ obs : (keyIndSpec S).Range gq × KeyIndShCrState S → ProbComp Bool,
        𝒟[(pqxdhKeyIndShCrCachedImpl1Key true S P gq).run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun r =>
          match P.kemEncaps paused.bundle.pqspkB r with
          | none => obs (noneOut, { hst with sendCount := sIdx + 1 })
          | some (ss, ct) => postKem ss ct >>= obs]) ∧
      (∀ ss ct, ∀ y ∈ support (postKem ss ct),
        ValidTargetRecv KeyIndState.spkBundles bIdx pk sk y.2 ∧ sIdx < y.2.sendCount ∧
        (∀ i ∈ y.2.initKemRecs, i ∈ hst.initKemRecs ∨
          (i.sendIdx = sIdx ∧ i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss))) := by
  cases gq with
  | initiateOPK u i bundle =>
    dsimp only [tryPauseKeyIndQuery1Key] at hSome
    rw [show pqxdhKeyIndShCrCachedImpl1Key true S P (.initiateOPK u i bundle) =
      (if bundle.opkB?.isNone then pure .noneResp else runKeyIndShCrInitiate true S P (.sendOPK u i) u bundle) from
          rfl]
    by_cases hOpk : bundle.opkB?.isNone = true <;> simp only [hOpk, ↓reduceIte] at hSome ⊢
    · cases hSome
    · exact runShCrInitiate2_pauseSome P KeyIndState.principals KeyIndState.spkBundles
        (pqxdhKeyIndShCrCachedImpl1Key true S P) KeyIndResponse.noneResp
        (preCheckKeyInd S P (.sendOPK u i) u bundle) (.sendOPK u i) bundle
        (finishKeyIndBase S P (.sendOPK u i) bundle) bIdx sIdx pk sk cont hst paused
        (fun uInfo ekASk ss kemCt out hout =>
            finishKeyIndBase_spkBundles S P (.sendOPK u i) bundle uInfo ekASk ss kemCt hst.base out hout)
        hV hSome
  | initiateNoOPK u i bundle =>
    dsimp only [tryPauseKeyIndQuery1Key] at hSome
    rw [show pqxdhKeyIndShCrCachedImpl1Key true S P (.initiateNoOPK u i bundle) =
      (if bundle.opkB?.isSome then pure .noneResp else runKeyIndShCrInitiate true S P (.sendNoOPK u i) u bundle)
          from rfl]
    by_cases hOpk : bundle.opkB?.isSome = true <;> simp only [hOpk, ↓reduceIte] at hSome ⊢
    · cases hSome
    · exact runShCrInitiate2_pauseSome P KeyIndState.principals KeyIndState.spkBundles
        (pqxdhKeyIndShCrCachedImpl1Key true S P) KeyIndResponse.noneResp
        (preCheckKeyInd S P (.sendNoOPK u i) u bundle) (.sendNoOPK u i) bundle
        (finishKeyIndBase S P (.sendNoOPK u i) bundle) bIdx sIdx pk sk cont hst paused
        (fun uInfo ekASk ss kemCt out hout =>
            finishKeyIndBase_spkBundles S P (.sendNoOPK u i) bundle uInfo ekASk ss kemCt hst.base out hout)
        hV hSome
  | _ => cases hSome

theorem badKemCorrProbKeyInd1KeyAt_le_kemCorrProb (S : Setup) (P : Primitives)
    (idx : Nat) (A : KeyIndAdversary S) :
    (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecordsAt S P idx x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (𝒟[kemCorrExpProb P (fun pk sk =>
          Prod.fst <$> shcrChoosePkKeyInd1KeyAt S P (idx / S.N_send_tot) (idx % S.N_send_tot) A pk sk)]
              {true}).toReal := by
  unfold shcrChoosePkKeyInd1KeyAt
  have hEq :
      (runKeyIndShCrSim1Key S P A >>= fun x =>
          pure (hasBadKemCorrRecordsAt S P idx x.2.2.initKemRecs x.2.2.recvKemRecs)) =
      (($ᵗ Bool >>= fun secb => pure (KeyIndState.empty S secb)) >>= fun b0 =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndShCrState S) ProbComp) +
          pqxdhKeyIndShCrCachedImpl1Key false S P) A.run).run { base := b0 } >>= fun x =>
        pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs)) := by
    unfold runKeyIndShCrSim1Key
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun secb => ?_
    have hSim := CommutesRel.simulateQ_add_unif (cacheShCrAdvKeys S P)
      (pqxdhKeyIndShCrCachedImpl1Key false S P) (pqxdhKeyIndShCrImpl1Key false S P)
      (pqxdhKeyIndShCrCachedImpl1Key_false_commutes_cache S P) A.run { base := KeyIndState.empty S secb }
    unfold CommutesRel at hSim
    rw [show cacheShCrAdvKeys S P { base := KeyIndState.empty S secb } =
        { base := KeyIndState.empty S secb } from rfl] at hSim
    rw [hSim, bind_map_left]
    rfl
  rw [hEq]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  exact KICorrAt.badKemCorrProbGenericAt_le_kemCorr P ($ᵗ Bool >>= fun secb => pure (KeyIndState.empty S secb))
    KeyIndState.spkBundles (pqxdhKeyIndShCrCachedImpl1Key false S P) (pqxdhKeyIndShCrCachedImpl1Key true S P)
    (tryPauseKeyIndQuery1Key S P) idx
    (fun b0 hb0 => by simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hb0; rcases hb0 with ⟨_, _, rfl⟩; rfl)
    (pqxdhKeyIndShCrCachedImpl1Key_clearFalse S P) (pqxdhKeyIndShCrCachedImpl1Key_afterGen S P (idx /
        S.N_send_tot))
    (pqxdhKeyIndShCrCachedImpl1Key_beforeGen S P (idx / S.N_send_tot))
    (pqxdhKeyIndShCrCachedImpl1Key_validStep S P (idx / S.N_send_tot))
    (pqxdhKeyIndShCrCachedImpl1Key_sendStep S P)
    (pqxdhKeyIndShCrCachedImpl1Key_pauseNone S P (idx % S.N_send_tot))
    (pqxdhKeyIndShCrCachedImpl1Key_pauseSome S P (idx / S.N_send_tot) (idx % S.N_send_tot)) A.run

theorem prob_hasBadKemCorrRecords_1Key_le (S : Setup) (P : Primitives)
    (δ : ℝ) (hδ : KemDeltaCorrectReal P δ) (A : KeyIndAdversary S) :
    (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ := by
  refine le_trans (_root_.SignalPqxdh.Security.toReal_any_range_le_sum (runKeyIndShCrSim1Key S P A)
    (S.N_spk_tot * S.N_send_tot) (fun idx x =>
        hasBadKemCorrRecordsAt S P idx x.2.2.initKemRecs x.2.2.recvKemRecs)) ?_
  calc (∑ k ∈ Finset.range (S.N_spk_tot * S.N_send_tot),
        (𝒟[runKeyIndShCrSim1Key S P A >>= fun x => pure
            (hasBadKemCorrRecordsAt S P k x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal)
      ≤ ∑ _k ∈ Finset.range (S.N_spk_tot * S.N_send_tot), δ :=
        Finset.sum_le_sum fun k _ =>
            le_trans (badKemCorrProbKeyInd1KeyAt_le_kemCorrProb S P k A) (kemCorrExpProb_le P δ hδ _)
    _ = (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring

end Proofs.SignalPqxdh.Security.PqxdhDelta

namespace Proofs.SignalPqxdh.Security

theorem keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    keyIndAdvG3_1Key S P A.1 ≤
      2 * (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgAny4 P b.q_ro x.2.2.base x.2.2.advRoLog)] {true}).toReal +
      (𝒟[runKeyIndShCrSim1Key S P A.1 >>= fun x =>
        pure (PqxdhDelta.hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal :=
  PqxdhDelta.kiCoupling1Key S P b.q_ro A.1 fun testReal p hp hS =>
    PqxdhDelta.kiStop S P hP b.q_ro p.2.adv (validTagState_of_mem_support_simulateQ1Key P false false testReal b A
        p hp) hS

/-- One-key `G3 -> G3.5` `GapDhWithSign` bound under `CryptoWellFormedPrimitivesδ` and
    `KemDeltaCorrectReal`. -/
theorem keyIndAdvG3_1Key_le_gapDhWithSignδ
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (δ : ℝ) (hδ : KemDeltaCorrectReal P δ) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    keyIndAdvG3_1Key S P A.1 ≤
      2 * (((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
            (S.N_id : ℝ) * (S.N_send_tot : ℝ) + (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) *
            GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdv4 S b A)) +
      kemDecapsFailureTermReal S δ := by
  have hC := keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key S P hP b A
  have hG := prob_badKeyIndFgAny4_1Key_le_gapDhWithSign S b P hP A
  have hCorr := PqxdhDelta.prob_hasBadKemCorrRecords_1Key_le S P δ hδ A.1
  have hδ0 : 0 ≤ δ := le_trans ENNReal.toReal_nonneg hδ
  have hNonneg : 0 ≤ (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ := by positivity
  have hTerm : 2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ) = kemDecapsFailureTermReal S δ := by
    unfold kemDecapsFailureTermReal
    ring
  linarith

end Proofs.SignalPqxdh.Security
