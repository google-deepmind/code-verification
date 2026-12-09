/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyCoupling
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhPre -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.CryptoFoundations.SecExp.Measure
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyDefs
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyA
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyCD
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthCoreSim
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import PolyFun.Control.Monad.Support
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Bool
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.OracleComp
import VCVio.OracleComp.OracleSpec
import VCVio.OracleComp.QueryTracking.SubSpec
import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
import VCVio.Prelude.Core
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# Active Creation-Order One-Key `GapDhWithSign` `DH1` and `DH3` Bounds

Proves creation-order per-ordinal `GapDhWithSign` bounds for `DH1` and `DH3` in one-key `KeyInd`,
the four-way flat-index decomposition of `fgKeyInd1KeyGapDhActiveAdv4`, and `KI1KeyActiveG3BoundStmt`
transfer combiners.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (measure_ne_top)
open OracleSpec OracleComp
open SignalPqxdh (Setup Bytes PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
  SessionId KeyIndQuery KeyIndResponse KeyIndState KeyIndInitiatorEntry KeyIndAdversary keyIndSpec
  QueryBudget BoundedAdv isGameQuery Primitives CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignReal sampleScalar32 activeIdCount activeSpkCount activeOpkCount activeSendCount
  activeSendOpkCount pqxdhKeyIndImpl)
open SignalPqxdh.Security (IsSendSessionId spkSlotFlatIdx_lt bundleSignedMessages)
open SignalPqxdh.Security.FgGapDh (FgKeyIndSimState spkBundleFlatIdx initSessionSlotIdx)
open SignalPqxdh.Security.FgGapDh1Key (FgKeyInd1KeySimState)
open Proofs.SignalPqxdh.Security (keyInd1KeyAdvG3 keyIndAdvG3_1Key)
open Proofs.SignalPqxdh.Security.FgGapDh (KeyIndFgCutoffState spkBundleFlatIdxVal
  badKeyIndFgDh1At badKeyIndFgDh3At hasFiredSpk hasFiredSess spkBundles_any_of_hasFiredSpk
  sessions_any_of_hasFiredSess initSessionSlotIdx_sendOPK_lt initSessionSlotIdx_sendNoOPK_lt
  initSessionSlotIdx_inj_of_lt spkBundleFlatIdx_inj StateT_run_mk liftFgBase pqxdhKeyIndFgImpl
  fgPreGenSPK fgPreInitiate pqxdhKeyIndFgPreImpl mem_support_liftFgBase
  mem_support_fgPreInitiate_elim mem_support_pqxdhKeyIndFgPreImpl_elim
  evalDist_simulateQ_preSample_slot_eq evalDist_bind_true_mono_of_support
  ValidKeyIndEcFg eraseStateFg erasePrincipalsFg eraseSpkBundlesFg eraseSessionsFg
  erasePrincipalEntryFg eraseSpkBundleEntryFg eraseSessionEntryFg FgSlotReps spkTargetIsV
  spkTargetIsV_map_revealed_base spkTargetRevealed deadDh3 deadDh3Full deadDh1 deadDh1Full
  deadDh1_eq_of_principals pqxdhKeyIndFgPreImpl_preserves_hasFired
  badKeyIndFgDh1At_eq_false_of_deadDh1Full badKeyIndFgDh3At_eq_false_of_deadDh3Full
  fgSimInvDh3_empty fgSimInvDh3_terminal_le length_of_mem_support_sampleScalar32
  fgKeyIndStepPure pureExtractCdhFromSimState)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key fgInitPrin1KeyPure
  fgGenSPK1KeyPure fgKeyInd1KeyStepPure fgKeyInd1KeySimImpl fgPreInitPrin1Key
  fgPreInitPrin1Key_false_eq pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin
  clearTargetPrinSecSign clearTargetSecIKAsign clearTargetSecIKAsignBase
  clearTargetSecIKAsign_base_principals clearTargetSecIKAsign_base_spkBundles
  spkTargetRevealed_eq_of_spkBundles_eq FgSimInvDh1_1Key fgSimInvDh1_1Key_empty
  fgSimInvDh1_1Key_terminal_le fgStepCoupling_dh1_1Key FgSimInvDh3_1Key fgStepCoupling_dh3_1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget fgActiveTotalIndexCount)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (activeParamsDh1 activeParamsDh3
  FgKeyInd1KeyActiveSimState fgKeyInd1KeyGapDhActiveAdvAt fgKeyInd1KeyGapDhActiveAdvAtIk
  fgKeyInd1KeyGapDhActiveAdvAtOpk fgKeyInd1KeyGapDhActiveAdv4 optNatMatches)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhPre (prinSlotAtOrd spkSlotAtOrd
  sessSlotAtOrd badKeyIndFgDh1OrdAt badKeyIndFgDh3OrdAt prinSlotAtOrd_eq spkSlotAtOrd_eq
  sessSlotAtOrd_eq ordLookup_of_ge ordLookup_cons_eq ordLookup_cons_of_lt ordLookup_mem_of_lt
  ordLookup_map_eq curPrinSlot curSpkSlot curSessSlot pqxdhKeyIndFgPreImpl1KeyOrd
  pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq fgPre1Key_lengths_mono
  evalDist_preSample_prinOrd_dh1_1Key evalDist_preSample_sessOrd_1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (fgInitPrin1KeyActivePure
  fgGenSpkActivePure fgGenSPK1KeyActivePure fgGenOPKActivePure fgInitiateActivePure
  fgKeyInd1KeyActiveStepPure fgKeyInd1KeyActiveSimImpl fgKeyInd1KeyActiveFinishPure
  gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdvAt_eq evalDist_simulateQ_le_of_step_or_dead_inv
  fgPreInitiate_sid_mem fgPreInitiate_elim_sid fgPreInitPrin1Key_elim
  initSessionSlotIdx_lt_of_isSendSessionId mem_support_pqxdhKeyIndFgImpl_base
  sigBudgetSlack toStaticSt1 fromStaticSt1 toStaticSt1_sim
  fromStaticSt1_toStaticSt1 fromStaticSt1_with_sim toStaticSt1_fromStaticSt1_of_le
  bind_fromStaticSt1_with_sim toStaticSt1_empty fgRunInitiateActivePure_eq_fgRunInitiatePure)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop

public section
theorem keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    keyInd1KeyAdvG3 S P A = keyIndAdvG3_1Key S P A :=
  Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion.keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key S P A

/-- Decomposes `GapDhWithSignReal` of `fgKeyInd1KeyGapDhActiveAdv4` into the four active
    creation-order sub-rectangles (`DH1`, `DH3`, `DH2`, `DH4`). -/
theorem sum_gapDhWithSign_fgKeyInd1KeyGapDhActiveAdv4_eq
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    let n_id := activeIdCount S b.q_on
    let n_spk := activeSpkCount S b.q_on
    let n_opk := activeOpkCount S b.q_on
    let n_send := activeSendCount S b.q_on
    let n_send_opk := activeSendOpkCount S b.q_on
    (∑ p ∈ Finset.range n_id, ∑ spk ∈ Finset.range n_spk,
        GapDhWithSignReal P P.isValidDhTriple P.pow8
          (fgKeyInd1KeyGapDhActiveAdvAt true p spk S b A)) +
    (∑ s ∈ Finset.range n_send, ∑ spk ∈ Finset.range n_spk,
        GapDhWithSignReal P P.isValidDhTriple P.pow8
          (fgKeyInd1KeyGapDhActiveAdvAt false s spk S b A)) +
    (∑ s ∈ Finset.range n_send, ∑ p ∈ Finset.range n_id,
        GapDhWithSignReal P P.isValidDhTriple P.pow8
          (fgKeyInd1KeyGapDhActiveAdvAtIk s p S b A)) +
    (∑ sOpk ∈ Finset.range n_send_opk, ∑ opk ∈ Finset.range n_opk,
        GapDhWithSignReal P P.isValidDhTriple P.pow8
          (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpk opk S b A)) =
    (fgActiveTotalIndexCount S b.q_on : ℝ) *
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdv4 S b A) :=
  Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion.sum_gapDhWithSign_fgKeyInd1KeyGapDhActiveAdv4_eq S P b A

/-! ## Creation-order pre-sampling for `DH1`/`DH3` -/

private theorem evalDist_preSample_spkOrd_1Key {S : Setup} {α : Type}
    (useDh1 : Bool) (targetOrd spkOrd : Nat) (optUsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk (some vSk) S P
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk none S P
    𝒟[sampleScalar32 >>= fun vSk => (simulateQ (fullPre vSk) oa).run hst >>= obs] =
      𝒟[(simulateQ fullLazy oa).run hst >>= obs] := by
  refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (fun s => spkOrd < s.base.spkBundles.length)
    (pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk none S P)
    (fun vSk => pqxdhKeyIndFgPreImpl1KeyOrd useDh1 targetOrd spkOrd optUsk (some vSk) S P)
    (fun q s hFired => ⟨?_, fun x hx =>
      Nat.lt_of_lt_of_le hFired (fgPre1Key_lengths_mono useDh1
        (if useDh1 then curPrinSlot targetOrd q s else curSessSlot targetOrd q s)
        (curSpkSlot spkOrd q s) optUsk none P q s x hx).2.1⟩)
    (fun q s _ => ?_) oa hst obs
  · intro vSk
    cases q with
    | genSPK u j =>
      have hNeLen : (s.base.spkBundles.length == spkOrd) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hFired)
      have hNeSlot : (spkBundleFlatIdx S u j == S.N_spk_tot) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (spkSlotFlatIdx_lt S u.isLt j.isLt))
      unfold pqxdhKeyIndFgPreImpl1KeyOrd curSpkSlot pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreGenSPK
          liftFgBase
      simp only [StateT_run_mk, hNeLen, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => rfl
        | some p =>
          rcases p with ⟨_, _⟩
          simp [hNeSlot]
      · rfl
    | _ => dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, pqxdhKeyIndFgPreImpl, StateT_run_mk]
  · cases q with
    | genSPK u j =>
      by_cases hLen : (s.base.spkBundles.length == spkOrd) = true
      · unfold pqxdhKeyIndFgPreImpl1KeyOrd curSpkSlot pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreGenSPK
          liftFgBase
        simp only [StateT_run_mk, hLen, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, beq_self_eq_true]
        cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => exact Or.inl (fun _ => rfl)
          | some p =>
            rcases p with ⟨_, _⟩
            dsimp only
            refine Or.inr ⟨fun _ => by simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
                monadLift_self, StateT.run_set, pure_bind, bind_assoc], fun vSk x hx => ?_⟩
            simp only [StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set,
              pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨_, _, _, _, _, _, hEq⟩
            rw [(Prod.mk.inj hEq).2, ← beq_iff_eq.mp hLen]
            simp
        · exact Or.inl (fun _ => rfl)
      · refine Or.inl (fun vSk => ?_)
        have hNeSlot : (spkBundleFlatIdx S u j == S.N_spk_tot) = false :=
          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (spkSlotFlatIdx_lt S u.isLt j.isLt))
        unfold pqxdhKeyIndFgPreImpl1KeyOrd curSpkSlot pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreGenSPK
            liftFgBase
        simp only [StateT_run_mk, hLen, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => rfl
          | some p =>
            rcases p with ⟨_, _⟩
            simp [hNeSlot]
        · rfl
    | _ => exact Or.inl (fun _ => by dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key,
                                     pqxdhKeyIndFgPreImpl, StateT_run_mk])

private theorem evalDist_runKeyIndFgSim1Key_eq_preSample_ord {S : Setup} (useDh1 : Bool)
    (tOrd spkOrd : Nat) (P : Primitives) (A : KeyIndAdversary S)
    (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (uSk vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P
    𝒟[do
        let uSk ← sampleScalar32
        let vSk ← sampleScalar32
        let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (fullPre uSk vSk) A.run).run (KeyIndFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
      𝒟[runKeyIndFgSim1Key S P A >>= obs] := by
  intro fullPre
  unfold runKeyIndFgSim1Key
  simp only [bind_assoc]
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
        OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _),
      OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun uSk _ =>
        evalDist_preSample_spkOrd_1Key useDh1 tOrd spkOrd (some uSk) P A.run
          (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)))]
  cases useDh1
  · rw [evalDist_preSample_sessOrd_1Key tOrd spkOrd none P A.run
      (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)),
      pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq]; simp only [pure_bind]
  · rw [evalDist_preSample_prinOrd_dh1_1Key tOrd spkOrd none P A.run
      (KeyIndFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2)),
      pqxdhKeyIndFgPreImpl1KeyOrd_none_none_eq]; simp only [pure_bind]

/-! ## Dynamic slot retargeting and per-ordinal bounds -/

private theorem prinSlotAtOrd_of_ge {S : Setup} (st : KeyIndState S) (pOrd : Nat)
    (h : st.principals.length ≤ pOrd) : prinSlotAtOrd S st pOrd = S.N_id :=
  (prinSlotAtOrd_eq S st pOrd).trans (ordLookup_of_ge h)

private theorem spkSlotAtOrd_of_ge {S : Setup} (st : KeyIndState S) (spkOrd : Nat)
    (h : st.spkBundles.length ≤ spkOrd) : spkSlotAtOrd S st spkOrd = S.N_spk_tot :=
  (spkSlotAtOrd_eq S st spkOrd).trans (ordLookup_of_ge h)

private theorem sessSlotAtOrd_of_ge {S : Setup} (st : KeyIndState S) (sOrd : Nat)
    (h : st.sessions.length ≤ sOrd) : sessSlotAtOrd S st sOrd = S.N_send_tot :=
  (sessSlotAtOrd_eq S st sOrd).trans (ordLookup_of_ge h)

private theorem prinSlotAtOrd_cons_of_lt {S : Setup} {st st' : KeyIndState S} {u : Nat}
    {e : PrincipalEntry} {pOrd : Nat} (hP : st'.principals = (u, e) :: st.principals)
    (hLt : pOrd < st.principals.length) : prinSlotAtOrd S st' pOrd = prinSlotAtOrd S st pOrd := by
  rw [prinSlotAtOrd_eq, prinSlotAtOrd_eq, hP, ordLookup_cons_of_lt _ _ _ hLt]

private theorem spkSlotAtOrd_cons_of_lt {S : Setup} {st st' : KeyIndState S} {k : Nat × Nat}
    {bEntry : SpkBundleEntry} {spkOrd : Nat} (hS : st'.spkBundles = (k, bEntry) :: st.spkBundles)
    (hLt : spkOrd < st.spkBundles.length) : spkSlotAtOrd S st' spkOrd = spkSlotAtOrd S st spkOrd := by
  rw [spkSlotAtOrd_eq, spkSlotAtOrd_eq, hS, ordLookup_cons_of_lt _ _ _ hLt]

private theorem sessSlotAtOrd_cons_of_lt {S : Setup} {st st' : KeyIndState S}
    {s : KeyIndInitiatorEntry S} {sOrd : Nat} (hSe : st'.sessions = s :: st.sessions)
    (hLt : sOrd < st.sessions.length) : sessSlotAtOrd S st' sOrd = sessSlotAtOrd S st sOrd := by
  rw [sessSlotAtOrd_eq, sessSlotAtOrd_eq, hSe, ordLookup_cons_of_lt _ _ _ hLt]

private def ValidOrdInv {S : Setup} (spkOrd : Nat) (V : Bytes) (hst : KeyIndFgCutoffState S) : Prop :=
  (∀ kv ∈ hst.base.principals, kv.1 < S.N_id) ∧
  (∀ kb ∈ hst.base.spkBundles, kb.1.1 < S.N_id ∧ kb.1.2 < S.N_recv) ∧
  (∀ s ∈ hst.base.sessions, initSessionSlotIdx s.sid < S.N_send_tot) ∧
  spkTargetIsV (spkSlotAtOrd S hst.base spkOrd) V hst = true

private theorem validOrdInv_empty {S : Setup} (spkOrd : Nat) (V : Bytes) (secb : Bool) :
    ValidOrdInv spkOrd V (KeyIndFgCutoffState.empty S secb) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h), rfl⟩

private theorem spkBundleFlatIdxVal_lt_of_bounds {S : Setup} {k : Nat × Nat}
    (hk : k.1 < S.N_id ∧ k.2 < S.N_recv) : spkBundleFlatIdxVal S k < S.N_spk_tot :=
  spkSlotFlatIdx_lt S hk.1 hk.2

private theorem hasFiredSpk_of_spkOrd_lt {S : Setup} (spkOrd : Nat) (hst : KeyIndFgCutoffState S)
    (hSpkB : ∀ kb ∈ hst.base.spkBundles, kb.1.1 < S.N_id ∧ kb.1.2 < S.N_recv)
    (hLt : spkOrd < hst.base.spkBundles.length) :
    hasFiredSpk S (spkSlotAtOrd S hst.base spkOrd) hst := by
  obtain ⟨⟨⟨u0, j0⟩, b0⟩, hMem, hVal⟩ :=
    ordLookup_mem_of_lt (proj := fun kb : (Nat × Nat) × SpkBundleEntry => spkBundleFlatIdxVal S kb.1)
      (dflt := S.N_spk_tot) hLt
  have hk := hSpkB ((u0, j0), b0) hMem
  exact ⟨⟨u0, hk.1⟩, ⟨j0, hk.2⟩, by rw [spkSlotAtOrd_eq, hVal]; rfl,
    List.any_eq_true.mpr ⟨((u0, j0), b0), hMem, beq_self_eq_true _⟩⟩

private theorem pqxdhKeyIndFgPreImpl_sessions_len_of_ne_init {S : Setup}
    (useDh1 : Bool) (tIdx bIdx : Nat) (optU optV : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hNoInit : ∀ u, q ≠ .initPrin u)
    (hNoOpk : ∀ u i b, q ≠ .initiateOPK u i b) (hNoNoOpk : ∀ u i b, q ≠ .initiateNoOPK u i b)
    (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl useDh1 tIdx bIdx optU optV S P q).run hst)) :
    x.2.base.sessions.length = hst.base.sessions.length := by
  cases q with
  | initPrin u => exact absurd rfl (hNoInit u)
  | initiateOPK u i b => exact absurd rfl (hNoOpk u i b)
  | initiateNoOPK u i b => exact absurd rfl (hNoNoOpk u i b)
  | genSPK u j =>
    unfold pqxdhKeyIndFgPreImpl fgPreGenSPK at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
          intro h
          rw [(Prod.mk.inj h).2]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
        rintro ⟨_, _, _, _, _, _, _, _, hEq⟩
        rw [(Prod.mk.inj hEq).2]
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro h
      rw [(Prod.mk.inj h).2]
  | corruptIK _ | revealSpkSk _ _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with hEq | hEq <;> rw [hEq]
  | genOPK _ _ _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with hEq | ⟨_, _, hEq⟩ <;> rw [hEq]
  | testSession _ | revealSessionKey _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with ⟨_, _, _, hM⟩
    simpa using congrArg List.length hM
  | acceptOPK _ _ _ _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with ⟨_, _, hSe, _⟩
    rw [hSe]
  | acceptNoOPK _ _ _ _ | roQuery _ | registerKey _ | revealDhSecrets =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with ⟨_, _, _, hSe⟩
    rw [hSe]

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv {S : Setup}
    (useDh1 : Bool) (tOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hInv : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    ValidOrdInv spkOrd (P.x25519Base vSk) x.2 := by
  set V := P.x25519Base vSk
  rcases hInv with ⟨hPrinB, hSpkB, hSessB, hSpkV⟩
  have hUnchSpk : x.2.base.spkBundles = hst.base.spkBundles →
      spkTargetIsV (spkSlotAtOrd S x.2.base spkOrd) V x.2 = true := fun hS => by
    have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
      unfold spkSlotAtOrd
      rw [hS]
    unfold spkTargetIsV at hSpkV ⊢
    rw [hOrdEq, hS]
    exact hSpkV
  have hInitHelper : ∀ (sIdx : Nat) (sid : SessionId S), IsSendSessionId S sid →
      ∀ (u : Fin S.N_id) (bundle : PreKeyBundleInput),
      (x.1, x.2.base) ∈ support ((fgPreInitiate useDh1 sIdx (some uSk) S P sid u bundle).run hst.base) →
      ValidOrdInv spkOrd V x.2 := fun sIdx sid hSend u bundle hb => by
    rcases fgPreInitiate_elim_sid useDh1 sIdx (some uSk) P sid u bundle hst.base (x.1, x.2.base) hb with
      hEq | ⟨s, _, hSid, _, hEq⟩
    · dsimp only at hEq
      exact ⟨hEq ▸ hPrinB, hEq ▸ hSpkB, hEq ▸ hSessB, hUnchSpk (by rw [hEq])⟩
    · dsimp only at hEq
      exact ⟨by rw [hEq]; exact hPrinB, by rw [hEq]; exact hSpkB, fun s0 hs0 => by
        rw [hEq] at hs0
        rcases List.mem_cons.mp hs0 with rfl | hOld
        · exact hSid ▸ initSessionSlotIdx_lt_of_isSendSessionId sid hSend
        · exact hSessB s0 hOld, hUnchSpk (by rw [hEq])⟩
  have hCases : (∃ u, q = .initPrin u) ∨ (∃ u i b, q = .initiateOPK u i b) ∨
      (∃ u i b, q = .initiateNoOPK u i b) ∨
      ((∀ u, q ≠ .initPrin u) ∧ (∀ u i b, q ≠ .initiateOPK u i b) ∧ (∀ u i b, q ≠ .initiateNoOPK u i b)) := by
    cases q with
    | initPrin u => exact Or.inl ⟨u, rfl⟩
    | initiateOPK u i b => exact Or.inr (Or.inl ⟨u, i, b, rfl⟩)
    | initiateNoOPK u i b => exact Or.inr (Or.inr (Or.inl ⟨u, i, b, rfl⟩))
    | _ => exact Or.inr (Or.inr (Or.inr
        ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩))
  rcases hCases with ⟨u, rfl⟩ | ⟨u, i, bundle, rfl⟩ | ⟨u, i, bundle, rfl⟩ | ⟨hNeInit, hNoOpk, hNoNoOpk⟩
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim useDh1 _ (some uSk) P u hst x hx with hB | ⟨_, _, _, hB⟩
    · exact ⟨by rw [hB]; exact hPrinB, by rw [hB]; exact hSpkB, by rw [hB]; exact hSessB, hUnchSpk (by rw [hB])⟩
    · refine ⟨fun kv hMem => ?_, by rw [hB]; exact hSpkB, by rw [hB]; exact hSessB, hUnchSpk (by rw [hB])⟩
      rw [hB] at hMem
      exact (List.mem_cons.mp hMem).elim (fun h => h ▸ u.isLt) (hPrinB kv)
  · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hInitHelper _ (.sendOPK u i) trivial u bundle
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq
      have hB := (Prod.mk.inj hEq).2
      exact ⟨by rw [hB]; exact hPrinB, by rw [hB]; exact hSpkB, by rw [hB]; exact hSessB, hUnchSpk (by rw [hB])⟩
  · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hInitHelper _ (.sendNoOPK u i) trivial u bundle
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq
      have hB := (Prod.mk.inj hEq).2
      exact ⟨by rw [hB]; exact hPrinB, by rw [hB]; exact hSpkB, by rw [hB]; exact hSessB, hUnchSpk (by rw [hB])⟩
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q hNeInit] at hx
    have hSessLen := pqxdhKeyIndFgPreImpl_sessions_len_of_ne_init useDh1 _ (curSpkSlot spkOrd q hst)
      (some uSk) (some vSk) P q hNeInit hNoOpk hNoNoOpk hst x hx
    refine mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst x
        hx
      (fun hP hS _ hSe => ⟨hP ▸ hPrinB, hS ▸ hSpkB, hSe ▸ hSessB, hUnchSpk hS⟩)
      (fun u _ hq _ _ => absurd hq (hNeInit u))
      (fun u _ _ _ _ hB => ⟨fun kv hMem => by
        rw [hB] at hMem
        rcases List.mem_map.mp hMem with ⟨⟨idx, e⟩, hOld, hEq⟩
        have h1 : kv.1 = idx := by dsimp only at hEq; split_ifs at hEq <;> (subst hEq; rfl)
        exact h1 ▸ hPrinB (idx, e) hOld, by rw [hB]; exact hSpkB, by rw [hB]; exact hSessB, hUnchSpk (by rw [hB])⟩)
      (fun u j bEntry hq hAny _ hTgt hB => ?_)
      (fun _ _ _ _ _ _ _ hB =>
          ⟨by rw [hB]; exact hPrinB, by rw [hB]; exact hSpkB, by rw [hB]; exact hSessB, hUnchSpk (by rw [hB])⟩)
      (fun s _ _ hB => by rw [hB] at hSessLen; simp at hSessLen)
      (fun _ _ _ hP hS hSe _ => ⟨hP ▸ hPrinB, hS ▸ hSpkB, hSe ▸ hSessB, hUnchSpk hS⟩)
      (fun f hfSid _ _ _ hP hS _ hSe => ⟨hP ▸ hPrinB, hS ▸ hSpkB, fun s hs => by
        rw [hSe, List.mem_map] at hs
        rcases hs with ⟨s0, hs0, rfl⟩
        rw [hfSid s0]
        exact hSessB s0 hs0, hUnchSpk hS⟩)
      (fun u j hB => ⟨by rw [hB]; exact hPrinB, fun kb hMem => by
        rw [hB] at hMem
        rcases List.mem_map.mp hMem with ⟨⟨idx, b⟩, hOld, hEq⟩
        have h1 : kb.1 = idx := by dsimp only at hEq; split_ifs at hEq <;> (subst hEq; rfl)
        exact h1 ▸ hSpkB (idx, b) hOld, by rw [hB]; exact hSessB, by
        have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
          rw [spkSlotAtOrd_eq, spkSlotAtOrd_eq, hB]; exact ordLookup_map_eq (fun ⟨_, _⟩ =>
              by dsimp; split_ifs <;> rfl) _ _
        rw [hOrdEq, spkTargetIsV_map_revealed_base _ V u j hst x.2 hB]
        exact hSpkV⟩)
    have hSpkB' : ∀ kb ∈ x.2.base.spkBundles, kb.1.1 < S.N_id ∧ kb.1.2 < S.N_recv := fun kb hMem => by
      rw [hB] at hMem
      exact (List.mem_cons.mp hMem).elim (fun h => h ▸ ⟨u.isLt, j.isLt⟩) (hSpkB kb)
    refine ⟨by rw [hB]; exact hPrinB, hSpkB', by rw [hB]; exact hSessB, ?_⟩
    rcases lt_trichotomy spkOrd hst.base.spkBundles.length with hLt | hEqLen | hGt
    · rw [spkSlotAtOrd_cons_of_lt (by rw [hB]) hLt]
      have hFired := hasFiredSpk_of_spkOrd_lt spkOrd hst hSpkB hLt
      have hNeSlot : (spkBundleFlatIdx S u j == spkSlotAtOrd S hst.base spkOrd) = false :=
        Bool.eq_false_iff.mpr fun hS =>
            Bool.false_ne_true (hAny.symm.trans (spkBundles_any_of_hasFiredSpk S _ hst hFired u j hS))
      unfold spkTargetIsV at hSpkV ⊢
      rw [hB]
      dsimp only
      rw [List.all_cons, hSpkV, Bool.and_true]
      simpa [spkBundleFlatIdxVal, spkBundleFlatIdx] using Or.inl hNeSlot
    · have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkBundleFlatIdx S u j := by
        rw [spkSlotAtOrd_eq, hB, hEqLen]
        dsimp only
        rw [ordLookup_cons_eq]
        rfl
      rw [hOrdEq]
      have hPk : bEntry.spkPk = V := (hTgt vSk rfl (by simp [hq, curSpkSlot, hEqLen])).2
      unfold spkTargetIsV
      rw [hB]
      dsimp only
      rw [List.all_cons]
      refine Bool.and_eq_true_iff.mpr ⟨by simp [spkBundleFlatIdxVal, spkBundleFlatIdx, hPk],
        List.all_eq_true.mpr fun ⟨k, bOld⟩ hMem => ?_⟩
      have hk := hSpkB (k, bOld) hMem
      have hNe : (spkBundleFlatIdxVal S k == spkBundleFlatIdx S u j) = false := Bool.eq_false_iff.mpr fun hE => by
        have hInj := spkBundleFlatIdx_inj S ⟨k.1, hk.1⟩ u ⟨k.2, hk.2⟩ j (beq_iff_eq.mp hE)
        exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
          ⟨(k, bOld), hMem, beq_iff_eq.mpr (Prod.ext (congrArg Fin.val hInj.1) (congrArg Fin.val hInj.2))⟩))
      simp [hNe]
    · rw [spkSlotAtOrd_of_ge x.2.base spkOrd (by rw [hB]; dsimp only [List.length_cons]; omega)]
      exact List.all_eq_true.mpr fun ⟨k, b0⟩ hMem => by
        simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (spkBundleFlatIdxVal_lt_of_bounds (hSpkB' (k, b0) hMem)))]

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_spkSlotAtOrd_eq_of_lt {S : Setup}
    (useDh1 : Bool) (tOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hSpkOrdLt : spkOrd < hst.base.spkBundles.length)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
  have hInitOrNe : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
    cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr (fun _ h => by cases h)
  rcases hInitOrNe with ⟨u, rfl⟩ | hNeInit
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim useDh1 _ (some uSk) P u hst x hx with hB | ⟨_, _, _, hB⟩ <;>
      (unfold spkSlotAtOrd; rw [hB])
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q hNeInit] at hx
    exact mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst x
        hx
      (fun _ hS _ _ => by unfold spkSlotAtOrd; rw [hS]) (fun u _ hq _ _ => absurd hq (hNeInit u))
      (fun _ _ _ _ _ hB => by unfold spkSlotAtOrd; rw [hB])
      (fun _ _ _ _ _ _ _ hB => spkSlotAtOrd_cons_of_lt (by rw [hB]) hSpkOrdLt)
      (fun _ _ _ _ _ _ _ hB => by unfold spkSlotAtOrd; rw [hB])
      (fun _ _ _ hB => by unfold spkSlotAtOrd; rw [hB])
      (fun _ _ _ _ hS _ _ => by unfold spkSlotAtOrd; rw [hS])
      (fun _ _ _ _ _ _ hS _ _ => by unfold spkSlotAtOrd; rw [hS])
      (fun _ _ hB => by
        rw [spkSlotAtOrd_eq, spkSlotAtOrd_eq, hB]; exact ordLookup_map_eq (fun ⟨_, _⟩ =>
            by dsimp; split_ifs <;> rfl) _ _)

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_spkTargetRevealed {S : Setup}
    (useDh1 : Bool) (tOrd spkOrd bIdx : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hRev : spkTargetRevealed bIdx hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    bIdx < S.N_spk_tot ∧ spkTargetRevealed bIdx x.2 = true := by
  unfold spkTargetRevealed at hRev
  rcases Bool.and_eq_true_iff.mp hRev with ⟨hDec, hAll⟩
  have hFired : hasFiredSpk S bIdx hst := of_decide_eq_true hDec
  refine ⟨by rcases hFired with ⟨u0, j0, rfl, _⟩; exact spkSlotFlatIdx_lt S u0.isLt j0.isLt, ?_⟩
  have hInitOrNe : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
    cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr (fun _ h => by cases h)
  rcases hInitOrNe with ⟨u, rfl⟩ | hNeInit
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim useDh1 _ (some uSk) P u hst x hx with hB | ⟨_, _, _, hB⟩ <;>
      (rw [spkTargetRevealed_eq_of_spkBundles_eq bIdx (hst1 := hst) (hst2 := x.2) (by rw [hB])];
       exact Bool.and_eq_true_iff.mpr ⟨hDec, hAll⟩)
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q hNeInit] at hx
    unfold spkTargetRevealed
    rw [decide_eq_true ((pqxdhKeyIndFgPreImpl_preserves_hasFired useDh1 _ (curSpkSlot spkOrd q hst)
      (some uSk) (some vSk) P q hst x hx).1 bIdx hFired), Bool.true_and]
    have hUnch : x.2.base.spkBundles = hst.base.spkBundles →
        x.2.base.spkBundles.all (fun (k, b) => !(spkBundleFlatIdxVal S k == bIdx) || b.revealed) = true :=
      fun hS => hS ▸ hAll
    refine mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst x
        hx
      (fun _ hS _ _ => hUnch hS) (fun u _ hq _ _ => absurd hq (hNeInit u))
      (fun _ _ _ _ _ hB => hUnch (by rw [hB]))
      (fun u j _ _ hAny _ _ hB => by
        rw [hB]
        dsimp only
        rw [List.all_cons, hAll, Bool.and_true]
        have hNe : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := Bool.eq_false_iff.mpr fun hSlot =>
          Bool.false_ne_true (hAny.symm.trans (spkBundles_any_of_hasFiredSpk S bIdx hst hFired u j hSlot))
        simp [hNe])
      (fun _ _ _ _ _ _ _ hB => hUnch (by rw [hB])) (fun _ _ _ hB => hUnch (by rw [hB]))
      (fun _ _ _ _ hS _ _ => hUnch hS) (fun _ _ _ _ _ _ hS _ _ => hUnch hS)
      (fun _ _ hB => by
        rw [hB]
        dsimp only
        rw [List.all_map, List.all_eq_true]
        rintro ⟨k, b⟩ hMem
        dsimp only [Function.comp_apply]; split_ifs <;> [simp; exact List.all_eq_true.mp hAll (k, b) hMem])

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_spkRevOrd {S : Setup}
    (useDh1 : Bool) (tOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hR : spkTargetRevealed (spkSlotAtOrd S hst.base spkOrd) hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    spkTargetRevealed (spkSlotAtOrd S x.2.base spkOrd) x.2 = true := by
  rcases pqxdhKeyIndFgPreImpl1KeyOrd_preserves_spkTargetRevealed useDh1 tOrd spkOrd
    (spkSlotAtOrd S hst.base spkOrd) uSk vSk P q hst hR x hx with ⟨hbLt, hR'⟩
  have hSpkOrdLt : spkOrd < hst.base.spkBundles.length :=
    Nat.lt_of_not_ge fun hGe => Nat.ne_of_lt hbLt (spkSlotAtOrd_of_ge hst.base spkOrd hGe)
  exact (pqxdhKeyIndFgPreImpl1KeyOrd_spkSlotAtOrd_eq_of_lt useDh1 tOrd spkOrd uSk vSk P q hst hSpkOrdLt x hx).symm
      ▸ hR'

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh1Ord {S : Setup}
    (pOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hInv : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh1Full (prinSlotAtOrd S hst.base pOrd) (spkSlotAtOrd S hst.base spkOrd) hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    deadDh1Full (prinSlotAtOrd S x.2.base pOrd) (spkSlotAtOrd S x.2.base spkOrd) x.2 = true := by
  rcases Bool.or_eq_true_iff.mp hDead with hD | hR
  · set uCur := prinSlotAtOrd S hst.base pOrd
    unfold deadDh1 at hD
    cases hFP : hst.base.principals.find? (fun (u0, _) => u0 == uCur) with
    | none =>
        rw [hFP] at hD
        cases hD
    | some p0 =>
      rcases p0 with ⟨u0, e0⟩
      rw [hFP] at hD
      have hu0Mem : (u0, e0) ∈ hst.base.principals := List.mem_of_find?_eq_some hFP
      have hu0Eq : u0 = uCur :=
          beq_iff_eq.mp (List.find?_some (p := fun (kv : Nat × PrincipalEntry) => kv.1 == uCur) hFP)
      have hpOrdLt : pOrd < hst.base.principals.length :=
        Nat.lt_of_not_ge fun hGe =>
            Nat.ne_of_lt (show uCur < S.N_id from hu0Eq ▸ hInv.1 (u0,
                e0) hu0Mem) (prinSlotAtOrd_of_ge hst.base pOrd hGe)
      refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
      have hUnchP : x.2.base.principals = hst.base.principals → deadDh1 (prinSlotAtOrd S x.2.base pOrd) x.2 = true :=
          fun hP => by
        rw [show prinSlotAtOrd S x.2.base pOrd = uCur by unfold uCur prinSlotAtOrd; rw [hP],
            deadDh1_eq_of_principals uCur (hst1 := hst) (hst2 := x.2) hP]; unfold deadDh1; rw [hFP]; exact hD
      have hInitOrNe : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
        cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr (fun _ h => by cases h)
      rcases hInitOrNe with ⟨u, rfl⟩ | hNeInit
      · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
        rcases fgPreInitPrin1Key_elim true _ (some uSk) P u hst x hx with hB | ⟨hAny, _, _, hB⟩
        · exact hUnchP (by rw [hB])
        · rw [prinSlotAtOrd_cons_of_lt (by rw [hB]) hpOrdLt]
          have hNeU : (u.val == uCur) = false := Bool.eq_false_iff.mpr fun hE => Bool.false_ne_true
            (hAny.symm.trans (List.any_eq_true.mpr
                ⟨(u0, e0), hu0Mem, beq_iff_eq.mpr (hu0Eq.trans (beq_iff_eq.mp hE).symm)⟩))
          unfold deadDh1
          rw [hB]
          dsimp only [List.find?]
          rw [hNeU, hFP]
          exact hD
      · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
        rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin true _ _ _ _ P q hNeInit] at hx
        refine mem_support_pqxdhKeyIndFgPreImpl_elim true _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst
            x hx
          (fun hP _ _ _ => hUnchP hP) (fun u _ hq _ _ => absurd hq (hNeInit u))
          (fun u _ _ _ _ hB => by
            rw [show prinSlotAtOrd S x.2.base pOrd = uCur by
              rw [prinSlotAtOrd_eq,
                  hB]; exact (ordLookup_map_eq (fun ⟨_, _⟩ =>
                      by dsimp; split_ifs <;> rfl) _ _).trans (prinSlotAtOrd_eq S hst.base pOrd).symm]
            unfold deadDh1
            rw [hB]
            dsimp only
            have hPred : ((fun (p : ℕ × PrincipalEntry) => p.1 == uCur) ∘ fun (p : ℕ × PrincipalEntry) =>
                if p.1 == u.val then (p.1, { p.2 with corrupted := true }) else (p.1, p.2)) =
                (fun (p : ℕ × PrincipalEntry) => p.1 == uCur) :=
                    funext fun ⟨idx, e⟩ => by dsimp only [Function.comp_apply]; split_ifs <;> rfl
            rw [List.find?_map, hPred, hFP]; dsimp only [Option.map_some]; split_ifs <;> simp [hD])
          (fun _ _ _ _ _ _ _ hB => hUnchP (by rw [hB])) (fun _ _ _ _ _ _ _ hB => hUnchP (by rw [hB]))
          (fun _ _ _ hB => hUnchP (by rw [hB])) (fun _ _ _ hP _ _ _ => hUnchP hP)
          (fun _ _ _ _ _ hP _ _ _ => hUnchP hP) (fun _ _ hB => hUnchP (by rw [hB]))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (pqxdhKeyIndFgPreImpl1KeyOrd_preserves_spkRevOrd true pOrd spkOrd uSk vSk
      P q hst hR x hx))

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh3Ord {S : Setup}
    (sOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hInv : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh3Full P (sessSlotAtOrd S hst.base sOrd) (spkSlotAtOrd S hst.base spkOrd) (P.x25519Base vSk) hst =
        true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    deadDh3Full P (sessSlotAtOrd S x.2.base sOrd) (spkSlotAtOrd S x.2.base spkOrd) (P.x25519Base vSk) x.2 = true :=
        by
  have hInv' := pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv false sOrd spkOrd uSk vSk P q hst hInv x hx
  rcases Bool.or_eq_true_iff.mp hDead with hD | hR
  · set sCur := sessSlotAtOrd S hst.base sOrd
    unfold deadDh3 at hD
    rcases Bool.and_eq_true_iff.mp hD with ⟨_, hSessFind⟩
    cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sCur) with
    | none =>
        rw [hFS] at hSessFind
        cases hSessFind
    | some s0 =>
      rw [hFS] at hSessFind
      have hs0Mem : s0 ∈ hst.base.sessions := List.mem_of_find?_eq_some hFS
      have hs0Eq : initSessionSlotIdx s0.sid = sCur :=
        beq_iff_eq.mp (List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sCur)
            hFS)
      have hsCurLt : sCur < S.N_send_tot := hs0Eq ▸ hInv.2.2.1 s0 hs0Mem
      have hsOrdLt : sOrd < hst.base.sessions.length :=
        Nat.lt_of_not_ge fun hGe => Nat.ne_of_lt hsCurLt (sessSlotAtOrd_of_ge hst.base sOrd hGe)
      have hFired : hasFiredSess S sCur hst := List.any_eq_true.mpr ⟨s0, hs0Mem, beq_iff_eq.mpr hs0Eq⟩
      refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
      unfold deadDh3
      rw [hInv'.2.2.2, Bool.true_and]
      have hUnchS : x.2.base.sessions = hst.base.sessions →
          (match x.2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sessSlotAtOrd S x.2.base sOrd) with
            | some s => P.pow8 s.peerSpkPk != P.pow8 (P.x25519Base vSk) | none => false) = true := fun hSe => by
        rw [show sessSlotAtOrd S x.2.base sOrd =
            sCur by unfold sCur sessSlotAtOrd; rw [hSe], hSe, hFS]; exact hSessFind
      have hInitOrNe : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
        cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr (fun _ h => by cases h)
      rcases hInitOrNe with ⟨u, rfl⟩ | hNeInit
      · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
        rcases fgPreInitPrin1Key_elim false _ (some uSk) P u hst x hx with hB | ⟨_, _, _,
            hB⟩ <;> exact hUnchS (by rw [hB])
      · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
        rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin false _ _ _ _ P q hNeInit] at hx
        refine mem_support_pqxdhKeyIndFgPreImpl_elim false _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q
            hst x hx
          (fun _ _ _ hSe => hUnchS hSe) (fun u _ hq _ _ => absurd hq (hNeInit u))
          (fun _ _ _ _ _ hB => hUnchS (by rw [hB])) (fun _ _ _ _ _ _ _ hB => hUnchS (by rw [hB]))
          (fun _ _ _ _ _ _ _ hB => hUnchS (by rw [hB]))
          (fun s _ hAnyF hB => by
            rw [sessSlotAtOrd_cons_of_lt (by rw [hB]) hsOrdLt]
            have hNeS : (initSessionSlotIdx s.sid == sCur) = false := Bool.eq_false_iff.mpr fun hE =>
              Bool.false_ne_true (hAnyF.symm.trans (sessions_any_of_hasFiredSess sCur hst hFired s.sid hE
                  (by rw [beq_iff_eq.mp hE]; exact hsCurLt)))
            rw [hB]
            dsimp only [List.find?]
            rw [hNeS, hFS]
            exact hSessFind)
          (fun _ _ _ _ _ hSe _ => hUnchS hSe)
          (fun f hfSid _ hfPeer _ _ _ _ hSe => by
            rw [show sessSlotAtOrd S x.2.base sOrd = sCur by
              rw [sessSlotAtOrd_eq, hSe]
              exact (ordLookup_map_eq (proj := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid)
                (fun s => congrArg initSessionSlotIdx (hfSid s)) _ _).trans (sessSlotAtOrd_eq S hst.base sOrd).symm,
                    hSe]
            have hPred : (fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sCur) ∘ f =
                (fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sCur) :=
                    funext fun s => by dsimp; rw [hfSid s]
            rw [List.find?_map, hPred, hFS]
            dsimp only [Option.map_some]
            rw [hfPeer s0]
            exact hSessFind)
          (fun _ _ hB => hUnchS (by rw [hB]))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (pqxdhKeyIndFgPreImpl1KeyOrd_preserves_spkRevOrd false sOrd spkOrd uSk
      vSk P q hst hR x hx))

private theorem erasePrincipalsFg_of_absent (uIdx : Nat) (L : List (Nat × PrincipalEntry))
    (hAbs : ∀ kv ∈ L, kv.1 ≠ uIdx) : erasePrincipalsFg uIdx L = L := by
  unfold erasePrincipalsFg erasePrincipalEntryFg
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun ⟨idx, _⟩ h => by simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]

private theorem eraseSpkBundlesFg_of_absent {S : Setup} (bIdx : Nat)
    (L : List ((Nat × Nat) × SpkBundleEntry)) (hAbs : ∀ kb ∈ L, spkBundleFlatIdxVal S kb.1 ≠ bIdx) :
    eraseSpkBundlesFg S bIdx L = L := by
  unfold eraseSpkBundlesFg eraseSpkBundleEntryFg
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun ⟨k, _⟩ h => by simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]

private theorem eraseSessionsFg_of_absent {S : Setup} (sIdx : Nat)
    (L : List (KeyIndInitiatorEntry S)) (hAbs : ∀ s ∈ L, initSessionSlotIdx s.sid ≠ sIdx) :
    eraseSessionsFg sIdx L = L := by
  unfold eraseSessionsFg eraseSessionEntryFg
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun s h => by simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]

private theorem spkTargetIsV_of_absent {S : Setup} (bIdx : Nat) (V : Bytes) (hst : KeyIndFgCutoffState S)
    (hAbs : ∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ bIdx) :
    spkTargetIsV bIdx V hst = true :=
  List.all_eq_true.mpr fun ⟨k, _⟩ h => by simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]

private theorem spkTargetRevealed_of_absent {S : Setup} (bIdx : Nat) (hst : KeyIndFgCutoffState S)
    (hAbs : ∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ bIdx) :
    spkTargetRevealed bIdx hst = false := by
  unfold spkTargetRevealed
  have hNot : ¬ hasFiredSpk S bIdx hst := fun ⟨u0, j0, hEq, hAny⟩ => by
    rcases List.any_eq_true.mp hAny with ⟨⟨k, b⟩, hMem, hkEq⟩
    exact hAbs (k, b) hMem (by simp [beq_iff_eq.mp hkEq, ← hEq, spkBundleFlatIdxVal, spkBundleFlatIdx])
  rw [decide_eq_false hNot, Bool.false_and]

private theorem deadDh1_of_absent {S : Setup} (uIdx : Nat) (hst : KeyIndFgCutoffState S)
    (hAbs : ∀ kv ∈ hst.base.principals, kv.1 ≠ uIdx) : deadDh1 uIdx hst = false := by
  unfold deadDh1
  rw [List.find?_eq_none.mpr fun ⟨idx, _⟩ h => by simpa [beq_iff_eq] using hAbs _ h]

private theorem deadDh3_of_absent_sess {S : Setup} (P : Primitives) (sIdx bIdx : Nat) (V : Bytes)
    (hst : KeyIndFgCutoffState S) (hAbs : ∀ s ∈ hst.base.sessions, initSessionSlotIdx s.sid ≠ sIdx) :
    deadDh3 P sIdx bIdx V hst = false := by
  unfold deadDh3
  rw [List.find?_eq_none.mpr fun s h => by simpa [beq_iff_eq] using hAbs s h, Bool.and_false]

private theorem clearTargetSecIKAsign_of_absent {S : Setup} (uIdx : Nat) (st : FgKeyIndSimState S)
    (hAbs : ∀ kv ∈ st.base.principals, kv.1 ≠ uIdx) : clearTargetSecIKAsign uIdx st = st := by
  have hM : st.base.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx e)) = st.base.principals :=
      by
    unfold clearTargetPrinSecSign
    conv_rhs => rw [← List.map_id st.base.principals]
    exact List.map_congr_left fun ⟨idx, _⟩ h => by simp [beq_eq_false_iff_ne.mpr (hAbs _ h)]
  unfold clearTargetSecIKAsign clearTargetSecIKAsignBase
  cases st
  dsimp only at hM ⊢
  congr 1
  cases ‹KeyIndState S›
  simpa using hM

private theorem bundleSignedMessages_of_absent (uIdx : Nat) (L : List ((Nat × Nat) × SpkBundleEntry))
    (hAbs : ∀ kb ∈ L, kb.1.1 ≠ uIdx) : bundleSignedMessages uIdx L = [] := by
  unfold bundleSignedMessages
  rw [List.filter_eq_nil_iff.mpr fun ⟨⟨_, _⟩, _⟩ h => by simpa [beq_iff_eq] using hAbs _ h]; rfl

private theorem deadDh1Full_retarget {S : Setup} (u0 u1 b0 b1 : Nat) (hst : KeyIndFgCutoffState S)
    (hu : u0 = u1 ∨ (∀ kv ∈ hst.base.principals, kv.1 ≠ u0 ∧ kv.1 ≠ u1))
    (hb : b0 = b1 ∨
        (∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ b0 ∧ spkBundleFlatIdxVal S kb.1 ≠ b1)) :
    deadDh1Full u0 b0 hst = deadDh1Full u1 b1 hst := by
  have h1 : deadDh1 u0 hst = deadDh1 u1 hst :=
    hu.elim (fun h => h ▸ rfl) fun hA => by rw [deadDh1_of_absent u0 hst (fun kv h => (hA kv h).1),
                                            deadDh1_of_absent u1 hst (fun kv h => (hA kv h).2)]
  have h2 : spkTargetRevealed b0 hst = spkTargetRevealed b1 hst :=
    hb.elim (fun h => h ▸ rfl) fun hA => by rw [spkTargetRevealed_of_absent b0 hst (fun kb h => (hA kb h).1),
                                            spkTargetRevealed_of_absent b1 hst (fun kb h => (hA kb h).2)]
  unfold deadDh1Full
  rw [h1, h2]

private theorem deadDh3Full_retarget {S : Setup} (P : Primitives) (s0 s1 b0 b1 : Nat) (V : Bytes)
    (hst : KeyIndFgCutoffState S)
    (hs : s0 = s1 ∨ (∀ s ∈ hst.base.sessions, initSessionSlotIdx s.sid ≠ s0 ∧ initSessionSlotIdx s.sid ≠ s1))
    (hb : b0 = b1 ∨
        (∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ b0 ∧ spkBundleFlatIdxVal S kb.1 ≠ b1)) :
    deadDh3Full P s0 b0 V hst = deadDh3Full P s1 b1 V hst := by
  have hSpkV : spkTargetIsV b0 V hst = spkTargetIsV b1 V hst :=
    hb.elim (fun h => h ▸ rfl) fun hA => by rw [spkTargetIsV_of_absent b0 V hst (fun kb h => (hA kb h).1),
                                            spkTargetIsV_of_absent b1 V hst (fun kb h => (hA kb h).2)]
  have h1 : deadDh3 P s0 b0 V hst = deadDh3 P s1 b1 V hst :=
    hs.elim (fun h => by subst h; unfold deadDh3; rw [hSpkV]) fun hA => by
      rw [deadDh3_of_absent_sess P s0 b0 V hst (fun s h => (hA s h).1),
          deadDh3_of_absent_sess P s1 b1 V hst (fun s h => (hA s h).2)]
  have h2 : spkTargetRevealed b0 hst = spkTargetRevealed b1 hst :=
    hb.elim (fun h => h ▸ rfl) fun hA => by rw [spkTargetRevealed_of_absent b0 hst (fun kb h => (hA kb h).1),
                                            spkTargetRevealed_of_absent b1 hst (fun kb h => (hA kb h).2)]
  unfold deadDh3Full
  rw [h1, h2]

private theorem fgSimInvDh1_1Key_retarget {S : Setup} (b : QueryBudget) (P : Primitives)
    (R : FgSlotReps P) (u0 u1 b0 b1 : Nat) (uSk vSk : Bytes) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hu : u0 = u1 ∨
        ((∀ kv ∈ hst.base.principals, kv.1 ≠ u0 ∧ kv.1 ≠ u1) ∧ (∀ kb ∈ hst.base.spkBundles, kb.1.1 ≠ u0)))
    (hb : b0 = b1 ∨
        (∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ b0 ∧ spkBundleFlatIdxVal S kb.1 ≠ b1))
    (hInv : FgSimInvDh1_1Key S b P R u0 b0 uSk vSk rem hst st) :
    FgSimInvDh1_1Key S b P R u1 b1 uSk vSk rem hst st := by
  rcases hInv with ⟨stGhost, hSim, ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hSpkV, hPrin, hSpk, hOpk, hSess⟩,
      hBudget, hSecEq⟩
  have hEraseP : erasePrincipalsFg u0 hst.base.principals = erasePrincipalsFg u1 hst.base.principals :=
    hu.elim (fun h => h ▸ rfl) fun ⟨hA, _⟩ => by rw [erasePrincipalsFg_of_absent u0 _ (fun kv h => (hA kv h).1),
                                                 erasePrincipalsFg_of_absent u1 _ (fun kv h => (hA kv h).2)]
  have hEraseB : eraseSpkBundlesFg S b0 hst.base.spkBundles = eraseSpkBundlesFg S b1 hst.base.spkBundles :=
    hb.elim (fun h => h ▸ rfl) fun hA => by rw [eraseSpkBundlesFg_of_absent b0 _ (fun kb h => (hA kb h).1),
                                            eraseSpkBundlesFg_of_absent b1 _ (fun kb h => (hA kb h).2)]
  refine ⟨stGhost,
    hu.elim (fun h => h ▸ hSim) fun ⟨hA, _⟩ => by
      have hGP : stGhost.base.principals = hst.base.principals := by
        rw [hBase]
        exact erasePrincipalsFg_of_absent u0 _ (fun kv h => (hA kv h).1)
      rw [hSim, clearTargetSecIKAsign_of_absent u0 stGhost (hGP ▸ fun kv h => (hA kv h).1),
          clearTargetSecIKAsign_of_absent u1 stGhost (hGP ▸ fun kv h => (hA kv h).2)],
    ⟨by rw [hBase]; unfold eraseStateFg; simp only [↓reduceIte, hEraseP, hEraseB],
     hAdv, hCache, hFgLen, hAdvLen, hVEc,
     hb.elim (fun h => h ▸ hSpkV) fun hA => spkTargetIsV_of_absent b1 _ hst (fun kb h => (hA kb h).2),
     fun kv hMem => ⟨(hPrin kv hMem).1, (hPrin kv hMem).2.1, fun hEq =>
       hu.elim (fun h => (hPrin kv hMem).2.2 (h ▸ hEq)) fun ⟨hA, _⟩ => absurd (beq_iff_eq.mp hEq) (hA kv hMem).2⟩,
     fun kb hMem => ⟨(hSpk kb hMem).1, (hSpk kb hMem).2.1, fun hEq =>
       hb.elim (fun h => (hSpk kb hMem).2.2 (h ▸ hEq)) fun hA => absurd (beq_iff_eq.mp hEq) (hA kb hMem).2⟩,
     hOpk, hSess⟩,
    hu.elim (fun h => h ▸ hBudget) fun ⟨_, hNo⟩ =>
        by rw [bundleSignedMessages_of_absent u0 _ hNo] at hBudget; dsimp only [List.length_nil] at hBudget; omega,
    hSecEq⟩

private theorem fgSimInvDh3_1Key_retarget {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (s0 s1 b0 b1 : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hs : s0 = s1 ∨ (∀ s ∈ hst.base.sessions, initSessionSlotIdx s.sid ≠ s0 ∧ initSessionSlotIdx s.sid ≠ s1))
    (hb : b0 = b1 ∨
        (∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ b0 ∧ spkBundleFlatIdxVal S kb.1 ≠ b1))
    (hInv : FgSimInvDh3_1Key S b P hP s0 b0 uSk vSk huSk hvSk rem hst st) :
    FgSimInvDh3_1Key S b P hP s1 b1 uSk vSk huSk hvSk rem hst st := by
  rcases hInv with ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hSpkV, hPrin, hSpk, hOpk, hSess⟩
  have hEraseS : eraseSessionsFg s0 hst.base.sessions = eraseSessionsFg s1 hst.base.sessions :=
    hs.elim (fun h => h ▸ rfl) fun hA => by rw [eraseSessionsFg_of_absent s0 _ (fun s h => (hA s h).1),
                                            eraseSessionsFg_of_absent s1 _ (fun s h => (hA s h).2)]
  have hEraseB : eraseSpkBundlesFg S b0 hst.base.spkBundles = eraseSpkBundlesFg S b1 hst.base.spkBundles :=
    hb.elim (fun h => h ▸ rfl) fun hA => by rw [eraseSpkBundlesFg_of_absent b0 _ (fun kb h => (hA kb h).1),
                                            eraseSpkBundlesFg_of_absent b1 _ (fun kb h => (hA kb h).2)]
  exact ⟨by rw [hBase]; unfold eraseStateFg; simp only [Bool.false_eq_true, ↓reduceIte, hEraseS, hEraseB],
    hAdv, hCache, hFgLen, hAdvLen, hVEc,
    hb.elim (fun h => h ▸ hSpkV) fun hA => spkTargetIsV_of_absent b1 _ hst (fun kb h => (hA kb h).2),
    hPrin,
    fun kb hMem => ⟨(hSpk kb hMem).1, (hSpk kb hMem).2.1, fun hEq =>
      hb.elim (fun h => (hSpk kb hMem).2.2 (h ▸ hEq)) fun hA => absurd (beq_iff_eq.mp hEq) (hA kb hMem).2⟩,
    hOpk,
    fun s hMem => ⟨(hSess s hMem).1, (hSess s hMem).2.1, fun hEq =>
      hs.elim (fun h => (hSess s hMem).2.2 (h ▸ hEq)) fun hA => absurd (beq_iff_eq.mp hEq) (hA s hMem).2⟩⟩

private theorem prinSlotAtOrd_eq_ite {S : Setup} (st : KeyIndState S) (pOrd : Nat) :
    (if pOrd < st.principals.length then prinSlotAtOrd S st pOrd else S.N_id) = prinSlotAtOrd S st pOrd := by
  split_ifs with h <;> [rfl; exact (prinSlotAtOrd_of_ge st pOrd (Nat.le_of_not_lt h)).symm]

private theorem sessSlotAtOrd_eq_ite {S : Setup} (st : KeyIndState S) (sOrd : Nat) :
    (if sOrd < st.sessions.length then sessSlotAtOrd S st sOrd else S.N_send_tot) = sessSlotAtOrd S st sOrd := by
  split_ifs with h <;> [rfl; exact (sessSlotAtOrd_of_ge st sOrd (Nat.le_of_not_lt h)).symm]

private def stepPrinSlot {S : Setup} (pOrd : Nat) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) : Nat :=
  if pOrd < hst.base.principals.length then prinSlotAtOrd S hst.base pOrd
  else match q with
    | .initPrin u => if !hst.base.principals.any (fun (idx, _) => idx == u.val) &&
        (hst.base.principals.length == pOrd) then u.val else S.N_id
    | _ => S.N_id

private def stepSpkSlot {S : Setup} (spkOrd : Nat) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) : Nat :=
  if spkOrd < hst.base.spkBundles.length then spkSlotAtOrd S hst.base spkOrd
  else match q with
    | .genSPK u j => if !hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) &&
        (hst.base.spkBundles.length == spkOrd) then spkBundleFlatIdx S u j else S.N_spk_tot
    | _ => S.N_spk_tot

private def stepSessSlot {S : Setup} (sOrd : Nat) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) : Nat :=
  if sOrd < hst.base.sessions.length then sessSlotAtOrd S hst.base sOrd
  else match q with
    | .initiateOPK u i _ => if !hst.base.sessions.any (fun e => e.sid == .sendOPK u i) &&
        (hst.base.sessions.length == sOrd) then initSessionSlotIdx (.sendOPK u i) else S.N_send_tot
    | .initiateNoOPK u i _ => if !hst.base.sessions.any (fun e => e.sid == .sendNoOPK u i) &&
        (hst.base.sessions.length == sOrd) then initSessionSlotIdx (.sendNoOPK u i) else S.N_send_tot
    | _ => S.N_send_tot

private theorem stepPrinSlot_retarget_pre {S : Setup} (pOrd spkOrd : Nat) (V : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hOrd : ValidOrdInv spkOrd V hst) :
    prinSlotAtOrd S hst.base pOrd = stepPrinSlot pOrd q hst ∨
      ((∀ kv ∈ hst.base.principals, kv.1 ≠ prinSlotAtOrd S hst.base pOrd ∧ kv.1 ≠ stepPrinSlot pOrd q hst) ∧
       (∀ kb ∈ hst.base.spkBundles, kb.1.1 ≠ prinSlotAtOrd S hst.base pOrd)) := by
  by_cases hLt : pOrd < hst.base.principals.length
  · exact Or.inl (by simp [stepPrinSlot, hLt])
  · right
    have hCur := prinSlotAtOrd_of_ge hst.base pOrd (Nat.le_of_not_lt hLt)
    refine ⟨fun kv hMem => ⟨hCur ▸ Nat.ne_of_lt (hOrd.1 kv hMem), ?_⟩,
      fun kb hMem => hCur ▸ Nat.ne_of_lt (hOrd.2.1 kb hMem).1⟩
    unfold stepPrinSlot
    simp only [hLt, ↓reduceIte]
    cases q with
    | initPrin u =>
      dsimp only
      cases hAny : hst.base.principals.any (fun x => x.1 == u.val)
      · simp only [Bool.not_false, Bool.true_and]
        split_ifs
        · exact fun hEq =>
            Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr ⟨kv, hMem, beq_iff_eq.mpr hEq⟩))
        · exact Nat.ne_of_lt (hOrd.1 kv hMem)
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Nat.ne_of_lt (hOrd.1 kv hMem)
    | _ => exact Nat.ne_of_lt (hOrd.1 kv hMem)

private theorem stepSpkSlot_retarget_pre {S : Setup} (spkOrd : Nat) (V : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hOrd : ValidOrdInv spkOrd V hst) :
    spkSlotAtOrd S hst.base spkOrd = stepSpkSlot spkOrd q hst ∨
      (∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ spkSlotAtOrd S hst.base spkOrd ∧
        spkBundleFlatIdxVal S kb.1 ≠ stepSpkSlot spkOrd q hst) := by
  by_cases hLt : spkOrd < hst.base.spkBundles.length
  · exact Or.inl (by simp [stepSpkSlot, hLt])
  · right
    have hCur := spkSlotAtOrd_of_ge hst.base spkOrd (Nat.le_of_not_lt hLt)
    intro kb hMem
    have hKbLt := spkBundleFlatIdxVal_lt_of_bounds (hOrd.2.1 kb hMem)
    refine ⟨hCur ▸ Nat.ne_of_lt hKbLt, ?_⟩
    unfold stepSpkSlot
    simp only [hLt, ↓reduceIte]
    cases q with
    | genSPK u j =>
      dsimp only
      cases hAny : hst.base.spkBundles.any (fun x => x.1 == (u.val, j.val))
      · simp only [Bool.not_false, Bool.true_and]
        split_ifs
        · intro hEq
          have hkB := hOrd.2.1 kb hMem
          have hInj := spkBundleFlatIdx_inj S ⟨kb.1.1, hkB.1⟩ u ⟨kb.1.2, hkB.2⟩ j hEq
          exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
            ⟨kb, hMem, beq_iff_eq.mpr (Prod.ext (congrArg Fin.val hInj.1) (congrArg Fin.val hInj.2))⟩))
        · exact Nat.ne_of_lt hKbLt
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Nat.ne_of_lt hKbLt
    | _ => exact Nat.ne_of_lt hKbLt

private theorem stepSessSlot_retarget_pre {S : Setup} (sOrd spkOrd : Nat) (V : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hOrd : ValidOrdInv spkOrd V hst) :
    sessSlotAtOrd S hst.base sOrd = stepSessSlot sOrd q hst ∨
      (∀ s ∈ hst.base.sessions, initSessionSlotIdx s.sid ≠ sessSlotAtOrd S hst.base sOrd ∧
        initSessionSlotIdx s.sid ≠ stepSessSlot sOrd q hst) := by
  by_cases hLt : sOrd < hst.base.sessions.length
  · exact Or.inl (by simp [stepSessSlot, hLt])
  · right
    have hCur := sessSlotAtOrd_of_ge hst.base sOrd (Nat.le_of_not_lt hLt)
    intro s hMem
    have hsLt := hOrd.2.2.1 s hMem
    refine ⟨hCur ▸ Nat.ne_of_lt hsLt, ?_⟩
    unfold stepSessSlot
    simp only [hLt, ↓reduceIte]
    have hInitBranch : ∀ (sid : SessionId S), IsSendSessionId S sid →
        initSessionSlotIdx s.sid ≠
          (if !hst.base.sessions.any (fun e => e.sid == sid) && (hst.base.sessions.length == sOrd)
           then initSessionSlotIdx sid else S.N_send_tot) := fun sid hSend => by
      cases hAny : hst.base.sessions.any (fun e => e.sid == sid)
      · simp only [Bool.not_false, Bool.true_and]
        split_ifs
        · exact fun hEq => Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
            ⟨s, hMem, beq_iff_eq.mpr (initSessionSlotIdx_inj_of_lt hEq
                (initSessionSlotIdx_lt_of_isSendSessionId sid hSend))⟩))
        · exact Nat.ne_of_lt hsLt
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Nat.ne_of_lt hsLt
    cases q with
    | initiateOPK u i _ => exact hInitBranch (.sendOPK u i) trivial
    | initiateNoOPK u i _ => exact hInitBranch (.sendNoOPK u i) trivial
    | _ => exact Nat.ne_of_lt hsLt

private theorem active_isTargetSpk_eq {S : Setup} (spkOrd : Nat) (V : Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hst : KeyIndFgCutoffState S)
    (hOrd : ValidOrdInv spkOrd V hst)
    (hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) :
    (hst.base.spkBundles.length == spkOrd) =
      (spkBundleFlatIdx S u j == stepSpkSlot spkOrd (.genSPK u j) hst) := by
  unfold stepSpkSlot
  simp only [hAny, Bool.not_false, Bool.true_and]
  by_cases hLt : spkOrd < hst.base.spkBundles.length
  · simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
    have hFired := hasFiredSpk_of_spkOrd_lt spkOrd hst hOrd.2.1 hLt
    exact (Bool.eq_false_iff.mpr fun hE =>
        Bool.false_ne_true (hAny.symm.trans (spkBundles_any_of_hasFiredSpk S _ hst hFired u j hE))).symm
  · simp only [hLt, ↓reduceIte]
    cases (hst.base.spkBundles.length == spkOrd)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (spkSlotFlatIdx_lt S u.isLt j.isLt))).symm
    · simp

private theorem active_isTargetPrin_eq {S : Setup} (pOrd : Nat) (u : Fin S.N_id)
    (hst : KeyIndFgCutoffState S) (hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) = false) :
    (hst.base.principals.length == pOrd) = (u.val == stepPrinSlot pOrd (.initPrin u) hst) := by
  unfold stepPrinSlot
  simp only [hAny, Bool.not_false, Bool.true_and]
  by_cases hLt : pOrd < hst.base.principals.length
  · simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
    obtain ⟨⟨idx0, e0⟩, hMem0, hEq0⟩ := ordLookup_mem_of_lt (proj := Prod.fst) (dflt := S.N_id) hLt
    exact (Bool.eq_false_iff.mpr fun hE => Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
      ⟨(idx0, e0), hMem0,
          beq_iff_eq.mpr ((by rw [prinSlotAtOrd_eq, hEq0] : prinSlotAtOrd S hst.base pOrd = idx0).symm.trans (beq_iff_eq.mp hE).symm)⟩))).symm
  · simp only [hLt, ↓reduceIte]
    cases (hst.base.principals.length == pOrd)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (beq_eq_false_iff_ne.mpr (Nat.ne_of_lt u.isLt)).symm
    · simp

private theorem active_isTargetEph_eq {S : Setup} (sOrd spkOrd : Nat) (V : Bytes)
    (sid : SessionId S) (hSend : IsSendSessionId S sid) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hOrd : ValidOrdInv spkOrd V hst)
    (hAny : hst.base.sessions.any (fun e => e.sid == sid) = false)
    (hStep : stepSessSlot sOrd q hst =
      if sOrd < hst.base.sessions.length then sessSlotAtOrd S hst.base sOrd
      else if !hst.base.sessions.any (fun e => e.sid == sid) && (hst.base.sessions.length == sOrd)
      then initSessionSlotIdx sid else S.N_send_tot) :
    (hst.base.sessions.length == sOrd) = (initSessionSlotIdx sid == stepSessSlot sOrd q hst) := by
  rw [hStep]
  simp only [hAny, Bool.not_false, Bool.true_and]
  by_cases hLt : sOrd < hst.base.sessions.length
  · simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
    obtain ⟨s0, hs0Mem, hs0Eq⟩ :=
      ordLookup_mem_of_lt (proj := fun s : KeyIndInitiatorEntry S =>
          initSessionSlotIdx s.sid) (dflt := S.N_send_tot) hLt
    exact (Bool.eq_false_iff.mpr fun hE => Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
      ⟨s0, hs0Mem, beq_iff_eq.mpr (initSessionSlotIdx_inj_of_lt
        ((beq_iff_eq.mp hE).trans (by rw [sessSlotAtOrd_eq, hs0Eq])) (hOrd.2.2.1 s0 hs0Mem)).symm⟩))).symm
  · simp only [hLt, ↓reduceIte]
    cases (hst.base.sessions.length == sOrd)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId sid hSend))).symm
    · simp

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_run_eq {S : Setup} (useDh1 : Bool)
    (tOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst) :
    (pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst =
      (pqxdhKeyIndFgPreImpl1Key useDh1
        (if useDh1 then stepPrinSlot tOrd q hst else stepSessSlot tOrd q hst)
        (stepSpkSlot spkOrd q hst) (some uSk) (some vSk) S P q).run hst := by
  have hCases : (∃ u, q = .initPrin u) ∨ (∃ u j, q = .genSPK u j) ∨
      (∃ u i b, q = .initiateOPK u i b) ∨ (∃ u i b, q = .initiateNoOPK u i b) ∨
      ((∀ u, q ≠ .initPrin u) ∧ (∀ u j, q ≠ .genSPK u j) ∧
       (∀ u i b, q ≠ .initiateOPK u i b) ∧ (∀ u i b, q ≠ .initiateNoOPK u i b)) := by
    cases q with
    | initPrin u => exact Or.inl ⟨u, rfl⟩
    | genSPK u j => exact Or.inr (Or.inl ⟨u, j, rfl⟩)
    | initiateOPK u i b => exact Or.inr (Or.inr (Or.inl ⟨u, i, b, rfl⟩))
    | initiateNoOPK u i b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, i, b, rfl⟩)))
    | _ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)))
  rcases hCases with ⟨u, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, i, bundle, rfl⟩ | ⟨u, i, bundle, rfl⟩ |
    ⟨hNeInit, hNeSpk, hNoOpk, hNoNoOpk⟩
  · cases useDh1
    · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key
      simp only [StateT_run_mk, fgPreInitPrin1Key_false_eq]
    · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key liftFgBase fgPreInitPrin1Key
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
      cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
      · have h1 : (u.val == curPrinSlot tOrd (.initPrin u) hst) = (hst.base.principals.length == tOrd) := by
          unfold curPrinSlot; cases (hst.base.principals.length == tOrd) <;> simp [Nat.ne_of_lt u.isLt]
        simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetPrin_eq tOrd u hst hAny]
      · simp
  · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl liftFgBase fgPreGenSPK
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · have h1 : (spkBundleFlatIdx S u j == curSpkSlot spkOrd (.genSPK u j) hst) =
        (hst.base.spkBundles.length == spkOrd) := by
        have hNe : spkBundleFlatIdx S u j ≠ S.N_spk_tot := Nat.ne_of_lt (spkSlotFlatIdx_lt S u.isLt j.isLt)
        unfold curSpkSlot; cases (hst.base.spkBundles.length == spkOrd) <;> simp [hNe]
      simp only [Bool.false_eq_true, ↓reduceIte, h1,
          active_isTargetSpk_eq spkOrd (P.x25519Base vSk) u j hst hOrd hAny]
    · simp
  · cases useDh1
    · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl liftFgBase fgPreInitiate
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte]
      cases bundle.opkB?.isNone
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        cases hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i)
        · have h1 : (initSessionSlotIdx (.sendOPK u i) == curSessSlot tOrd (.initiateOPK u i bundle) hst) =
              (hst.base.sessions.length == tOrd) := by
            unfold curSessSlot
            cases (hst.base.sessions.length == tOrd) <;> simp [Nat.ne_of_lt
                (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)]
          simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetEph_eq tOrd spkOrd (P.x25519Base vSk)
            (.sendOPK u i) trivial (.initiateOPK u i bundle) hst hOrd hAny rfl]
        · simp
      · simp
    · rfl
  · cases useDh1
    · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl liftFgBase fgPreInitiate
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte]
      cases bundle.opkB?.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        cases hAny : hst.base.sessions.any (fun e => e.sid == .sendNoOPK u i)
        · have h1 : (initSessionSlotIdx (.sendNoOPK u i) == curSessSlot tOrd (.initiateNoOPK u i bundle) hst) =
              (hst.base.sessions.length == tOrd) := by
            unfold curSessSlot
            cases (hst.base.sessions.length == tOrd) <;> simp [Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i)]
          simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetEph_eq tOrd spkOrd (P.x25519Base vSk)
            (.sendNoOPK u i) trivial (.initiateNoOPK u i bundle) hst hOrd hAny rfl]
        · simp
      · simp
    · rfl
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk]
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q hNeInit,
        pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q hNeInit]
    cases q with
    | initPrin u => exact absurd rfl (hNeInit u)
    | genSPK u j => exact absurd rfl (hNeSpk u j)
    | initiateOPK u i b => exact absurd rfl (hNoOpk u i b)
    | initiateNoOPK u i b => exact absurd rfl (hNoNoOpk u i b)
    | _ => rfl

private def nextActiveState (prinFlag : Bool) (pOrd : Nat) {S : Setup} (q : KeyIndQuery S)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) : FgKeyInd1KeyActiveSimState S :=
  match q with
  | .initPrin u =>
    let tp' := if (!stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val)) && prinFlag &&
        (stA.st1.sim.base.principals.length == pOrd) then some u.val else stA.resolvedPrin?
    { stA with st1 := st1', resolvedPrin? := tp' }
  | .initiateOPK _ _ _ =>
    let cnt' := if st1'.sim.base.sessions.length != stA.st1.sim.base.sessions.length
      then stA.sendOpkCnt + 1 else stA.sendOpkCnt
    { stA with st1 := st1', sendOpkCnt := cnt' }
  | _ => { stA with st1 := st1' }

private theorem nextActiveState_st1 (prinFlag : Bool) (pOrd : Nat) {S : Setup}
    (q : KeyIndQuery S) (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) :
    (nextActiveState prinFlag pOrd q stA st1').st1 = st1' := by cases q <;> rfl

private theorem nextActiveState_false_resolvedPrin {S : Setup} (sOrd : Nat) (q : KeyIndQuery S)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) :
    (nextActiveState false sOrd q stA st1').resolvedPrin? = stA.resolvedPrin? := by
  cases q <;> simp [nextActiveState]

private theorem any_fst_eq_of_map_fst_eq {α β₁ β₂ : Type*} [BEq α] (a : α)
    {l1 : List (α × β₁)} {l2 : List (α × β₂)} (h : l1.map Prod.fst = l2.map Prod.fst) :
    l1.any (fun (k, _) => k == a) = l2.any (fun (k, _) => k == a) := by
  simpa only [List.any_map, Function.comp_def] using congrArg (fun L => L.any (· == a)) h

private theorem any_sid_eq_of_map_sid_eq {S : Setup} (sid : SessionId S)
    {l1 l2 : List (KeyIndInitiatorEntry S)} (h : l1.map KeyIndInitiatorEntry.sid =
        l2.map KeyIndInitiatorEntry.sid) :
    l1.any (fun e => e.sid == sid) = l2.any (fun e => e.sid == sid) := by
  simpa only [List.any_map, Function.comp_def] using congrArg (fun L => L.any (· == sid)) h

private theorem stepPrinSlot_eq_post {S : Setup} (pOrd spkOrd : Nat) (uSk vSk : Bytes)
    (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S)
    (hPrinKeys : stA.st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst)
    (hRes : stA.resolvedPrin? =
        (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none))
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    stepPrinSlot pOrd q hst = prinSlotAtOrd S x.2.base pOrd ∧
      (nextActiveState true pOrd q stA st1').resolvedPrin? =
        (if pOrd < x.2.base.principals.length then some (prinSlotAtOrd S x.2.base pOrd) else none) := by
  have hPrinLen : stA.st1.sim.base.principals.length = hst.base.principals.length := by
    simpa using congrArg List.length hPrinKeys
  have hInitOrNe : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
    cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr (fun _ h => by cases h)
  rcases hInitOrNe with ⟨u, rfl⟩ | hNeInit
  · have hAnyEq := any_fst_eq_of_map_fst_eq u.val hPrinKeys
    dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim true _ (some uSk) P u hst x hx with hB | ⟨hAny, _, _, hB⟩
    · have hPEq : x.2.base.principals = hst.base.principals := by rw [hB]
      have hAnyT : hst.base.principals.any (fun (idx, _) => idx == u.val) = true := by
        cases hA : hst.base.principals.any (fun (idx, _) => idx == u.val)
        · unfold fgPreInitPrin1Key at hx
          rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hA, Bool.false_eq_true, ↓reduceIte,
            StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc,
            MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hb
          rcases hb with ⟨_, _, hEq⟩
          have hLen := congrArg (fun st => st.principals.length) ((Prod.mk.inj hEq).2.symm.trans hB)
          simp at hLen
        · rfl
      unfold stepPrinSlot nextActiveState
      dsimp only
      rw [hAnyEq, hAnyT, hRes]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [prinSlotAtOrd_eq_ite, hPEq]
      exact ⟨by unfold prinSlotAtOrd; rw [hPEq], by unfold prinSlotAtOrd; rw [hPEq]⟩
    · have hLen' : x.2.base.principals.length = hst.base.principals.length + 1 := by
        rw [hB]
        rfl
      obtain ⟨eP, hConsP⟩ : ∃ eP, x.2.base.principals = (u.val, eP) :: hst.base.principals := ⟨_, by rw [hB]⟩
      unfold stepPrinSlot nextActiveState
      dsimp only
      rw [hAnyEq, hAny, hPrinLen, hRes]
      rcases lt_trichotomy pOrd hst.base.principals.length with hLt | rfl | hGt
      · simp [hLt, Nat.lt_succ_of_lt hLt, hLen', beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt),
          prinSlotAtOrd_cons_of_lt hConsP hLt]
      · have hOrdEq : prinSlotAtOrd S x.2.base hst.base.principals.length = u.val := by
          rw [prinSlotAtOrd_eq, hB]
          exact ordLookup_cons_eq _ _ _ _
        simp [hLen', hOrdEq]
      · simp [Nat.not_lt.mpr (Nat.le_of_lt hGt), hLen', Nat.not_lt.mpr hGt,
          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hGt), prinSlotAtOrd_of_ge x.2.base pOrd (by omega)]
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin true _ _ _ _ P q hNeInit] at hx
    have hStepEq : stepPrinSlot pOrd q hst = prinSlotAtOrd S hst.base pOrd := by
      unfold stepPrinSlot
      cases q with | initPrin u => exact absurd rfl (hNeInit u) | _ => exact prinSlotAtOrd_eq_ite hst.base pOrd
    have hResNext : (nextActiveState true pOrd q stA st1').resolvedPrin? = stA.resolvedPrin? := by
      cases q with | initPrin u => exact absurd rfl (hNeInit u) | _ => rfl
    have hPost : prinSlotAtOrd S x.2.base pOrd = prinSlotAtOrd S hst.base pOrd ∧
        x.2.base.principals.length = hst.base.principals.length :=
      mem_support_pqxdhKeyIndFgPreImpl_elim true _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst x hx
        (fun hP _ _ _ => ⟨by unfold prinSlotAtOrd; rw [hP], congrArg List.length hP⟩)
        (fun u _ hq _ _ => absurd hq (hNeInit u))
        (fun _ _ _ _ _ hB =>
            ⟨by rw [prinSlotAtOrd_eq, prinSlotAtOrd_eq, hB]; exact ordLookup_map_eq (fun ⟨_, _⟩ => by dsimp; split_ifs <;> rfl) _ _, by rw [hB]; simp⟩)
        (fun _ _ _ _ _ _ _ hB => ⟨by unfold prinSlotAtOrd; rw [hB], by rw [hB]⟩)
        (fun _ _ _ _ _ _ _ hB => ⟨by unfold prinSlotAtOrd; rw [hB], by rw [hB]⟩)
        (fun _ _ _ hB => ⟨by unfold prinSlotAtOrd; rw [hB], by rw [hB]⟩)
        (fun _ _ _ hP _ _ _ => ⟨by unfold prinSlotAtOrd; rw [hP], congrArg List.length hP⟩)
        (fun _ _ _ _ _ hP _ _ _ => ⟨by unfold prinSlotAtOrd; rw [hP], congrArg List.length hP⟩)
        (fun _ _ hB => ⟨by unfold prinSlotAtOrd; rw [hB], by rw [hB]⟩)
    rw [hStepEq, hResNext, hRes, hPost.1, hPost.2]
    exact ⟨rfl, rfl⟩

private theorem stepSpkSlot_retarget_post {S : Setup} (useDh1 : Bool) (tOrd spkOrd : Nat)
    (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    stepSpkSlot spkOrd q hst = spkSlotAtOrd S x.2.base spkOrd ∨
      (∀ kb ∈ x.2.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ stepSpkSlot spkOrd q hst ∧
        spkBundleFlatIdxVal S kb.1 ≠ spkSlotAtOrd S x.2.base spkOrd) := by
  by_cases hLt : spkOrd < hst.base.spkBundles.length
  · left
    unfold stepSpkSlot
    simp only [hLt, ↓reduceIte]
    exact (pqxdhKeyIndFgPreImpl1KeyOrd_spkSlotAtOrd_eq_of_lt useDh1 tOrd spkOrd uSk vSk P q hst hLt x hx).symm
  · have hCases : (∃ u, q = .initPrin u) ∨ (∃ u j, q = .genSPK u j) ∨
        ((∀ u, q ≠ .initPrin u) ∧ (∀ u j, q ≠ .genSPK u j)) := by
      cases q with
      | initPrin u => exact Or.inl ⟨u, rfl⟩
      | genSPK u j => exact Or.inr (Or.inl ⟨u, j, rfl⟩)
      | _ => exact Or.inr (Or.inr ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩)
    rcases hCases with ⟨u, rfl⟩ | ⟨u, j, rfl⟩ | ⟨hNeInit, hNeSpk⟩
    · left
      unfold stepSpkSlot
      simp only [hLt, ↓reduceIte]
      dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
      rcases fgPreInitPrin1Key_elim useDh1 _ (some uSk) P u hst x hx with hB | ⟨_, _, _, hB⟩ <;>
        exact (spkSlotAtOrd_of_ge x.2.base spkOrd (by simp [hB]; omega)).symm
    · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl fgPreGenSPK at hx
      rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
      have hUnchCase (hSEq : x.2.base.spkBundles = hst.base.spkBundles) :
          stepSpkSlot spkOrd (.genSPK u j) hst = spkSlotAtOrd S x.2.base spkOrd ∨
            (∀ kb ∈ x.2.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ stepSpkSlot spkOrd (.genSPK u j) hst ∧
              spkBundleFlatIdxVal S kb.1 ≠ spkSlotAtOrd S x.2.base spkOrd) := by
        have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
          unfold spkSlotAtOrd
          rw [hSEq]
        rcases stepSpkSlot_retarget_pre spkOrd (P.x25519Base vSk) (.genSPK u j) hst hOrd with hE | hAbs
        · exact Or.inl (hE.symm.trans hOrdEq.symm)
        · exact Or.inr fun kb hMem => by rw [hSEq] at hMem; rw [hOrdEq]; exact ⟨(hAbs kb hMem).2, (hAbs kb hMem).1⟩
      revert hb
      cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
            intro hEq
            exact hUnchCase (by rw [(Prod.mk.inj hEq).2])
        | some p0 =>
          rcases p0 with ⟨_, _⟩
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
            bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
          rintro ⟨_, _, _, _, _, _, _, _, hEq⟩
          have hB := (Prod.mk.inj hEq).2
          left
          unfold stepSpkSlot
          simp only [hLt, ↓reduceIte, hAny, Bool.not_false, Bool.true_and]
          by_cases hEqLen : hst.base.spkBundles.length = spkOrd
          · simp only [beq_iff_eq.mpr hEqLen, ↓reduceIte]
            rw [spkSlotAtOrd_eq, hB, ← hEqLen]
            dsimp only
            rw [ordLookup_cons_eq]
            rfl
          · simp only [beq_eq_false_iff_ne.mpr hEqLen, Bool.false_eq_true, ↓reduceIte]
            exact (spkSlotAtOrd_of_ge x.2.base spkOrd (by rw [hB]; dsimp; omega)).symm
      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
        intro hEq
        exact hUnchCase (by rw [(Prod.mk.inj hEq).2])
    · left
      dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
      rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q hNeInit] at hx
      have hStep : stepSpkSlot spkOrd q hst = S.N_spk_tot := by
        unfold stepSpkSlot
        rw [ite_eq_right_iff.mpr (fun h => absurd h hLt)]
        cases q with | genSPK u j => exact absurd rfl (hNeSpk u j) | _ => rfl
      have hLenEq : x.2.base.spkBundles.length = hst.base.spkBundles.length :=
        mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst x hx
          (fun _ hS _ _ => congrArg List.length hS) (fun u _ hq _ _ => absurd hq (hNeInit u))
          (fun _ _ _ _ _ hB => by rw [hB]) (fun u j _ hq _ _ _ _ => absurd hq (hNeSpk u j))
          (fun _ _ _ _ _ _ _ hB => by rw [hB]) (fun _ _ _ hB => by rw [hB])
          (fun _ _ _ _ hS _ _ => congrArg List.length hS) (fun _ _ _ _ _ _ hS _ _ => congrArg List.length hS)
          (fun _ _ hB => by rw [hB]; exact List.length_map _)
      rw [hStep]
      exact (spkSlotAtOrd_of_ge x.2.base spkOrd (by omega)).symm

private theorem stepSessSlot_retarget_post {S : Setup} (sOrd spkOrd : Nat)
    (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    stepSessSlot sOrd q hst = sessSlotAtOrd S x.2.base sOrd ∨
      (∀ s ∈ x.2.base.sessions, initSessionSlotIdx s.sid ≠ stepSessSlot sOrd q hst ∧
        initSessionSlotIdx s.sid ≠ sessSlotAtOrd S x.2.base sOrd) := by
  have hUnchCase (hSEq : x.2.base.sessions = hst.base.sessions) :
      stepSessSlot sOrd q hst = sessSlotAtOrd S x.2.base sOrd ∨
        (∀ s ∈ x.2.base.sessions, initSessionSlotIdx s.sid ≠ stepSessSlot sOrd q hst ∧
          initSessionSlotIdx s.sid ≠ sessSlotAtOrd S x.2.base sOrd) := by
    have hOrdEq : sessSlotAtOrd S x.2.base sOrd = sessSlotAtOrd S hst.base sOrd := by
      unfold sessSlotAtOrd
      rw [hSEq]
    rcases stepSessSlot_retarget_pre sOrd spkOrd (P.x25519Base vSk) q hst hOrd with hE | hAbs
    · exact Or.inl (hE.symm.trans hOrdEq.symm)
    · exact Or.inr fun s hMem => by rw [hSEq] at hMem; rw [hOrdEq]; exact ⟨(hAbs s hMem).2, (hAbs s hMem).1⟩
  have hInitHelper : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput),
      stepSessSlot sOrd q hst = (if sOrd < hst.base.sessions.length then sessSlotAtOrd S hst.base sOrd
        else if !hst.base.sessions.any (fun e => e.sid == sid) && (hst.base.sessions.length == sOrd)
        then initSessionSlotIdx sid else S.N_send_tot) →
      (x.1, x.2.base) ∈ support ((fgPreInitiate false (curSessSlot sOrd q hst) (some uSk) S P sid u bundle).run
          hst.base) →
      stepSessSlot sOrd q hst = sessSlotAtOrd S x.2.base sOrd ∨
        (∀ s ∈ x.2.base.sessions, initSessionSlotIdx s.sid ≠ stepSessSlot sOrd q hst ∧
          initSessionSlotIdx s.sid ≠ sessSlotAtOrd S x.2.base sOrd) := fun sid u bundle hStep hb => by
    rcases fgPreInitiate_elim_sid false _ (some uSk) P sid u bundle hst.base (x.1, x.2.base) hb with
      hEq | ⟨sEntry, _, hSid, hAnyF, hEq⟩
    · dsimp only at hEq
      exact hUnchCase (by rw [hEq])
    · dsimp only at hEq; have hCons : x.2.base.sessions = sEntry :: hst.base.sessions := by rw [hEq]
      left
      rw [hStep]
      simp only [hAnyF, Bool.not_false, Bool.true_and]
      rcases lt_trichotomy sOrd hst.base.sessions.length with hLt | rfl | hGt
      · simp only [hLt, ↓reduceIte]
        exact (sessSlotAtOrd_cons_of_lt hCons hLt).symm
      · simp only [Nat.lt_irrefl, beq_self_eq_true, ↓reduceIte, ← hSid]
        rw [sessSlotAtOrd_eq, hCons]
        exact (ordLookup_cons_eq (fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid) S.N_send_tot sEntry
            hst.base.sessions).symm
      · simp only [Nat.not_lt.mpr (Nat.le_of_lt hGt), beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hGt),
          Bool.false_eq_true, ↓reduceIte]
        exact (sessSlotAtOrd_of_ge x.2.base sOrd (by rw [hCons]; dsimp; omega)).symm
  have hCases : (∃ u, q = .initPrin u) ∨ (∃ u i b, q = .initiateOPK u i b) ∨
      (∃ u i b, q = .initiateNoOPK u i b) ∨
      ((∀ u, q ≠ .initPrin u) ∧ (∀ u i b, q ≠ .initiateOPK u i b) ∧ (∀ u i b, q ≠ .initiateNoOPK u i b)) := by
    cases q with
    | initPrin u => exact Or.inl ⟨u, rfl⟩
    | initiateOPK u i b => exact Or.inr (Or.inl ⟨u, i, b, rfl⟩)
    | initiateNoOPK u i b => exact Or.inr (Or.inr (Or.inl ⟨u, i, b, rfl⟩))
    | _ => exact Or.inr (Or.inr (Or.inr
        ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩))
  rcases hCases with ⟨u, rfl⟩ | ⟨u, i, bundle, rfl⟩ | ⟨u, i, bundle, rfl⟩ | ⟨hNeInit, hNoOpk, hNoNoOpk⟩
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim false _ (some uSk) P u hst x hx with hB | ⟨_, _, _,
        hB⟩ <;> exact hUnchCase (by rw [hB])
  · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hInitHelper (.sendOPK u i) u bundle rfl
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro h
      exact hUnchCase (by rw [(Prod.mk.inj h).2])
  · unfold pqxdhKeyIndFgPreImpl1KeyOrd pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hInitHelper (.sendNoOPK u i) u bundle rfl
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro h
      exact hUnchCase (by rw [(Prod.mk.inj h).2])
  · dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin false _ _ _ _ P q hNeInit] at hx
    have hSessLen := pqxdhKeyIndFgPreImpl_sessions_len_of_ne_init false _ (curSpkSlot spkOrd q hst)
      (some uSk) (some vSk) P q hNeInit hNoOpk hNoNoOpk hst x hx
    have hStepEq : stepSessSlot sOrd q hst = sessSlotAtOrd S hst.base sOrd := by
      unfold stepSessSlot
      cases q with
      | initiateOPK u i b => exact absurd rfl (hNoOpk u i b)
      | initiateNoOPK u i b => exact absurd rfl (hNoNoOpk u i b)
      | _ => exact sessSlotAtOrd_eq_ite hst.base sOrd
    have hOrdEq : sessSlotAtOrd S x.2.base sOrd = sessSlotAtOrd S hst.base sOrd :=
      mem_support_pqxdhKeyIndFgPreImpl_elim false _ (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P q hst x hx
        (fun _ _ _ hSe => by unfold sessSlotAtOrd; rw [hSe]) (fun u _ hq _ _ => absurd hq (hNeInit u))
        (fun _ _ _ _ _ hB =>
            by unfold sessSlotAtOrd; rw [hB]) (fun _ _ _ _ _ _ _ hB => by unfold sessSlotAtOrd; rw [hB])
        (fun _ _ _ _ _ _ _ hB =>
            by unfold sessSlotAtOrd; rw [hB]) (fun s _ _ hB => by rw [hB] at hSessLen; simp at hSessLen)
        (fun _ _ _ _ _ hSe _ => by unfold sessSlotAtOrd; rw [hSe])
        (fun f hfSid _ _ _ _ _ _ hSe => by
          rw [sessSlotAtOrd_eq, sessSlotAtOrd_eq, hSe]
          exact ordLookup_map_eq (proj := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid)
            (fun s => congrArg initSessionSlotIdx (hfSid s)) _ _)
        (fun _ _ hB => by unfold sessSlotAtOrd; rw [hB])
    exact Or.inl (hStepEq.trans hOrdEq.symm)

private theorem fgSimInvDh1_1Key_maps {S : Setup} {b : QueryBudget} {P : Primitives}
    {R : FgSlotReps P} {uIdx bIdx : Nat} {uSk vSk : Bytes} {rem : Nat}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh1_1Key S b P R uIdx bIdx uSk vSk rem hst st) :
    st.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst ∧
    st.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst := by
  rcases hInv with ⟨stGhost, hSim, ⟨hBase, _⟩, _, _⟩
  refine ⟨?_, ?_⟩
  · rw [hSim, clearTargetSecIKAsign_base_principals, hBase]
    simp [eraseStateFg, erasePrincipalsFg, erasePrincipalEntryFg, List.map_map, Function.comp_def]
  · rw [hSim, clearTargetSecIKAsign_base_spkBundles, hBase]
    simp [eraseStateFg, eraseSpkBundlesFg, eraseSpkBundleEntryFg, List.map_map, Function.comp_def]

private theorem fgSimInvDh3_1Key_maps {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {sIdx bIdx : Nat} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32} {rem : Nat}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh3_1Key S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst st) :
    st.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst ∧
    st.sim.base.sessions.map KeyIndInitiatorEntry.sid = hst.base.sessions.map KeyIndInitiatorEntry.sid := by
  rcases hInv with ⟨hBase, _⟩
  refine ⟨?_, ?_⟩
  · rw [hBase]
    simp [eraseStateFg, eraseSpkBundlesFg, eraseSpkBundleEntryFg, List.map_map, Function.comp_def]
  · rw [hBase]
    unfold eraseStateFg eraseSessionsFg eraseSessionEntryFg
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    exact List.map_congr_left fun s _ => by split_ifs <;> rfl

private theorem fgGenSpkActivePure_eq {S : Setup} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (tStep spkOrd maxLen : Nat)
    (U V V0 : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hst : KeyIndFgCutoffState S) (sim : FgKeyIndSimState S)
    (hOrd : ValidOrdInv spkOrd V0 hst)
    (hSpkKeys : sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst) :
    fgGenSpkActivePure P spkOrd V u j sim =
      fgKeyIndStepPure P ddh useDh1 tStep (stepSpkSlot spkOrd (.genSPK u j) hst) S maxLen U V (.genSPK u j) sim :=
          by
  have hAnyEq := any_fst_eq_of_map_fst_eq (u.val, j.val) hSpkKeys
  have hLenEq : sim.base.spkBundles.length = hst.base.spkBundles.length :=
      by simpa using congrArg List.length hSpkKeys
  unfold fgGenSpkActivePure fgKeyIndStepPure
  dsimp only
  cases hAny : sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sim.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rfl
    | some p0 =>
      rcases p0 with ⟨_, _⟩
      simp only [hLenEq, active_isTargetSpk_eq spkOrd V0 u j hst hOrd (hAnyEq.symm.trans hAny)]
  · simp

private theorem fgInitiateActivePure_to_stepPure {S : Setup} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (ord1 ephOrd tStep bStep maxLen : Nat)
    (U V : Bytes) (hasOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (q : KeyIndQuery S) (stA : FgKeyInd1KeyActiveSimState S)
    (hStepQ : fgKeyIndStepPure P ddh useDh1 tStep bStep S maxLen U V q stA.st1.sim =
      if (if hasOpk then bundle.opkB?.isNone else bundle.opkB?.isSome) then pure (.noneResp, stA.st1.sim)
      else Proofs.SignalPqxdh.Security.FgGapDh.fgRunInitiatePure P ddh useDh1 tStep S maxLen U sid u bundle
          stA.st1.sim)
    (hNextQ : ∀ sim', nextActiveState useDh1 ord1 q stA ⟨sim', stA.st1.sigBudget⟩ =
      ⟨⟨sim', stA.st1.sigBudget⟩, stA.resolvedPrin?,
        if hasOpk && (sim'.base.sessions.length != stA.st1.sim.base.sessions.length)
          then stA.sendOpkCnt + 1 else stA.sendOpkCnt⟩)
    (hEphEq : stA.st1.sim.base.sessions.any (fun e => e.sid == sid) = false →
      ((!useDh1) && (stA.st1.sim.base.sessions.length == ephOrd)) =
      ((!useDh1) && (initSessionSlotIdx sid == tStep))) :
    fgInitiateActivePure P ddh useDh1 false ephOrd S maxLen U hasOpk sid u bundle stA =
      (fgKeyIndStepPure P ddh useDh1 tStep bStep S maxLen U V q stA.st1.sim >>=
        fun p => pure (p.1, nextActiveState useDh1 ord1 q stA ⟨p.2, stA.st1.sigBudget⟩)) := by
  unfold fgInitiateActivePure
  rw [fgRunInitiateActivePure_eq_fgRunInitiatePure P ddh useDh1 false ephOrd tStep S maxLen U hasOpk sid u bundle
      stA.st1.sim stA.sendOpkCnt
    (fun _ hAny => by cases hasOpk <;> simpa using hEphEq hAny), hStepQ]
  split_ifs <;> simp [hNextQ]

private theorem bundleSignedMessages_length_le (k : Nat) (xs : List ((Nat × Nat) × SpkBundleEntry)) :
    (bundleSignedMessages k xs).length ≤ 2 * xs.length := by
  have h1 : ∀ l : List ((Nat × Nat) × SpkBundleEntry),
      (l.flatMap (fun (_, b) => [SignalPqxdh.encodeEC b.spkPk, SignalPqxdh.encodeKEM b.pqspkPk])).length = 2 *
          l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      simp [List.flatMap_cons, ih]
      omega
  unfold bundleSignedMessages
  rw [h1]
  exact Nat.mul_le_mul_left 2 (List.length_filter_le _ xs)

private theorem activeSigSlack_or_pos_of_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (R : FgSlotReps P) (uIdx bIdx : Nat) (uSk vSk : Bytes) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hInv : FgSimInvDh1_1Key S b P R uIdx bIdx uSk vSk (rem + 1) hst (toStaticSt1 b stA.st1))
    (hLen : hst.base.spkBundles.length + (rem + 1) ≤ b.q_total) :
    sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget := by
  rcases hInv with ⟨_, _, _, hBud, _⟩
  have := bundleSignedMessages_length_le uIdx hst.base.spkBundles
  simp only [toStaticSt1, sigBudgetSlack, activeSigBudget] at hBud ⊢
  omega

private theorem activeSigSlack_le_of_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (R : FgSlotReps P) (uIdx bIdx : Nat) (uSk vSk : Bytes) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (st1' : FgKeyInd1KeySimState S)
    (hInv : FgSimInvDh1_1Key S b P R uIdx bIdx uSk vSk rem hst st1')
    (hLen : hst.base.spkBundles.length + rem ≤ b.q_total) :
    sigBudgetSlack S b ≤ st1'.sigBudget := by
  rcases hInv with ⟨_, _, _, hBud, _⟩
  have := bundleSignedMessages_length_le uIdx hst.base.spkBundles
  simp only [sigBudgetSlack, activeSigBudget]
  omega

private theorem fgKeyInd1KeyActiveStepPure_dh1_eq {S : Setup} (b : QueryBudget)
    (P : Primitives) (uSk vSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (pOrd spkOrd maxLen : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hPrinKeys : stA.st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst)
    (hSpkKeys : stA.st1.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst)
    (hRes : stA.resolvedPrin? =
        (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none))
    (hBud : sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget) :
    let U := P.x25519Base uSk
    let V := P.x25519Base vSk
    fgKeyInd1KeyActiveStepPure (activeParamsDh1 b U V pOrd spkOrd) P uSk ddh S maxLen q stA =
      (fgKeyInd1KeyStepPure P uSk ddh true (stepPrinSlot pOrd q hst) (stepSpkSlot spkOrd q hst)
          S maxLen U V q (toStaticSt1 b stA.st1) >>=
        fun p => pure (p.1, nextActiveState true pOrd q stA (fromStaticSt1 b p.2))) := by
  intro U V
  cases q with
  | initPrin u =>
    have hAnyEq := any_fst_eq_of_map_fst_eq u.val hPrinKeys
    have hLenEq : stA.st1.sim.base.principals.length = hst.base.principals.length :=
        by simpa using congrArg List.length hPrinKeys
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgInitPrin1KeyActivePure fgKeyInd1KeyStepPure
        fgInitPrin1KeyPure nextActiveState
    dsimp only
    simp only [toStaticSt1_sim]
    by_cases hAnyT : stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val) = true
    · simp [hAnyT]
    · have hAny : stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val) = false :=
        Bool.eq_false_iff.mpr hAnyT
      simp only [hAny, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, bind_assoc, pure_bind,
        hLenEq, active_isTargetPrin_eq pOrd u hst (hAnyEq.symm.trans hAny)]
      congr 1
      funext sk0
      simp [fromStaticSt1, toStaticSt1]
  | genSPK u j =>
    have hAnyEq := any_fst_eq_of_map_fst_eq (u.val, j.val) hSpkKeys
    have hLenEq : stA.st1.sim.base.spkBundles.length = hst.base.spkBundles.length :=
        by simpa using congrArg List.length hSpkKeys
    have hMatch : optNatMatches stA.resolvedPrin? u.val = (u.val == stepPrinSlot pOrd (.genSPK u j) hst) := by
      rw [hRes]
      unfold stepPrinSlot
      by_cases hLt : pOrd < hst.base.principals.length
      · simp [hLt, optNatMatches]
      · simp [hLt, optNatMatches, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt u.isLt)]
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgKeyInd1KeyStepPure fgGenSPK1KeyActivePure fgGenSPK1KeyPure
        nextActiveState
    dsimp only
    rw [hMatch]
    simp only [Bool.true_and, toStaticSt1_sim]
    cases (u.val == stepPrinSlot pOrd (.genSPK u j) hst)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      rw [fgGenSpkActivePure_eq P ddh true (stepPrinSlot pOrd (.genSPK u j) hst) spkOrd maxLen U V V u j hst
          stA.st1.sim hOrd hSpkKeys]
      congr 1
      funext ⟨_, _⟩
      simp [fromStaticSt1, toStaticSt1]
    · simp only [↓reduceIte, List.any_eq_true, beq_iff_eq]
      have hZeroEq : ((toStaticSt1 b stA.st1).sigBudget = 0) ↔ (stA.st1.sigBudget = 0) := by
        simp only [toStaticSt1]
        omega
      simp only [hZeroEq]
      by_cases hAnyT : ∃ x ∈ stA.st1.sim.base.spkBundles, x.1 = (u.val, j.val)
      · simp [hAnyT, fromStaticSt1_toStaticSt1]
      · have hAny : stA.st1.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false :=
          Bool.eq_false_iff.mpr fun h => hAnyT (by simpa only [List.any_eq_true, beq_iff_eq] using h)
        have hTgtEq : (stA.st1.sim.base.spkBundles.length = spkOrd) ↔
            (spkBundleFlatIdx S u j = stepSpkSlot spkOrd (.genSPK u j) hst) := by
          rw [← beq_iff_eq (a := stA.st1.sim.base.spkBundles.length), ← beq_iff_eq (a := spkBundleFlatIdx S u j),
            hLenEq, active_isTargetSpk_eq spkOrd V u j hst hOrd (hAnyEq.symm.trans hAny)]
        simp only [hAnyT, ↓reduceIte, hTgtEq]
        cases stA.st1.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp [fromStaticSt1_toStaticSt1]
        | some p0 =>
          rcases p0 with ⟨_, _⟩
          by_cases hZ : stA.st1.sigBudget = 0
          · simp [hZ, fromStaticSt1_toStaticSt1]
          · have hSubEq : (toStaticSt1 b stA.st1).sigBudget - 1 - sigBudgetSlack S b = stA.st1.sigBudget - 1 := by
              simp only [toStaticSt1]
              omega
            simp only [hZ, ↓reduceIte, bind_assoc, pure_bind, fromStaticSt1, hSubEq]
  | genOPK u j o =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgGenOPKActivePure fgKeyInd1KeyStepPure fgKeyIndStepPure
        nextActiveState
    dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, toStaticSt1_sim, bind_assoc, pure_bind,
      List.any_eq_true, beq_iff_eq]
    split_ifs <;> simp [fromStaticSt1, toStaticSt1]
  | initiateOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgKeyInd1KeyStepPure
    dsimp only
    simp only [toStaticSt1_sim, bind_assoc, pure_bind, fromStaticSt1_with_sim]
    exact fgInitiateActivePure_to_stepPure P ddh true pOrd (b.q_total +
        1) _ _ maxLen U V true (.sendOPK u i) u bundle
      (.initiateOPK u i bundle) stA (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isNone <;> rfl)
      (fun _ => rfl) (fun _ => rfl)
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgKeyInd1KeyStepPure
    dsimp only
    simp only [toStaticSt1_sim, bind_assoc, pure_bind, fromStaticSt1_with_sim]
    exact fgInitiateActivePure_to_stepPure P ddh true pOrd (b.q_total +
        1) _ _ maxLen U V false (.sendNoOPK u i) u bundle
      (.initiateNoOPK u i bundle) stA (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isSome <;> rfl)
      (fun _ => rfl) (fun _ => rfl)
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgKeyInd1KeyStepPure fgKeyIndStepPure nextActiveState
    simp only [toStaticSt1_sim]
    exact (bind_fromStaticSt1_with_sim b stA _).symm
  | _ =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh1 fgKeyInd1KeyStepPure fgKeyIndStepPure nextActiveState
    simp only [toStaticSt1_sim]
    exact (bind_fromStaticSt1_with_sim b stA _).symm

private theorem fgKeyInd1KeyActiveStepPure_dh3_eq {S : Setup} (b : QueryBudget)
    (P : Primitives) (uSk vSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (sOrd spkOrd maxLen : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hSpkKeys : stA.st1.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst)
    (hSessSids : stA.st1.sim.base.sessions.map KeyIndInitiatorEntry.sid =
        hst.base.sessions.map KeyIndInitiatorEntry.sid)
    (hRes : stA.resolvedPrin? = none) :
    let U := P.x25519Base uSk
    let V := P.x25519Base vSk
    fgKeyInd1KeyActiveStepPure (activeParamsDh3 b U V sOrd spkOrd) P uSk ddh S maxLen q stA =
      (fgKeyInd1KeyStepPure P uSk ddh false (stepSessSlot sOrd q hst) (stepSpkSlot spkOrd q hst)
          S maxLen U V q stA.st1 >>=
        fun p => pure (p.1, nextActiveState false sOrd q stA p.2)) := by
  intro U V
  cases q with
  | initPrin u =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgInitPrin1KeyActivePure fgKeyInd1KeyStepPure
        fgInitPrin1KeyPure nextActiveState
    dsimp only; cases stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val) <;> simp
  | genSPK u j =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgKeyInd1KeyStepPure fgGenSPK1KeyActivePure fgGenSPK1KeyPure
        nextActiveState
    simp only [hRes, optNatMatches, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    rw [fgGenSpkActivePure_eq P ddh false (stepSessSlot sOrd (.genSPK u j) hst) spkOrd maxLen U V V u j hst
        stA.st1.sim hOrd hSpkKeys]
  | genOPK u j o =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgGenOPKActivePure fgKeyInd1KeyStepPure fgKeyIndStepPure
        nextActiveState
    dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    cases stA.st1.sim.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) <;> simp
  | initiateOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgKeyInd1KeyStepPure
    dsimp only
    rw [bind_assoc]
    simp only [pure_bind]
    refine fgInitiateActivePure_to_stepPure P ddh false sOrd sOrd _ _ maxLen U V true (.sendOPK u i) u bundle
      (.initiateOPK u i bundle) stA (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isNone <;> rfl)
      (fun _ => rfl) fun hAny => ?_
    have hLenEq : stA.st1.sim.base.sessions.length = hst.base.sessions.length :=
        by simpa using congrArg List.length hSessSids
    simp only [Bool.not_false, Bool.true_and, hLenEq]
    exact active_isTargetEph_eq sOrd spkOrd V (.sendOPK u i) trivial (.initiateOPK u i bundle) hst hOrd
      ((any_sid_eq_of_map_sid_eq (.sendOPK u i) hSessSids).symm.trans hAny) rfl
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgKeyInd1KeyStepPure
    dsimp only
    rw [bind_assoc]
    simp only [pure_bind]
    refine fgInitiateActivePure_to_stepPure P ddh false sOrd sOrd _ _ maxLen U V false (.sendNoOPK u i) u bundle
      (.initiateNoOPK u i bundle) stA (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isSome <;> rfl)
      (fun _ => rfl) fun hAny => ?_
    have hLenEq : stA.st1.sim.base.sessions.length = hst.base.sessions.length :=
        by simpa using congrArg List.length hSessSids
    simp only [Bool.not_false, Bool.true_and, hLenEq]
    exact active_isTargetEph_eq sOrd spkOrd V (.sendNoOPK u i) trivial (.initiateNoOPK u i bundle) hst hOrd
      ((any_sid_eq_of_map_sid_eq (.sendNoOPK u i) hSessSids).symm.trans hAny) rfl
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgKeyInd1KeyStepPure fgKeyIndStepPure nextActiveState
    simp
  | _ =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh3 fgKeyInd1KeyStepPure fgKeyIndStepPure nextActiveState
    simp

private def FgActiveRelDh1 (S : Setup) (b : QueryBudget) (P : Primitives) (R : FgSlotReps P)
    (pOrd spkOrd : Nat) (uSk vSk : Bytes) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh1_1Key S b P R (prinSlotAtOrd S hst.base pOrd) (spkSlotAtOrd S hst.base spkOrd) uSk vSk rem hst
      (toStaticSt1 b stA.st1) ∧
  stA.resolvedPrin? = (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none) ∧
  hst.base.spkBundles.length + rem ≤ b.q_total

private def FgActiveRelDh3 (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (sOrd spkOrd : Nat) (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh3_1Key S b P hP (sessSlotAtOrd S hst.base sOrd) (spkSlotAtOrd S hst.base spkOrd) uSk vSk huSk hvSk rem
      hst stA.st1 ∧
  stA.resolvedPrin? = none

private theorem fgStepCoupling_dh1Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (pOrd spkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : KeyIndQuery S) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh1Full (prinSlotAtOrd S hst.base pOrd) (spkSlotAtOrd S hst.base spkOrd) hst = false)
    (hRel : FgActiveRelDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) pOrd spkOrd uSk vSk (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh1Full (prinSlotAtOrd S hst'.base pOrd) (spkSlotAtOrd S hst'.base spkOrd) hst' = false →
      FgActiveRelDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) pOrd spkOrd uSk vSk rem hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh1Full (prinSlotAtOrd S hst'.base pOrd) (spkSlotAtOrd S hst'.base spkOrd) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl (activeParamsDh1 b (P.x25519Base uSk) (P.x25519Base vSk) pOrd spkOrd)
            P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  rcases hRel with ⟨hRelInv, hRelRes, hRelLen⟩
  have hBud := activeSigSlack_or_pos_of_inv b P R _ _ uSk vSk rem hst stA hRelInv hRelLen
  rcases fgSimInvDh1_1Key_maps hRelInv with ⟨hPrinKeys, hSpkKeys⟩
  have huPre := stepPrinSlot_retarget_pre pOrd spkOrd (P.x25519Base vSk) q hst hOrd
  have hbPre := stepSpkSlot_retarget_pre spkOrd (P.x25519Base vSk) q hst hOrd
  let m1 := (pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P q).run hst
  let k1' : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool :=
    open scoped Classical in fun p => if p ∈ support m1 then k1 p else pure false
  change 𝒟[m1 >>= k1] {true} ≤ _
  rw [OracleComp.evalDist_bind_congr_of_support m1 k1 k1' (fun p hp => by simp only [k1', hp, ↓reduceIte]),
      show m1 = (pqxdhKeyIndFgPreImpl1Key true (stepPrinSlot pOrd q hst) (stepSpkSlot spkOrd q hst) (some uSk)
          (some vSk) S P q).run hst from
        pqxdhKeyIndFgPreImpl1KeyOrd_run_eq true pOrd spkOrd uSk vSk P q hst hOrd]
  have hRhsEq : ((fgKeyInd1KeyActiveSimImpl (activeParamsDh1 b (P.x25519Base uSk) (P.x25519Base vSk) pOrd spkOrd)
      P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2) =
      ((fgKeyInd1KeySimImpl P uSk P.isValidDhTriple true (stepPrinSlot pOrd q hst) (stepSpkSlot spkOrd q hst)
          S b.q_total (P.x25519Base uSk) (P.x25519Base vSk) q).run (toStaticSt1 b stA.st1) >>=
        fun p => k2 (p.1, nextActiveState true pOrd q stA (fromStaticSt1 b p.2))) := by
    unfold fgKeyInd1KeyActiveSimImpl fgKeyInd1KeySimImpl
    simp only [StateT_run_mk,
        fgKeyInd1KeyActiveStepPure_dh1_eq b P uSk vSk P.isValidDhTriple pOrd spkOrd b.q_total q
      hst stA hOrd hPrinKeys hSpkKeys hRelRes hBud, bind_assoc, pure_bind]
  rw [hRhsEq]
  exact fgStepCoupling_dh1_1Key S b P hP (stepPrinSlot pOrd q hst) (stepSpkSlot spkOrd q hst) uSk vSk huSk hvSk q
      rem
    hst (toStaticSt1 b stA.st1)
    ((deadDh1Full_retarget _ _ _ _ hst (huPre.imp id And.left) hbPre).symm.trans hDead)
    (fgSimInvDh1_1Key_retarget b P R _ _ _ _ uSk vSk (rem + 1) hst (toStaticSt1 b stA.st1) huPre hbPre hRelInv)
    k1' (fun p => k2 (p.1, nextActiveState true pOrd q stA (fromStaticSt1 b p.2)))
    (fun r hst' st1' hDF' hInv' => by
      by_cases hx : (r, hst') ∈ support m1
      · simp only [k1', hx, ↓reduceIte]
        have hOrd' := pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv true pOrd spkOrd uSk vSk P q hst hOrd (r,
            hst') hx
        have hStepLen :=
            (fgPre1Key_lengths_mono true (curPrinSlot pOrd q hst) (curSpkSlot spkOrd q hst) (some uSk) (some vSk) P
                q hst (r, hst') hx).2.2.1
        have hLen' : hst'.base.spkBundles.length + rem ≤ b.q_total := by
          dsimp only at hStepLen
          omega
        rcases stepPrinSlot_eq_post pOrd spkOrd uSk vSk P q hst stA (fromStaticSt1 b st1') hPrinKeys hRelRes (r,
            hst') hx with ⟨huPost, hResPost⟩
        have hbPost := stepSpkSlot_retarget_post true pOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx
        have hInvOrd' := fgSimInvDh1_1Key_retarget b P R _ _ _ _ uSk vSk rem hst' st1' (Or.inl huPost) hbPost hInv'
        have hRound := toStaticSt1_fromStaticSt1_of_le b st1' (activeSigSlack_le_of_inv b P R _ _ uSk vSk rem hst'
            st1' hInvOrd' hLen')
        exact hCont r hst' _ hOrd' ((deadDh1Full_retarget _ _ _ _ hst' (Or.inl huPost) hbPost).symm.trans hDF')
          ⟨by simpa only [nextActiveState_st1, hRound] using hInvOrd', hResPost, hLen'⟩
      · simp [k1', hx])
    (fun r hst' hDT' => by
      by_cases hx : (r, hst') ∈ support m1
      · simp only [k1', hx, ↓reduceIte]
        exact hDeadCont r hst'
          (pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv true pOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx)
          ((deadDh1Full_retarget _ _ _ _ hst'
            (Or.inl (stepPrinSlot_eq_post pOrd spkOrd uSk vSk P q hst stA stA.st1 hPrinKeys hRelRes (r, hst')
                hx).1)
            (stepSpkSlot_retarget_post true pOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx)).symm.trans hDT')
      · simp [k1', hx])

private theorem fgStepCoupling_dh3Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOrd spkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : KeyIndQuery S) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh3Full P (sessSlotAtOrd S hst.base sOrd) (spkSlotAtOrd S hst.base spkOrd) (P.x25519Base vSk) hst =
        false)
    (hRel : FgActiveRelDh3 S b P hP sOrd spkOrd uSk vSk huSk hvSk (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh3Full P (sessSlotAtOrd S hst'.base sOrd) (spkSlotAtOrd S hst'.base spkOrd) (P.x25519Base vSk) hst' =
          false →
      FgActiveRelDh3 S b P hP sOrd spkOrd uSk vSk huSk hvSk rem hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh3Full P (sessSlotAtOrd S hst'.base sOrd) (spkSlotAtOrd S hst'.base spkOrd) (P.x25519Base vSk) hst' =
          true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl (activeParamsDh3 b (P.x25519Base uSk) (P.x25519Base vSk) sOrd spkOrd)
            P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  rcases fgSimInvDh3_1Key_maps hRel.1 with ⟨hSpkKeys, hSessSids⟩
  have hsPre := stepSessSlot_retarget_pre sOrd spkOrd (P.x25519Base vSk) q hst hOrd
  have hbPre := stepSpkSlot_retarget_pre spkOrd (P.x25519Base vSk) q hst hOrd
  let m1 := (pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P q).run hst
  let k1' : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool :=
    open scoped Classical in fun p => if p ∈ support m1 then k1 p else pure false
  change 𝒟[m1 >>= k1] {true} ≤ _
  rw [OracleComp.evalDist_bind_congr_of_support m1 k1 k1' (fun p hp => by simp only [k1', hp, ↓reduceIte]),
      show m1 = (pqxdhKeyIndFgPreImpl1Key false (stepSessSlot sOrd q hst) (stepSpkSlot spkOrd q hst) (some uSk)
          (some vSk) S P q).run hst from
        pqxdhKeyIndFgPreImpl1KeyOrd_run_eq false sOrd spkOrd uSk vSk P q hst hOrd]
  have hRhsEq : ((fgKeyInd1KeyActiveSimImpl (activeParamsDh3 b (P.x25519Base uSk) (P.x25519Base vSk) sOrd spkOrd)
      P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2) =
      ((fgKeyInd1KeySimImpl P uSk P.isValidDhTriple false (stepSessSlot sOrd q hst) (stepSpkSlot spkOrd q hst)
          S b.q_total (P.x25519Base uSk) (P.x25519Base vSk) q).run stA.st1 >>=
        fun p => k2 (p.1, nextActiveState false sOrd q stA p.2)) := by
    unfold fgKeyInd1KeyActiveSimImpl fgKeyInd1KeySimImpl
    simp only [StateT_run_mk,
        fgKeyInd1KeyActiveStepPure_dh3_eq b P uSk vSk P.isValidDhTriple sOrd spkOrd b.q_total q
      hst stA hOrd hSpkKeys hSessSids hRel.2, bind_assoc, pure_bind]
  rw [hRhsEq]
  exact fgStepCoupling_dh3_1Key S b P hP (stepSessSlot sOrd q hst) (stepSpkSlot spkOrd q hst) uSk vSk huSk hvSk q
      rem
    hst stA.st1
    ((deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) hst hsPre hbPre).symm.trans hDead)
    (fgSimInvDh3_1Key_retarget b P hP _ _ _ _ uSk vSk huSk hvSk (rem + 1) hst stA.st1 hsPre hbPre hRel.1)
    k1' (fun p => k2 (p.1, nextActiveState false sOrd q stA p.2))
    (fun r hst' st1' hDF' hInv' => by
      by_cases hx : (r, hst') ∈ support m1
      · simp only [k1', hx, ↓reduceIte]
        have hsPost := stepSessSlot_retarget_post sOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx
        have hbPost := stepSpkSlot_retarget_post false sOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx
        exact hCont r hst' _
          (pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv false sOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx)
          ((deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) hst' hsPost hbPost).symm.trans hDF')
          ⟨by simpa only [nextActiveState_st1] using fgSimInvDh3_1Key_retarget b P hP _ _ _ _ uSk vSk huSk hvSk rem hst' st1' hsPost hbPost hInv',
           (nextActiveState_false_resolvedPrin sOrd q stA st1').trans hRel.2⟩
      · simp [k1', hx])
    (fun r hst' hDT' => by
      by_cases hx : (r, hst') ∈ support m1
      · simp only [k1', hx, ↓reduceIte]
        exact hDeadCont r hst'
          (pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv false sOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx)
          ((deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) hst'
            (stepSessSlot_retarget_post sOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx)
            (stepSpkSlot_retarget_post false sOrd spkOrd uSk vSk P q hst hOrd (r, hst') hx)).symm.trans hDT')
      · simp [k1', hx])

/-- Creation-order per-ordinal `GapDhWithSign` bound for Leg `DH1` (`IK_A` at `pOrd`,
    `SPK_B` at `spkOrd`) against `fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A`. -/
theorem prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (pOrd : Nat) (_hpOrd : pOrd < activeIdCount S b.q_on)
    (spkOrd : Nat) (_hspkOrd : spkOrd < activeSpkCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A) := by
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← evalDist_runKeyIndFgSim1Key_eq_preSample_ord true pOrd spkOrd P A.1
        (fun x => pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.2.base x.2.2.advRoLog)),
      gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdvAt_eq]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk => ?_
  have huLen := length_of_mem_support_sampleScalar32 huSk
  have hvLen := length_of_mem_support_sampleScalar32 hvSk
  simp only [↓reduceIte]
  refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  let R := FgSlotReps.ofDh1 P hP uSk vSk huLen hvLen
  exact evalDist_simulateQ_le_of_step_or_dead_inv (ValidOrdInv spkOrd (P.x25519Base vSk))
    (fun s1 => deadDh1Full (prinSlotAtOrd S s1.base pOrd) (spkSlotAtOrd S s1.base spkOrd) s1)
    (FgActiveRelDh1 S b P R pOrd spkOrd uSk vSk)
    (pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P)
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh1 b (P.x25519Base uSk) (P.x25519Base vSk) pOrd spkOrd) P uSk
        P.isValidDhTriple S b.q_total)
    (fun q s1 hI x hx => pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv true pOrd spkOrd uSk vSk P q s1 hI x hx)
    (fun q s1 hI hD x hx => pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh1Ord pOrd spkOrd uSk vSk P q s1 hI hD x hx)
    (fun q rem s1 s2 hI hDF hRel k1 k2 hCont hDeadCont =>
      fgStepCoupling_dh1Ord_1Key S b P hP pOrd spkOrd uSk vSk huLen hvLen q rem s1 s2 hI hDF hRel k1 k2 hCont
          hDeadCont)
    (fun x => pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.base x.2.advRoLog))
    (fun x => pure (P.pow8
        (fgKeyInd1KeyActiveFinishPure (activeParamsDh1 b (P.x25519Base uSk) (P.x25519Base vSk) pOrd spkOrd)
      S P P.isValidDhTriple b.q_total x.2) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))))
    (fun _ s1 _ hD =>
        by unfold badKeyIndFgDh1OrdAt; simp [badKeyIndFgDh1At_eq_false_of_deadDh1Full P b.q_ro _ _ s1 hD])
    (fun a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh1OrdAt fgKeyInd1KeyActiveFinishPure activeParamsDh1
      dsimp only [↓reduceIte]
      exact fgSimInvDh1_1Key_terminal_le S b P hP R b.q_ro _ _ uSk vSk a rem s1 (toStaticSt1 b s2.st1) hDF hRel.1)
    A.1.run b.q_total A.2.2.2.2.1 (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeyActiveSimState.empty S b secb)
    (validOrdInv_empty spkOrd (P.x25519Base vSk) secb)
    ⟨by rw [toStaticSt1_empty]; exact fgSimInvDh1_1Key_empty S b P R _ _ uSk vSk secb,
     by simp [KeyIndFgCutoffState.empty, FgKeyInd1KeyActiveSimState.empty, KeyIndState.empty],
     by simp [KeyIndFgCutoffState.empty, KeyIndState.empty]⟩

/-- Creation-order per-ordinal `GapDhWithSign` bound for Leg `DH3` (`EK_A` at `sOrd`,
    `SPK_B` at `spkOrd`) against `fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A`. -/
theorem prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (sOrd : Nat) (_hsOrd : sOrd < activeSendCount S b.q_on)
    (spkOrd : Nat) (_hspkOrd : spkOrd < activeSpkCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A) := by
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← evalDist_runKeyIndFgSim1Key_eq_preSample_ord false sOrd spkOrd P A.1
        (fun x => pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.2.base x.2.2.advRoLog)),
      gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdvAt_eq]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk => ?_
  have huLen := length_of_mem_support_sampleScalar32 huSk
  have hvLen := length_of_mem_support_sampleScalar32 hvSk
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  exact evalDist_simulateQ_le_of_step_or_dead_inv (ValidOrdInv spkOrd (P.x25519Base vSk))
    (fun s1 => deadDh3Full P (sessSlotAtOrd S s1.base sOrd) (spkSlotAtOrd S s1.base spkOrd) (P.x25519Base vSk) s1)
    (FgActiveRelDh3 S b P hP sOrd spkOrd uSk vSk huLen hvLen)
    (pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P)
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh3 b (P.x25519Base uSk) (P.x25519Base vSk) sOrd spkOrd) P uSk
        P.isValidDhTriple S b.q_total)
    (fun q s1 hI x hx =>
        pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv false sOrd spkOrd uSk vSk P q s1 hI x hx)
    (fun q s1 hI hD x hx => pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh3Ord sOrd spkOrd uSk vSk P q s1 hI hD x hx)
    (fun q rem s1 s2 hI hDF hRel k1 k2 hCont hDeadCont =>
      fgStepCoupling_dh3Ord_1Key S b P hP sOrd spkOrd uSk vSk huLen hvLen q rem s1 s2 hI hDF hRel k1 k2 hCont
          hDeadCont)
    (fun x => pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.base x.2.advRoLog))
    (fun x => pure (P.pow8
        (fgKeyInd1KeyActiveFinishPure (activeParamsDh3 b (P.x25519Base uSk) (P.x25519Base vSk) sOrd spkOrd)
      S P P.isValidDhTriple b.q_total x.2) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))))
    (fun _ s1 _ hD =>
        by unfold badKeyIndFgDh3OrdAt; simp [badKeyIndFgDh3At_eq_false_of_deadDh3Full P b.q_ro _ _ (P.x25519Base vSk) s1 hD])
    (fun a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh3OrdAt fgKeyInd1KeyActiveFinishPure activeParamsDh3 pureExtractCdhFromSimState
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      exact fgSimInvDh3_terminal_le S b P hP b.q_ro _ _ uSk vSk huLen hvLen a rem s1 s2.st1.sim hDF hRel.1)
    A.1.run b.q_total A.2.2.2.2.1 (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeyActiveSimState.empty S b secb)
    (validOrdInv_empty spkOrd (P.x25519Base vSk) secb)
    ⟨fgSimInvDh3_empty S b P hP _ _ uSk vSk huLen hvLen secb, rfl⟩

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
