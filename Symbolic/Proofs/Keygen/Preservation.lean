/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.RefinementPreservation
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Misc.Fixpoint
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompInv

/-!
# Directory-Opaque `keygen` Refinement Preservation

Proves `allSecurityQueriesHoldOnHwTraceKeygen_of_model` and
`comp_refinement_preservation_cli_keygen : ∀ R, CompRefinementPreservationCli R` without
importing any `LibsignalBinary.Proofs.*` or `CliElfLib` modules.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.Preservation

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics OpkNetOK Step StepsWF VisByteLayout VisEntry VisKnown
  aliceVis_known bobOpkPk bobOpkPk_known bobVis_known decVis_known encDraws encDraws_kind
  encSendEntry exposures_known lastSent lastSent_known newSent_known opkNetOK_append_other
  opkNetOK_nil pendingPreKey runSteps stepView visKnown_of_kind
)
open DY.Libsignal.Composed.Refinement.Cli (CompRefinementPreservationCli)
open DY.Libsignal.Composed.Refinement.Keygen (
  AllSecurityQueriesHoldOnHwTraceKeygen BundlePreKeyIdsKg CliEventKg
  ExplainsKeygen HwAttackerKnowsKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen
  invertEntryKg runTraceN setupTraceN
)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold)
open DY.Libsignal.PQXDH (
  PQXDHEvent breakDH breakKEM invertDH invertKEM registerCorruptIdentity
)
open Symbolic.Proofs.Keygen.MultiKeySetup (setupActN_reachable_and_secure)
open Symbolic.Swarm.COMPOSED.CompInv (spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE NetMsgAt Preserves composed_reachable_induction)

/-! ## Hardware Attacker Knowledge Transfer (`ExplainsKeygen` → `AttackerKnows`) -/

private theorem opkNetOK_preserves_registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    Preserves OpkNetOK (registerCorruptIdentity p skIdx) := by
  unfold DY.Libsignal.PQXDH.registerCorruptIdentity
  refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  refine Preserves.bind (Preserves.receiveMessage skIdx) fun _ => ?_
  refine Preserves.bind (OpkNetOK.preserves_logEvent_pq _) fun _ => ?_
  exact OpkNetOK.preserves_logEvent_pq _

private theorem opkNetOK_preserves_breakDH : Preserves OpkNetOK breakDH :=
  OpkNetOK.preserves_logEvent_pq _

private theorem opkNetOK_preserves_breakKEM : Preserves OpkNetOK breakKEM :=
  OpkNetOK.preserves_logEvent_pq _

private theorem opkNetOK_preserves_invertDH (msgIdx : Nat) :
    Preserves OpkNetOK (invertDH msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  refine Preserves.bind (Preserves.receiveMessage msgIdx) fun _ => ?_
  split
  · exact OpkNetOK.preserves_sendMessage _
  · exact Preserves.failure

private theorem opkNetOK_preserves_invertKEM (msgIdx : Nat) :
    Preserves OpkNetOK (invertKEM msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  refine Preserves.bind (Preserves.receiveMessage msgIdx) fun _ => ?_
  refine Preserves.bind (Preserves.monadLiftErr _) fun _ => ?_
  exact OpkNetOK.preserves_sendMessage _

private theorem opkNetOK_of_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) :
    OpkNetOK tr :=
  composed_reachable_induction
    opkNetOK_nil
    (fun msg _ _ hok => opkNetOK_append_other hok (NetE msg) rfl)
    OpkNetOK.preserves_registerIdentity
    opkNetOK_preserves_registerCorruptIdentity
    OpkNetOK.preserves_genSignedPrekey
    OpkNetOK.preserves_genPQPrekey
    OpkNetOK.preserves_genOneTimePrekey
    OpkNetOK.preserves_aliceStart
    OpkNetOK.preserves_bobStart
    OpkNetOK.preserves_messageEncrypt
    OpkNetOK.preserves_messageEncryptAbort
    OpkNetOK.preserves_messageDecrypt
    OpkNetOK.preserves_messageDecryptSkipped
    OpkNetOK.preserves_exposeKey
    OpkNetOK.preserves_exposeSpqr
    OpkNetOK.preserves_exposeSkipped
    OpkNetOK.preserves_compromiseIK
    OpkNetOK.preserves_compromiseSPK
    OpkNetOK.preserves_compromisePQSPK
    OpkNetOK.preserves_compromiseOPK
    opkNetOK_preserves_breakDH
    opkNetOK_preserves_breakKEM
    opkNetOK_preserves_invertDH
    opkNetOK_preserves_invertKEM
    hReach

private theorem eventLoggedAt_of_getEventAt_pq {tr : ExecTrace} {d : Nat} {ev : PQXDHEvent}
    (h : tr.getEventAt PQXDHEvent d = some ev) : tr.EventLoggedAt ev d := by
  simp only [DY.Trace.getEventAt_eq_1] at h
  simp only [DY.Trace.EventLoggedAt_eq_1]
  rcases hat : (tr.at? d : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with _ | ⟨ev'⟩
  · simp [hat] at h
  · simp [hat] at h
    subst h
    rfl

private theorem aliceDone_ek_ct_known {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {a b : Participant} {ikA ikB spk pqpk : Bytes} {opk : Option Bytes} {ek ct : Bytes}
    {keys : DY.Libsignal.PQXDH.HandshakeKeys} {d : Nat}
    (hEv : tr.getEventAt PQXDHEvent d = some (.AliceDone a b ikA ikB spk pqpk opk ek ct keys)) :
    ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
  have hLog := eventLoggedAt_of_getEventAt_pq hEv
  obtain ⟨t, _, rfl, hSlot, _⟩ :=
    (spqrInv_of_reachable tr hReach).aliceDone a b ikA ikB spk pqpk opk ek ct keys d hLog
  obtain ⟨_, _, _, a', b', ikA', ikB', spk', pqpk', opk', ek', ct', keys', hNetEk, hNetCt, hLog'⟩ :=
    hSlot
  rw [DY.Trace.EventLoggedAt_eq_1] at hLog hLog'
  have hEq : (some ⟨.AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys'⟩ :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      some ⟨.AliceDone a b ikA ikB spk pqpk opk ek ct keys⟩ :=
    hLog'.symm.trans hLog
  injection hEq with hEntry
  injection hEntry with hEvEq
  injection hEvEq with _ _ _ _ _ _ _ hEk hCt _
  subst hEk; subst hCt
  exact ⟨NetMsgAt.attackerKnows hNetEk, NetMsgAt.attackerKnows hNetCt⟩

private theorem pendingPreKey_known {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {stateIdx : Nat} {ek ct : Bytes} (h : pendingPreKey tr stateIdx = some (ek, ct)) :
    ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
    DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · obtain ⟨pqev, hpq_mem, hi⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hpq_mem
      split at hi
      · cases hi
        split at hget
        · split at hget
          · exact aliceDone_ek_ct_known hReach hget
          · cases hget
        · cases hget
      · cases hi
  · cases h

private theorem encSendEntry_known {tr tr' : ExecTrace} (hReach : tr.Reachable reachability)
    (hle : tr ≤ tr') {stateIdx : Nat} {wrapped : Bool} {v : VisEntry}
    (hv : v ∈ encSendEntry tr tr' stateIdx wrapped) : VisKnown tr' v := by
  rcases hw : lastSent tr tr' with _ | w
  · simp [encSendEntry, hw] at hv
  · have hwKnown : w.AttackerKnows tr' := lastSent_known hw
    rcases hp : pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩ <;> cases wrapped <;>
      simp only [encSendEntry, hw, hp] at hv
    · rcases List.mem_singleton.mp hv with rfl
      intro _ t ht
      rcases List.mem_singleton.mp ht with rfl
      exact hwKnown
    · cases hv
    · cases hv
    · rcases List.mem_singleton.mp hv with rfl
      obtain ⟨hEk, hCt⟩ := pendingPreKey_known hReach hp
      intro _ t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact Bytes.AttackerKnows_le _ _ _ hle hEk
      · exact Bytes.AttackerKnows_le _ _ _ hle hCt
      · exact hwKnown

private theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

private theorem stepView_known {s : Step} {tr : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisKnown (s.next tr) v := by
  have hle : tr ≤ s.next tr := step_le_next s tr
  have hopk : OpkNetOK tr := opkNetOK_of_reachable hReach
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => DY.Libsignal.Composed.Refinement.aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ =>
          DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh (bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx .. =>
          encDraws (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr)) ++
            encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort .. =>
          encDraws (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      split at hown
      · exact hown
      · exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ h => exact aliceVis_known hle hown'
    | bobStart b _ kh _ mh _ _ =>
      exact bobVis_known hle
        (fun t ht => Bytes.AttackerKnows_le _ _ _ hle (bobOpkPk_known hopk ht)) hown'
    | messageEncrypt _ stateIdx _ _ =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact visKnown_of_kind ((encDraws_kind _ hdr).elim Or.inl (Or.inr ∘ Or.inl))
      · exact encSendEntry_known hReach hle hsend
    | messageEncryptAbort _ _ =>
      exact visKnown_of_kind ((encDraws_kind _ hown').elim Or.inl (Or.inr ∘ Or.inl))
    | messageDecrypt _ _ _ _ _ => exact decVis_known hle hown'
    | messageDecryptSkipped _ _ _ _ _ _ => exact decVis_known hle hown'
    | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
    | genPQPrekey _ _ | genOneTimePrekey _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
    | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _ | compromiseOPK _ _
    | breakDH | breakKEM | invertDH _ | invertKEM _ => cases hown'
  · exact exposures_known hexp

private theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append xs ys (s.next tr)

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr => Trace.le_trans _ _ _ (step_le_next s tr) (runSteps_le ss (s.next tr))

private theorem stepsWF_append : ∀ (xs : List Step) {ys : List Step} {tr : ExecTrace},
    StepsWF (xs ++ ys) tr → StepsWF xs tr ∧ StepsWF ys (runSteps xs tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: xs, _, _, ⟨hpre, hloc, hrest⟩ =>
    let ⟨hxs, hys⟩ := stepsWF_append xs hrest
    ⟨⟨hpre, hloc, hxs⟩, hys⟩

private theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, hReach, _ => hReach
  | s :: ss, _, hReach, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (Trace.Reachable.Step s.toInput hpre hReach) hwf

private theorem invertEntryKg_known {s : Step} {tr : ExecTrace} {layout : VisByteLayout}
    {v : VisEntry} (hv : v ∈ invertEntryKg s tr layout) : VisKnown (s.next tr) v := by
  unfold invertEntryKg at hv
  cases hls : lastSent tr (s.next tr) with
  | none => rw [hls] at hv; cases hv
  | some w =>
    rw [hls] at hv
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
    subst hv
    intro _ t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact lastSent_known hls

private theorem matchesEventsKeygen_known {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    (hMe : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hReach : tr.Reachable reachability) (hWF : StepsWF ss tr) :
    ∀ {v : VisEntry}, v ∈ vis → VisKnown (runSteps ss tr) v := by
  induction hMe with
  | nil _ =>
    intro _ hv
    cases hv
  | @run1 _ _ tr₀ pre s ss' ev _ vStep vs _ hRun _ ih =>
    obtain ⟨hWFPre, hPreS, _, hWFSS⟩ := stepsWF_append pre hWF
    have hReach₁ : (runSteps pre tr₀).Reachable reachability :=
      runSteps_reachable pre hReach hWFPre
    have hReach₂ : (s.next (runSteps pre tr₀)).Reachable reachability :=
      Trace.Reachable.Step s.toInput hPreS hReach₁
    rw [runSteps_append]
    show ∀ {v : VisEntry}, v ∈ vStep ++ vs → VisKnown (runSteps ss' (s.next (runSteps pre tr₀))) v
    intro v hv
    rcases List.mem_append.mp hv with hvStep | hvs
    · rw [hRun.2.2.2.2.2.2.1] at hvStep
      exact (stepView_known hReach₁ hvStep).mono (runSteps_le ss' _)
    · exact ih hReach₂ hWFSS hvs
  | @run0 _ _ tr₀ pre ss' _ _ vs _ _ _ ih =>
    obtain ⟨hWFPre, hWFSS⟩ := stepsWF_append pre hWF
    rw [runSteps_append]
    exact ih (runSteps_reachable pre hReach hWFPre) hWFSS
  | @env _ _ tr₀ pre s ss' ev _ vStep vs _ hEnv _ ih =>
    obtain ⟨hWFPre, hPreS, _, hWFSS⟩ := stepsWF_append pre hWF
    have hReach₁ : (runSteps pre tr₀).Reachable reachability :=
      runSteps_reachable pre hReach hWFPre
    have hReach₂ : (s.next (runSteps pre tr₀)).Reachable reachability :=
      Trace.Reachable.Step s.toInput hPreS hReach₁
    rw [runSteps_append]
    show ∀ {v : VisEntry},
        v ∈ vStep ++ vs → VisKnown (runSteps ss' (s.next (runSteps pre tr₀))) v
    intro v hv
    rcases List.mem_append.mp hv with hvStep | hvs
    · cases ev with
      | leak p k =>
        rw [hEnv.2.2.2.1] at hvStep
        exact (stepView_known hReach₁ hvStep).mono (runSteps_le ss' _)
      | breakDH | breakKEM =>
        rw [hEnv.2] at hvStep
        cases hvStep
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hEnv
        rw [hv_eq] at hvStep
        exact (invertEntryKg_known hvStep).mono (runSteps_le ss' _)
      | registerCorrupt _ _ => exact False.elim hEnv
    · exact ih hReach₂ hWFSS hvs
  | @clear _ _ _ _ _ _ _ _ ih =>
    exact ih hReach hWF

private theorem hwAttackerKnowsKeygen_implies_attackerKnows {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry} {evs : List CliEventKg}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) {t : Bytes}
    (ht : HwAttackerKnowsKeygen ks vis t) : t.AttackerKnows (runTraceN ks ss) := by
  obtain ⟨_, _, _, ⟨_, hSetupReach, hStepsWF, _⟩, hMe⟩ := h
  unfold HwAttackerKnowsKeygen at ht
  rw [DY.Fixpoint.mkLeastFixpoint_eq_1] at ht
  refine ht (fun b => b.AttackerKnows (runTraceN ks ss)) fun b hb =>
    hb.elim (Bytes.AttackerKnows.prove DY.AttackerKnowledge.attackerKnowledge b (runTraceN ks ss)) ?_
  rintro (hs | ⟨v, hv, htMem, ho⟩)
  · exact Bytes.AttackerKnows_le _ _ _ (runSteps_le ss (setupTraceN ks)) (newSent_known hs)
  · have hvk : VisKnown (runTraceN ks ss) v :=
      matchesEventsKeygen_known hMe hSetupReach hStepsWF hv
    cases hk : v.kind <;> rw [hk] at ho <;>
      first | exact False.elim ho | exact hvk (Or.inl hk) b htMem
            | exact hvk (Or.inr (Or.inl hk)) b htMem | exact hvk (Or.inr (Or.inr hk)) b htMem

theorem allSecurityQueriesHoldOnHwTraceKeygen_of_model
    {Rel : Inputs → Option Outcome → Prop}
    (hmodel : AllModelSecurityQueriesHold)
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (ks : KeygenSetup) (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs : List CliEventKg) :
    AllSecurityQueriesHoldOnHwTraceKeygen interp kemKeyGen ks kb S evs := by
  intro g ss vis hexp
  exact (setupActN_reachable_and_secure hmodel ks hwf ss hexp.2.2.2.1 vis
    (fun _ ht => hwAttackerKnowsKeygen_implies_attackerKnows hexp ht)).2

/-- Parametric refinement preservation for directory-opaque `keygen` CLI run relation `R`:
`AllModelSecurityQueriesHold → CompRefinesCliFor R → SignalSessionSecureFor R`. -/
theorem comp_refinement_preservation_cli_keygen (R : Inputs → Option Outcome → Prop) :
    CompRefinementPreservationCli R := by
  intro hmodel hrefFor interp hext hmatch ks hwf kb
  dsimp only
  intro evs htr hinv _hfresh
  rcases hrefFor interp hext hmatch ks hwf kb evs htr hinv with hexp | hcol
  · exact Or.inl ⟨hexp,
      allSecurityQueriesHoldOnHwTraceKeygen_of_model hmodel interp _ ks hwf kb _ evs⟩
  · rcases hcol with ⟨evs₁, ev, evs₂, g, ss, vis, heq, hexp₁, hnext⟩
    exact Or.inr ⟨evs₁, ev, evs₂, heq, ⟨g, ss, vis, hexp₁, hnext⟩,
      allSecurityQueriesHoldOnHwTraceKeygen_of_model hmodel interp _ ks hwf kb _ evs₁⟩

end Symbolic.Proofs.Keygen.Preservation
