/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Lean
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Memo
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38

/-!
# Machine-Checked Spec-Half Disproof for `synthetic-prekey-start-v3-accept`

Proves `spec_half_real`, `spec_half_spqr_real`, `not_signalSessionSecureReal_of_implHalf`,
`spec_half_pinned`, and `not_signalSessionSecurePlaced_of_implHalf` for
`Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli`, where the mutant omits the
`process_prekey_impl` outer wire-version check (`message.message_version() == 3`) and accepts an
outer `0x33` (v3) `PreKeySignalMessage` carrying Kyber fields. Also includes standalone audit
theorems `protocolSetupWF_kyberSec_rejectionSeed_unconstrained` and
`implicitRejectMacCli_kyberCiphertext_unchanged`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction)
open scoped DY.Libsignal.Composed
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compI0 compLookupPub compLookupDh compKyberEncaps)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned)

@[expose] public section

/-- `CoinsFresh` holds on `trace` under `CliSetupMatchesRealPinned setup`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- **Non-vacuity** of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- **Non-vacuity** of `CliSetupMatchesReal setup`. -/
theorem cliSetupMatchesReal_satisfiable :
    ∃ iw r, CliSetupMatchesReal setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesReal_satisfiable
    setup (by decide +kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem stepsWF_split : ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
    StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr ∧ StepsWF ss₂ (runSteps ss₁ tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: ss₁, ss₂, _, ⟨hp, hl, hrest⟩ =>
    let ⟨h1, h2⟩ := stepsWF_split ss₁ ss₂ _ hrest
    ⟨⟨hp, hl, h1⟩, h2⟩

theorem reachable_of_stepsWF : ∀ (xs : List Step) {tr : ExecTrace},
    tr.Reachable DY.Libsignal.Composed.reachability →
    StepsWF xs tr →
    (runSteps xs tr).Reachable DY.Libsignal.Composed.reachability
  | [], _, hr, _ => hr
  | x :: xs, _, hr, ⟨hp, _, hrest⟩ =>
    reachable_of_stepsWF xs (DY.Trace.Reachable.Step x.toInput hp hr) hrest

theorem step_eq_network_of_invisible {x : Step} (h : x.cls = .invisible) :
    ∃ m, x = .network m := by
  cases x <;> simp_all [Step.cls]

theorem at?_append_other_eq {E E' : Type}
    [DY.ExecTraceTypes.Has E] [DY.ExecTraceTypes.Has E']
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E') = none)
    (j : Nat) : ((tr.append e).at? j : Option E') = (tr.at? j : Option E') := by
  by_cases hj : j < tr.length
  · exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hj
  · by_cases hjeq : j = tr.length
    · subst hjeq
      rw [Symbolic.Swarm.CREF.at?_append_length, hnone,
        Symbolic.Swarm.CREF.at?_ge_length tr (Nat.le_refl _)]
    · have hlen : (tr.append e).length = tr.length + 1 := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rw [Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by omega),
        Symbolic.Swarm.CREF.at?_ge_length tr (by omega)]

theorem at?_runSteps_invisible {E : Type} [DY.ExecTraceTypes.Has E]
    (hnone : ∀ m : DY.Bytes,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (⟨m⟩ : DY.Network.ExecEntryT) : ExecTrace.Entry) :
        Option E) = none) :
    ∀ {xs : List Step} (tr : ExecTrace),
      (∀ x ∈ xs, x.cls = .invisible) →
      ∀ j : Nat, ((runSteps xs tr).at? j : Option E) = (tr.at? j : Option E)
  | [], _, _, _ => rfl
  | x :: xs, tr, hinv, j => by
    obtain ⟨m, rfl⟩ := step_eq_network_of_invisible (hinv x List.mem_cons_self)
    simp only [runSteps, Symbolic.Proofs.Swarm.UA.BI.Step.next_network]
    rw [at?_runSteps_invisible hnone _ (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) j,
      at?_append_other_eq tr (⟨m⟩ : DY.Network.ExecEntryT) (hnone m) j]

def NoTRState (tr : ExecTrace) : Prop :=
  ∀ j : Nat, (tr.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = none

theorem noTRState_nil : NoTRState (DY.Trace.nil : ExecTrace) := by
  intro j
  exact Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
    (by simp [DY.Trace.length_eq_1])

theorem noTRState_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoTRState tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = none) :
    NoTRState (tr.append e) :=
  fun j => (at?_append_other_eq tr e hnone j).trans (h j)

theorem noTRState_genRand (n : Nat) : Preserves NoTRState (DY.Random.genRand n) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.genRand tr n).2.symm ▸ noTRState_append_other h (RndE n) rfl
theorem noTRState_sendMessage (msg : DY.Bytes) : Preserves NoTRState (DY.Network.sendMessage msg) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.sendMessage tr msg).2.symm ▸ noTRState_append_other h (NetE msg) rfl
theorem noTRState_logEvent_pq (ev : DY.Libsignal.PQXDH.PQXDHEvent) :
    Preserves NoTRState (DY.ProtocolEvent.logEvent ev) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.logEvent tr ev).2.symm ▸ noTRState_append_other h (PQEvE ev) rfl
theorem noTRState_storeLocalState_pq (me : DY.Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    Preserves NoTRState (DY.PersistentLocalState.storeLocalState me st) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.storeLocalState tr me st).2.symm ▸ noTRState_append_other h (PQStE me st) rfl
theorem noTRState_getKey (p : DY.Participant) (stateIdx : Nat) (kind : DY.Libsignal.PQXDH.KeyKind) :
    Preserves NoTRState (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  refine Preserves.bind (Preserves.getLocalState_pq p stateIdx) fun _ => ?_
  exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
theorem noTRState_registerIdentity (p : DY.Participant) :
    Preserves NoTRState (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  refine Preserves.bind (noTRState_genRand 32) fun _ => ?_
  refine Preserves.bind (noTRState_logEvent_pq _) fun _ => ?_
  refine Preserves.bind (noTRState_sendMessage _) fun _ => ?_
  refine Preserves.bind (noTRState_sendMessage _) fun _ => ?_
  exact noTRState_storeLocalState_pq p _
theorem noTRState_genSignedPrekey (b : DY.Participant) (idStateIdx : Nat) :
    Preserves NoTRState (DY.Libsignal.PQXDH.genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine Preserves.bind (noTRState_getKey b idStateIdx .identity) fun _ => ?_
  refine Preserves.bind (noTRState_genRand 32) fun _ => ?_
  refine Preserves.bind (noTRState_genRand 64) fun _ => ?_
  refine Preserves.bind (noTRState_logEvent_pq _) fun _ => ?_
  refine Preserves.bind (noTRState_storeLocalState_pq b _) fun _ => ?_
  refine Preserves.bind (noTRState_sendMessage _) fun _ => ?_
  refine Preserves.bind (noTRState_sendMessage _) fun _ => ?_
  exact Preserves.pure _
theorem noTRState_genPQPrekey (b : DY.Participant) (idStateIdx : Nat) :
    Preserves NoTRState (DY.Libsignal.PQXDH.genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine Preserves.bind (noTRState_getKey b idStateIdx .identity) fun _ => ?_
  refine Preserves.bind (noTRState_genRand 64) fun _ => ?_
  refine Preserves.bind (noTRState_genRand 64) fun _ => ?_
  refine Preserves.bind (noTRState_logEvent_pq _) fun _ => ?_
  refine Preserves.bind (noTRState_storeLocalState_pq b _) fun _ => ?_
  refine Preserves.bind (noTRState_sendMessage _) fun _ => ?_
  refine Preserves.bind (noTRState_sendMessage _) fun _ => ?_
  exact Preserves.pure _
theorem noTRState_genOneTimePrekey (b : DY.Participant) :
    Preserves NoTRState (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine Preserves.bind (noTRState_genRand 32) fun _ => ?_
  refine Preserves.bind (noTRState_logEvent_pq _) fun _ => ?_
  refine Preserves.bind (noTRState_storeLocalState_pq b _) fun _ => ?_
  exact Preserves.bind (noTRState_sendMessage _) fun _ => Preserves.pure _
theorem noTRState_setupTrace (r : ProtocolSetup) : NoTRState (setupTrace r) := by
  have hact : Preserves NoTRState (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine Preserves.bind (noTRState_registerIdentity r.alice) fun _ => ?_
    refine Preserves.bind (noTRState_registerIdentity r.bob) fun hB => ?_
    refine Preserves.bind (noTRState_genSignedPrekey r.bob hB) fun _ => ?_
    refine Preserves.bind (noTRState_genPQPrekey r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact Preserves.pure ()
    · simp only [↓reduceIte]
      exact Preserves.bind (noTRState_genOneTimePrekey r.bob) fun _ => Preserves.pure ()
  exact hact DY.Trace.nil noTRState_nil

local macro "at?_localAliceStartTr_tac" : tactic =>
  `(tactic| (dsimp only [localAliceStartTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem at?_trSt_localAliceStartTr_of_noTRState {tr : ExecTrace} (htr : NoTRState tr)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option TRStEntry) =
      if j = tr.length + 8 then some (TRStE a (localAliceStartState tr b o)) else none := by
  by_cases hj : j = tr.length + 8
  · subst hj; simp only [↓reduceIte]; at?_localAliceStartTr_tac
  · simp only [hj, ↓reduceIte]
    by_cases hlt : j < tr.length + 8
    · dsimp only [localAliceStartTr]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
        at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
        at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
        at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, htr j]
    · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by dsimp only [localAliceStartTr]; simp only [length_append_entry]; omega)]

def NoCompOrBreak (tr : ExecTrace) : Prop :=
  ∀ j ev, (tr.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry) =
    some (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE ev) →
    (∀ b ik, ev ≠ .CompromisedIK b ik) ∧ ev ≠ .BrokenDH

theorem noCompOrBreak_nil : NoCompOrBreak (DY.Trace.nil : ExecTrace) := by
  intro j ev h
  rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
    (by simp [DY.Trace.length_eq_1])] at h
  cases h

theorem noCompOrBreak_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoCompOrBreak tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHEntry) = none) :
    NoCompOrBreak (tr.append e) := by
  intro j ev hat
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j ev h0
  · rw [hnone] at hp; cases hp

theorem noCompOrBreak_append_pqEv {tr : ExecTrace} (h : NoCompOrBreak tr)
    (ev₀ : DY.Libsignal.PQXDH.PQXDHEvent)
    (h₀ : (∀ b ik, ev₀ ≠ .CompromisedIK b ik) ∧ ev₀ ≠ .BrokenDH) :
    NoCompOrBreak (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE ev₀)) := by
  intro j ev hat
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j ev h0
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
    cases hp
    exact h₀

theorem noCompOrBreak_genRand (n : Nat) : Preserves NoCompOrBreak (DY.Random.genRand n) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.genRand tr n).2.symm ▸ noCompOrBreak_append_other h (RndE n) rfl
theorem noCompOrBreak_sendMessage (msg : DY.Bytes) : Preserves NoCompOrBreak (DY.Network.sendMessage msg) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.sendMessage tr msg).2.symm ▸ noCompOrBreak_append_other h (NetE msg) rfl
theorem noCompOrBreak_storeLocalState_pq (me : DY.Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    Preserves NoCompOrBreak (DY.PersistentLocalState.storeLocalState me st) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.storeLocalState tr me st).2.symm ▸ noCompOrBreak_append_other h (PQStE me st) rfl
theorem noCompOrBreak_logEvent_pq (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hev : (∀ b ik, ev ≠ .CompromisedIK b ik) ∧ ev ≠ .BrokenDH) :
    Preserves NoCompOrBreak (DY.ProtocolEvent.logEvent ev) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.logEvent tr ev).2.symm ▸ noCompOrBreak_append_pqEv h ev hev
theorem noCompOrBreak_getKey (p : DY.Participant) (stateIdx : Nat) (kind : DY.Libsignal.PQXDH.KeyKind) :
    Preserves NoCompOrBreak (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  refine Preserves.bind (Preserves.getLocalState_pq p stateIdx) fun _ => ?_
  exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
theorem noCompOrBreak_registerIdentity (p : DY.Participant) :
    Preserves NoCompOrBreak (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_genRand 32) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_logEvent_pq _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_sendMessage _) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_sendMessage _) fun _ => ?_
  exact noCompOrBreak_storeLocalState_pq p _
theorem noCompOrBreak_genSignedPrekey (b : DY.Participant) (idStateIdx : Nat) :
    Preserves NoCompOrBreak (DY.Libsignal.PQXDH.genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine Preserves.bind (noCompOrBreak_getKey b idStateIdx .identity) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_genRand 32) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_genRand 64) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_logEvent_pq _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_storeLocalState_pq b _) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_sendMessage _) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_sendMessage _) fun _ => ?_
  exact Preserves.pure _
theorem noCompOrBreak_genPQPrekey (b : DY.Participant) (idStateIdx : Nat) :
    Preserves NoCompOrBreak (DY.Libsignal.PQXDH.genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine Preserves.bind (noCompOrBreak_getKey b idStateIdx .identity) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_genRand 64) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_genRand 64) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_logEvent_pq _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_storeLocalState_pq b _) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_sendMessage _) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_sendMessage _) fun _ => ?_
  exact Preserves.pure _
theorem noCompOrBreak_genOneTimePrekey (b : DY.Participant) :
    Preserves NoCompOrBreak (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine Preserves.bind (noCompOrBreak_genRand 32) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_logEvent_pq _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩) fun _ => ?_
  refine Preserves.bind (noCompOrBreak_storeLocalState_pq b _) fun _ => ?_
  exact Preserves.bind (noCompOrBreak_sendMessage _) fun _ => Preserves.pure _
theorem noCompOrBreak_setupTrace (r : ProtocolSetup) : NoCompOrBreak (setupTrace r) := by
  have hact : Preserves NoCompOrBreak (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine Preserves.bind (noCompOrBreak_registerIdentity r.alice) fun _ => ?_
    refine Preserves.bind (noCompOrBreak_registerIdentity r.bob) fun hB => ?_
    refine Preserves.bind (noCompOrBreak_genSignedPrekey r.bob hB) fun _ => ?_
    refine Preserves.bind (noCompOrBreak_genPQPrekey r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact Preserves.pure ()
    · simp only [↓reduceIte]
      exact Preserves.bind (noCompOrBreak_genOneTimePrekey r.bob) fun _ => Preserves.pure ()
  exact hact DY.Trace.nil noCompOrBreak_nil

theorem getMessageSentAt_of_netMsgAt {tr : ExecTrace} {idx : Nat} {m : DY.Bytes}
    (h : NetMsgAt m idx tr) : tr.getMessageSentAt idx = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1]
  unfold NetMsgAt at h
  simp [h]

theorem at?_pqSt_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option PQXDHStEntry) = (tr.at? j : Option PQXDHStEntry) := by
  dsimp only [localAliceStartTr]
  rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
    at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
    at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl]

theorem pqEv_before_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {k : Nat}
    (hev : (localAliceStartTr tr₁ a b o).EventLoggedAt ev k)
    (hne : ∀ a' b' ikA' ikB' spk' pq' opk' ek' ct' keys',
      ev ≠ .AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys') :
    k < tr₀.length ∧ k < tr₁.length := by
  rw [DY.Trace.EventLoggedAt_eq_1] at hev
  have hk_lt_tr₂ : k < (localAliceStartTr tr₁ a b o).length :=
    Nat.lt_of_not_ge fun hge => by
      rw [Symbolic.Swarm.CREF.at?_ge_length _ hge] at hev; cases hev
  have hlen₂ : (localAliceStartTr tr₁ a b o).length = tr₁.length + 9 := by
    dsimp only [localAliceStartTr]; simp only [length_append_entry]
  have hk_lt_tr₁ : k < tr₁.length := by
    by_contra hge₁
    have hge₁' : tr₁.length ≤ k := Nat.le_of_not_lt hge₁
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr₁ a b o
    simp only [DY.Trace.getEventAt_eq_1] at p0 p1 p2 p3 p4 p5 p6 p7 p8
    have hd : k = tr₁.length ∨ k = tr₁.length + 1 ∨ k = tr₁.length + 2 ∨ k = tr₁.length + 3 ∨
        k = tr₁.length + 4 ∨ k = tr₁.length + 5 ∨ k = tr₁.length + 6 ∨ k = tr₁.length + 7 ∨
        k = tr₁.length + 8 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hev] at p0; cases p0
    · rw [hev] at p1; cases p1
    · rw [hev] at p2; cases p2
    · rw [hev] at p3; cases p3
    · rw [hev] at p4; cases p4
    · rw [hev] at p5; injection p5 with hp5; exact hne _ _ _ _ _ _ _ _ _ _ hp5
    · rw [hev] at p6; cases p6
    · rw [hev] at p7; cases p7
    · rw [hev] at p8; cases p8
  have hat₁ : (tr₁.at? k : Option PQXDHEntry) = some (PQEvE ev) := by
    dsimp only [localAliceStartTr] at hev
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
      Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by omega)] at hev
    exact hev
  have hat₀ : (tr₀.at? k : Option PQXDHEntry) = some (PQEvE ev) := by
    rw [htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k] at hat₁
    exact hat₁
  have hk_lt_tr₀ : k < tr₀.length :=
    Nat.lt_of_not_ge fun hge => by
      rw [Symbolic.Swarm.CREF.at?_ge_length tr₀ hge] at hat₀; cases hat₀
  exact ⟨hk_lt_tr₀, hk_lt_tr₁⟩

theorem randAt_before_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {idx sz : Nat} (hlt₁ : idx < tr₁.length)
    (hr : Symbolic.Swarm.COMPOSED.CompInv.RandAt (localAliceStartTr tr₁ a b o) idx sz) :
    Symbolic.Swarm.COMPOSED.CompInv.RandAt tr₀ idx sz := by
  unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hr ⊢
  dsimp only [localAliceStartTr] at hr
  rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by omega)] at hr
  rw [htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv idx] at hr
  exact hr

/-- **No collision excuse applies to Call 2 (`ev2`, `wireMut`)**:
- The whisper branch contradicts `wireMut.head? = some 0x03#8`.
- The promoted-session branch (`KnownBaseKeyOn`) requires `p.version = 4`.
- The fresh-session branch (`PreKeyStartCollidesOrRejects`) requires
  `∃ x ∈ preKeyRepresentationsOn ... wireMut`, whose `PreKeyRecvMatches` conjunct requires `p.version = 4`. -/
theorem not_nextEventCollides_ev2
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} :
    ¬ NextEventCollides interp r S g ss vis evs₁ ev2 := by
  intro hcol
  have hcmd : ev2.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  have hinp : ev2.input = wireMut := rfl
  unfold NextEventCollides at hcol
  rw [hcmd, hinp] at hcol
  dsimp only at hcol
  rcases hmsg : wireMut with _ | ⟨tag, body⟩
  · have hh := wireMut_head?; rw [hmsg] at hh; cases hh
  · rw [hmsg] at hcol
    rcases hcol.2 with ⟨htag, _⟩ | ⟨p, hp, ⟨_, hver, _⟩ | ⟨_, ⟨x, hx⟩, _⟩⟩
    · apply wireMut_head_ne_whisper
      rw [hmsg, htag]; rfl
    · rw [← hmsg] at hp
      exact wireMut_version_ne_four hp hver
    · rw [← hmsg] at hx
      exact not_preKeyRecvMatches_wireMut hx.2.2.2.1

private theorem ev0_eq_evInit :
    ev0 = Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit := by
  unfold ev0 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit
    Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

/-- **Real-primitive SpecHalf disproof** for `synthetic-prekey-start-v3-accept`: every setup and
interpretation fitting `CliSetupMatchesRealPinned setup` satisfies `cliCompShape.SpecHalf`. -/
theorem spec_half_real :
    cliCompShape.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hc : ExternContractsHoldCli iw.1 := hfits.1.2.1
  have hReal : RealPrimsMatch iw.1 := hfits.1.2.2
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S trace at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hevs, hex, hcol⟩
  · exact not_explains_trace hex
  · rw [trace_eq_evs] at hevs
    rcases list_eq_three_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst hev'
      exact hcol
    · injection hev with hev'; subst hev'
      exact Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt.not_collisionAfterExplainedPrefix_init_send_lt32_real
        hc hReal hwf ev0_eq_evInit rfl (by rw [ev1_input_len]; decide)
        ⟨[.run ev0], ev1, [], g, ss, vis, rfl, hex, hcol⟩
    · injection hev with hev'; subst hev'
      exact not_nextEventCollides_ev2 hcol

/-- **Real-primitive SPQR SpecHalf disproof** for `synthetic-prekey-start-v3-accept`
(`cliCompShapeSpqr.SpecHalf`). -/
theorem spec_half_spqr_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  fun iw r hfits =>
    ⟨(spec_half_real iw r hfits).1, fun S _ => (spec_half_real iw r hfits).2 S trivial⟩

/-- `SignalSessionSecureLegacy` disproof for `synthetic-prekey-start-v3-accept`:
any ELF binary `bytes` whose execution produces `trace` (`hi`) violates
`SignalSessionSecureLegacy bytes`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_spqr_real hi coinsFresh_real

/-! ## 5. Implicit-Rejection Setup & Witness Invariance Theorems -/

/-- **`ProtocolSetupWF` ML-KEM implicit-rejection seed invariance:**
`ProtocolSetupWF` (`TraceExplanation.lean:111-119`) checks `r.kyberSecB.length = 3169` and the
embedded public key `slice r.kyberSecB 1537 1568 = r.opaqueBytes r.pqpkPubTerm`, leaving the
trailing 32-byte FO implicit-rejection seed `z = slice r.kyberSecB 3137 32` completely
unconstrained. Replacing `z` with any 32-byte `z'` preserves `ProtocolSetupWF` while setting
`slice _ 3137 32 = z'`. Because `ProtocolSetupWF r` is a premise of `SignalSessionSecureLegacy`,
this makes the top-level security theorem strictly stronger (quantifying over all 32-byte `z'`). -/
theorem protocolSetupWF_kyberSec_rejectionSeed_unconstrained
    (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (z' : HwBytes) (hz' : z'.length = 32) :
    let r' : ProtocolSetup := { r with kyberSecB := r.kyberSecB.take 3137 ++ z' }
    ProtocolSetupWF r' ∧ slice r'.kyberSecB 3137 32 = z' := by
  intro r'
  have hlen : r.kyberSecB.length = 3169 := hwf.2.2.2.2.2.2.1
  have hpk : slice r.kyberSecB 1537 1568 = r.opaqueBytes r.pqpkPubTerm := hwf.2.2.2.2.2.2.2
  have htake_len : (r.kyberSecB.take 3137).length = 3137 := by simp [hlen]
  have hr'_len : r'.kyberSecB.length = 3169 := by
    show (r.kyberSecB.take 3137 ++ z').length = 3169
    rw [List.length_append, htake_len, hz']
  have hslice_pk : slice r'.kyberSecB 1537 1568 = r.opaqueBytes r.pqpkPubTerm := by
    show ((r.kyberSecB.take 3137 ++ z').drop 1537).take 1568 = _
    rw [List.drop_append_of_le_length (by omega), List.drop_take]
    have h1600 : (3137 - 1537 : Nat) = 1600 := rfl
    rw [h1600, List.take_append_of_le_length (by simp [hlen]), List.take_take]
    exact hpk
  have hslice_z : slice r'.kyberSecB 3137 32 = z' := by
    show ((r.kyberSecB.take 3137 ++ z').drop 3137).take 32 = z'
    rw [List.drop_left' htake_len, List.take_of_length_le (by omega)]
  exact ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
    hr'_len, hslice_pk⟩, hslice_z⟩

section IrmAudit
set_option maxHeartbeats 2000000

elab "chars_of_hex_irm" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => Lean.throwError "not strVal: {sLit}"

elab "str_of_hex_irm" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def irmSendWire : HwBytes :=
  match Symbolic.BugInjection.Synthetic.Witnesses.ImplicitRejectMacCli.trace with
  | _ :: .run ev :: _ => match ev.exit with | some (_, out) => out | none => []
  | _ => []

def irmRecvWire : HwBytes :=
  match Symbolic.BugInjection.Synthetic.Witnesses.ImplicitRejectMacCli.trace with
  | _ :: _ :: .run ev :: _ => ev.input
  | _ => []

def irmSendChars : List Char := chars_of_hex_irm irmSendWire
theorem irmSendWire_eq_hex : irmSendWire = hexBytes (str_of_hex_irm irmSendWire) := rfl
theorem irmSendStr_eq : (str_of_hex_irm irmSendWire) = String.ofList irmSendChars := rfl
def irmSendFast : HwBytes := hexBytes.go hexDigit irmSendChars
theorem irmSend_eq_fast : irmSendWire = irmSendFast := by
  change irmSendWire = hexBytes.go hexDigit irmSendChars
  rw [irmSendWire_eq_hex, irmSendStr_eq, hexBytes_ofList]

def irmRecvChars : List Char := chars_of_hex_irm irmRecvWire
theorem irmRecvWire_eq_hex : irmRecvWire = hexBytes (str_of_hex_irm irmRecvWire) := rfl
theorem irmRecvStr_eq : (str_of_hex_irm irmRecvWire) = String.ofList irmRecvChars := rfl
def irmRecvFast : HwBytes := hexBytes.go hexDigit irmRecvChars
theorem irmRecv_eq_fast : irmRecvWire = irmRecvFast := by
  change irmRecvWire = hexBytes.go hexDigit irmRecvChars
  rw [irmRecvWire_eq_hex, irmRecvStr_eq, hexBytes_ofList]

theorem irmFast_kyberCt_eq :
    (parsePreKeyWire irmRecvFast).bind PreKeyFields.kyberCiphertext =
      (parsePreKeyWire irmSendFast).bind PreKeyFields.kyberCiphertext ∧
    ((parsePreKeyWire irmRecvFast).bind PreKeyFields.kyberCiphertext).isSome = true := by
  decide +kernel

end IrmAudit

/-- **`ImplicitRejectMacCli` Kyber ciphertext invariance:**
In `third_party/libsignal/bug-injection/synthetic/witnesses/implicit-reject-mac-cli.json`, the
intended Kyber ciphertext corruption `"or_at"` with `"mask": "80"` at `offset: 4` after
`"42a10c08"` targeted byte `0xb8`, which *already* had bit 7 (`0x80`) set (`0xb8 | 0x80 = 0xb8`).
Consequently, `ImplicitRejectMacCli`'s Call-2 `recv` wire carries the **exact, unmodified**
`kyberCiphertext` sent by Alice in Call 1 — the `synthetic-implicit-reject-mac` witness
never triggered ML-KEM / Kyber implicit rejection or exercised `RejKey`! -/
theorem implicitRejectMacCli_kyberCiphertext_unchanged :
    (parsePreKeyWire irmRecvWire).bind PreKeyFields.kyberCiphertext =
      (parsePreKeyWire irmSendWire).bind PreKeyFields.kyberCiphertext ∧
    ((parsePreKeyWire irmRecvWire).bind PreKeyFields.kyberCiphertext).isSome = true := by
  rw [irmRecv_eq_fast, irmSend_eq_fast]
  exact irmFast_kyberCt_eq


end
end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top
