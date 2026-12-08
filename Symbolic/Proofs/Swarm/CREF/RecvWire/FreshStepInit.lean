/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.MessageKeyCurrentInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import VCVio.Prelude.Core
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.DyWP.ComposedWP

/-!
# `TRRecvFreshAll` Initialization and Single-Move Preservation

Proves `trRecvFreshAll_nil` on the initial setup trace and single-move preservation of
`TRRecvFreshAll` across `decryptSkipped`, `decrypt`, `encrypt`, `encryptAbort`, `encryptFail`,
`exposeKey`, `exposeSpqr`, and `exposeSkipped`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (storeLocalState_eq_1)
open DY.ProtocolEvent (logEvent_eq_1)
open DY.TraceEntryHas (proj)

cref_open

open DY DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg isCurrentSnapshot receiveSignalMsg
  ensureReceiverChain verifyMacAndDecrypt logSkippedKeys logMessageKeyAndStore messageDecrypt
  messageDecryptSkipped messageEncrypt messageEncryptAbort exposeKey exposeSpqr exposeSkipped
  skippedKeyUsedB guardTrace parseTrSignalMsg trMsgKeys trHonestWireMsg)
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir KeyComponent RecvChain findRecvChain setRecvChain
  consumeMessageKey computeMac messageVersion x25519LowOrder kdfCk)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry TREntry logSkippedKeysTr decSkippedTr decTailTr
  decRatchetPreTr trDhRatchetState at?_append_of_lt at?_eq_none_of_le at?_append_non_entry
  isCurrentSnapshot_append_non_st getLocalState_fst getLocalState_snd run_bind_pure_val
  getLocalState_append_stEntry_ne_or_old logSkippedKeysTr_le decSkippedTr_length decTailTr_length)

/-- `TRRecvFreshAll` holds on the initial setup trace since `setupTrace r₀` stores no `TRState`
snapshots. -/
theorem trRecvFreshAll_nil (r₀ : ProtocolSetup) : TRRecvFreshAll r₀ [] := fun q stateIdx st _ hst _ =>
  False.elim (RecvHistStep2.traceStatesP_at?_st
    (RecvHistStep2.traceStatesP_setupTrace (P := fun _ => False) r₀) (at?_of_getLocalState_rfb1 hst))

/-- Trace-indexed form of `TRRecvFreshAll`. -/
@[expose] def TRRecvFreshAllAt (r₀ : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ q stateIdx st, (q = r₀.alice ∨ q = r₀.bob) →
    ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run tr).1 = some st →
    isCurrentSnapshot tr stateIdx = true →
    TRRecvCountersFresh tr q st ∧ TRSkippedRIdxChainRel tr q st

private theorem trRecvCountersFresh_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E) (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    {p : Participant} {st : TRState} (h : TRRecvCountersFresh tr p st) :
    TRRecvCountersFresh (tr.append e) p st :=
  trRecvCountersFresh_of_imp (fun _ _ _ _ _ i hev => (eventLoggedAt_append_non_tr_rfb1 tr e hnone _ i).mp hev)
    (fun _ _ _ _ _ i hev => (eventLoggedAt_append_non_tr_rfb1 tr e hnone _ i).mp hev) h

private theorem trSkippedRIdxChainRel_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E) (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    {p : Participant} {st : TRState} (h : TRSkippedRIdxChainRel tr p st) :
    TRSkippedRIdxChainRel (tr.append e) p st :=
  trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ i hev => (eventLoggedAt_append_non_tr_rfb1 tr e hnone _ i).mp hev) h

theorem trRecvFreshAllAt_append_non {E : Type} [ExecTraceTypes.Has E] {r₀ : ProtocolSetup} {tr : ExecTrace} (e : E)
    (hnone_st : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (hnone_tr : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : TRRecvFreshAllAt r₀ tr) : TRRecvFreshAllAt r₀ (tr.append e) := fun q stateIdx st hq hget hcur => by
  rw [getLocalState_fst, at?_append_non_entry _ e hnone_st, ← getLocalState_fst] at hget
  rw [isCurrentSnapshot_append_non_st _ e hnone_st] at hcur
  obtain ⟨hcf, hsk⟩ := h q stateIdx st hq hget hcur
  exact ⟨trRecvCountersFresh_append_non e hnone_tr hcf, trSkippedRIdxChainRel_append_non e hnone_tr hsk⟩

/-! ## `decSkippedTr`, `decTailTr`, and `enc7` Current-Snapshot Helpers -/

private theorem isCurrentSnapshot_of_mk_reachable {tr T : ExecTrace} {me : Participant}
    {stateIdx mkIdx rIdx : Nat} {st : TRState} {s : SessionInfo} {dir : KeyDir}
    {seed pqSalt : DY.Bytes} {n : UInt32}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hle : tr ≤ T) (hlen : tr.length ≤ mkIdx)
    (hlog : T.EventLoggedAt (TREvent.MessageKey s dir seed pqSalt n rIdx stateIdx) mkIdx)
    (hreach : T.Reachable reachability) :
    isCurrentSnapshot tr stateIdx = true := by
  have hat_st := at?_of_getLocalState_rfb1 hst
  have hplt : stateIdx < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr stateIdx; rw [hat_st] at this; exact this
  exact isCurrentSnapshot_of_isCurrentSnapshotBefore hle hlen hplt
    (messageKeyCurrentInv_reachable hreach s dir seed pqSalt n rIdx stateIdx mkIdx hlog (by omega))

theorem isCurrentSnapshot_of_decSkippedTr_reachable
    {tr : ExecTrace} {me : Participant} {stateIdx skIdx rIdx srcIdx : Nat}
    {st : TRState} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hreach : (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).Reachable
      reachability) :
    isCurrentSnapshot tr stateIdx = true := by
  let tr2 := ((tr.append (⟨key⟩ : Network.ExecEntryT)).append
    (⟨TREvent.SkippedKeyUsed (st.sessionInfo me) skIdx⟩ : TREntry)).append
    (⟨TREvent.Received me st.peer pk n ptTerm⟩ : TREntry)
  exact isCurrentSnapshot_of_mk_reachable (mkIdx := tr2.length) hst (by unfold decSkippedTr; dy_le)
    (Trace.length_le _ _ (by dy_le))
    (by rw [DY.Trace.EventLoggedAt_eq_1]; unfold decSkippedTr; dsimp only
        rw [at?_append_non_entry _ _ rfl]; exact Trace.at?_append tr2 _) hreach

theorem isCurrentSnapshot_of_decTailTr_reachable
    {tr tr_pre : ExecTrace} {me : Participant} {stateIdx : Nat}
    {st₀ st1 : TRState} {c c' : RecvChain} {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hle_pre : tr ≤ tr_pre)
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st₀)
    (hreach : (decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).Reachable reachability) :
    isCurrentSnapshot tr stateIdx = true := by
  let tr_rcv := (logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre).append (⟨TREvent.Received me st1.peer pk n ptTerm⟩ : TREntry)
  have hle_sk := logSkippedKeysTr_le (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index (n.toNat - c.index.toNat) tr_pre
  have hle_tail := decTailTr_le_rfb1 tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n
  exact isCurrentSnapshot_of_mk_reachable (mkIdx := tr_rcv.length) hst (Trace.le_trans _ _ _ hle_pre hle_tail)
    (Trace.length_le _ _ (Trace.le_trans _ _ _ hle_pre (Trace.le_trans _ _ _ hle_sk (Trace.append_le _ _))))
    (by rw [DY.Trace.EventLoggedAt_eq_1]; unfold decTailTr; dsimp only
        rw [at?_append_non_entry _ _ rfl]; exact Trace.at?_append tr_rcv _) hreach

private theorem isCurrentSnapshot_of_enc7_reachable
    {tr : ExecTrace} {p : Participant} {stateIdx ptLen coinsLen rIdx : Nat}
    {st st' : TRState} {key pqSalt seed ptTerm msgOut pk : DY.Bytes} {n : UInt32}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st) (hreach :
      (let tr4 := (((tr.append (⟨ptLen⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
        (⟨key⟩ : DY.Network.ExecEntryT)).append
        (⟨TREvent.Sent p st.peer pk n ptTerm⟩ : TREntry)
      (((tr4.append (⟨TREvent.MessageKey (st.sessionInfo p) .sender seed pqSalt n rIdx stateIdx⟩ : TREntry)).append
        (⟨⟨p, st'⟩⟩ : StEntry)).append
        (⟨msgOut⟩ : DY.Network.ExecEntryT))).Reachable reachability) :
    isCurrentSnapshot tr stateIdx = true := by
  let tr4 := (((tr.append (⟨ptLen⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
    (⟨key⟩ : DY.Network.ExecEntryT)).append
    (⟨TREvent.Sent p st.peer pk n ptTerm⟩ : TREntry)
  exact isCurrentSnapshot_of_mk_reachable (mkIdx := tr4.length) hst (by dy_le) (Trace.length_le _ _ (by dy_le))
    (by rw [DY.Trace.EventLoggedAt_eq_1]; dsimp only
        rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]; exact Trace.at?_append tr4 _) hreach

/-! ## Generic Step Frame and Monadic Helpers -/

private theorem trRecvFreshAllAt_of_step {r₀ : ProtocolSetup} {tr T : ExecTrace}
    {p : Participant} {st' : TRState} {k : Nat} (hFreshAll : TRRecvFreshAllAt r₀ tr)
    (hle : tr ≤ T) (hTlen : T.length = k + 1) (hk_at : (T.at? k : Option StEntry) = some ⟨⟨p, st'⟩⟩)
    (hlt_at : ∀ j < k, (T.at? j : Option StEntry) = (tr.at? j : Option StEntry))
    (hnew : (p = r₀.alice ∨ p = r₀.bob) → TRRecvCountersFresh T p st' ∧ TRSkippedRIdxChainRel T p st')
    (hold : ∀ q (s : TRState), (p ≠ q ∨ st'.initiator ≠ s.initiator) → (∀ seed' pqSalt' n' r' pIdx' i,
        T.EventLoggedAt (TREvent.MessageKey (s.sessionInfo q) .receiver seed' pqSalt' n' r' pIdx') i →
        tr.EventLoggedAt (TREvent.MessageKey (s.sessionInfo q) .receiver seed' pqSalt' n' r' pIdx') i) ∧
      (∀ pk' n' seed' r' src' i, T.EventLoggedAt (TREvent.SkippedKeyStored (s.sessionInfo q) pk' n' seed' r' src') i →
        tr.EventLoggedAt (TREvent.SkippedKeyStored (s.sessionInfo q) pk' n' seed' r' src') i)) :
    TRRecvFreshAllAt r₀ T := fun q j s hq_mem hget hcurj => by
  have hget' := at?_of_getLocalState_rfb1 hget
  have hjlt : j < T.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) T j; rw [hget'] at this; exact this
  by_cases hjk : j = k
  · subst hjk; rw [hk_at] at hget'
    injection hget' with h1; injection h1 with h2; injection h2 with hqp hs_eq
    subst hqp; subst hs_eq; exact hnew hq_mem
  · have hjk_lt : j < k := by omega
    have hj_tr : (tr.at? j : Option StEntry) = some ⟨⟨q, s⟩⟩ := (hlt_at j hjk_lt).symm.trans hget'
    have hjlt₀ : j < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr j; rw [hj_tr] at this; exact this
    obtain ⟨hcf_q, hrel_q⟩ := hFreshAll q j s hq_mem (by rw [getLocalState_fst_rfb1, hj_tr]; simp)
      (isCurrentSnapshot_of_le_rfb1 hle hjlt₀ hcurj)
    obtain ⟨hmk, hsk⟩ := hold q s (part_or_init_ne_of_current_rfb1 hcurj hget' hk_at hjk_lt)
    exact ⟨trRecvCountersFresh_of_imp hmk hsk hcf_q, trSkippedRIdxChainRel_of_imp hsk hrel_q⟩

private theorem trRecvCountersFresh_append_trEntry_other_fsi {tr : ExecTrace} {ev : TREvent}
    {p : Participant} {st : TRState}
    (hNoMK : ∀ seed pqSalt n r pIdx, ev ≠ TREvent.MessageKey (st.sessionInfo p) .receiver seed pqSalt n r pIdx)
    (hNoSK : ∀ pk n seed r srcIdx, ev ≠ TREvent.SkippedKeyStored (st.sessionInfo p) pk n seed r srcIdx)
    (hFresh : TRRecvCountersFresh tr p st) :
    TRRecvCountersFresh (tr.append (⟨ev⟩ : TREntry)) p st :=
  trRecvCountersFresh_of_imp
    (fun _ _ _ _ _ i hl => ((eventLoggedAt_append_trEntry_iff_rfb1 tr ⟨ev⟩ _ i).mp hl).elim id fun ⟨_, h⟩ => False.elim (hNoMK _ _ _ _ _ h))
    (fun _ _ _ _ _ i hl => ((eventLoggedAt_append_trEntry_iff_rfb1 tr ⟨ev⟩ _ i).mp hl).elim id fun ⟨_, h⟩ => False.elim (hNoSK _ _ _ _ _ h))
    hFresh

private theorem guard_snd_fsi (p : Prop) [Decidable p] (tr : ExecTrace) :
    ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard; split <;> simp only [Traceful.run_pure, Traceful.run_failure]

private theorem guardTrace_snd_fsi (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((guardTrace p).run tr).2.val = tr := by unfold guardTrace; simp only [Traceful.run_mk]

private theorem receiveMessage_snd_fsi (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, RecvHistStep2.run_bind_snd]
  have hge : ((DY.getEntry idx : Traceful DY.Network.ExecEntryT).run tr).2.val = tr := by
    rw [DY.getEntry_eq_1, Traceful.run_mk]
  rcases ((DY.getEntry idx : Traceful DY.Network.ExecEntryT).run tr).1 <;> simp only [Traceful.run_pure, hge]

private theorem receiveSignalMsg_snd_fsi (msgIdx : Nat) (tr : ExecTrace) :
    ((receiveSignalMsg msgIdx).run tr).2.val = tr :=
  _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd msgIdx tr

private theorem verifyMacAndDecrypt_snd_fsi (st : TRState) (msg : TRSignalMsg)
    (pqSalt seed : DY.Bytes) (tr : ExecTrace) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr := by
  unfold verifyMacAndDecrypt; rw [RecvHistStep2.run_bind_snd, guard_snd_fsi]
  rcases ((_root_.guard _ : Traceful Unit).run tr).1 with _ | ⟨⟩
  · rfl
  · dsimp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift]; rw [Traceful.run_mk]

private theorem genRand_run_fsi (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n).run tr).1 = some (randTerm tr.length n) ∧
    ((DY.Random.genRand n).run tr).2.val = tr.append (⟨n⟩ : DY.Random.ExecEntryT) := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, randTerm, and_self]

private theorem sendMessage_run_fsi (msg : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage msg).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage msg).run tr).2.val = tr.append (⟨msg⟩ : DY.Network.ExecEntryT) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk, and_self]

private theorem logEvent_run_fsi (ev : TREvent) (tr : ExecTrace) : ((ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((ProtocolEvent.logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : TREntry) := by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, and_self]

/-! ## `Move.decryptSkipped` Freshness Preservation -/

private theorem eventLoggedAt_decSkippedTr_skippedKeyStored_fsi
    {tr : ExecTrace} {q : Participant} {stateIdx skIdx rIdx srcIdx : Nat}
    {st1 : TRState} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {sinfo : SessionInfo} {pk' : DY.Bytes} {n' : UInt32} {seed' : DY.Bytes} {r' src' i : Nat} :
    (decSkippedTr tr q stateIdx skIdx rIdx srcIdx st1 pk seed key pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.SkippedKeyStored sinfo pk' n' seed' r' src') i ↔
    tr.EventLoggedAt (TREvent.SkippedKeyStored sinfo pk' n' seed' r' src') i := by
  unfold decSkippedTr; dsimp only
  rw [eventLoggedAt_append_non_tr_rfb1 _ _ rfl, eventLoggedAt_append_trEntry_iff_rfb1,
      eventLoggedAt_append_trEntry_iff_rfb1, eventLoggedAt_append_trEntry_iff_rfb1,
      eventLoggedAt_append_non_tr_rfb1 _ _ rfl]
  constructor
  · rintro (((h | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> first | exact h | nomatch h
  · intro h; exact .inl (.inl (.inl h))

private theorem eventLoggedAt_decSkippedTr_messageKey_fsi
    {tr : ExecTrace} {q : Participant} {stateIdx skIdx rIdx srcIdx : Nat}
    {st1 : TRState} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {s : SessionInfo} {dir : KeyDir} {seed' pqSalt' : DY.Bytes} {n' : UInt32} {r' pIdx' i : Nat}
    (hlog : (decSkippedTr tr q stateIdx skIdx rIdx srcIdx st1 pk seed key pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.MessageKey s dir seed' pqSalt' n' r' pIdx') i) :
    tr.EventLoggedAt (TREvent.MessageKey s dir seed' pqSalt' n' r' pIdx') i ∨ s = st1.sessionInfo q := by
  unfold decSkippedTr at hlog; dsimp only at hlog
  rw [eventLoggedAt_append_non_tr_rfb1 _ _ rfl, eventLoggedAt_append_trEntry_iff_rfb1,
      eventLoggedAt_append_trEntry_iff_rfb1, eventLoggedAt_append_trEntry_iff_rfb1,
      eventLoggedAt_append_non_tr_rfb1 _ _ rfl] at hlog
  rcases hlog with (((h | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩)
  · exact .inl h
  · nomatch h
  · nomatch h
  · injection h with hs; exact .inr hs.symm

private theorem trRecvCountersFresh_decSkippedTr_spqr_fsi
    {tr : ExecTrace} {p : Participant} {stateIdx skIdx rIdx srcIdx : Nat}
    {st : TRState} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32} (hFresh : TRRecvCountersFresh tr p st)
    (hsk : tr.EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo p) pk n seed rIdx srcIdx) skIdx) :
    TRRecvCountersFresh (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) p
      { st with spqr := spqr' } := by
  change TRRecvCountersFresh (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) p st
  unfold decSkippedTr; dsimp only
  have h3 : TRRecvCountersFresh (((tr.append (⟨key⟩ : Network.ExecEntryT)).append
      (⟨TREvent.SkippedKeyUsed (st.sessionInfo p) skIdx⟩ : TREntry)).append
      (⟨TREvent.Received p st.peer pk n ptTerm⟩ : TREntry)) p st :=
    trRecvCountersFresh_append_trEntry_other_fsi (fun _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ h => by nomatch h)
      (trRecvCountersFresh_append_trEntry_other_fsi (fun _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ h => by nomatch h)
        (trRecvCountersFresh_append_non _ rfl hFresh))
  rcases h3 with ⟨hF1, hF2a, hF2b, hF3, hF4⟩
  rcases hFresh with ⟨hF1_0, _, hF2b_0, _, _⟩
  refine trRecvCountersFresh_append_non _ rfl ⟨?_, ?_, ?_, hF3, hF4⟩
  · intro c hc; refine ⟨fun _ _ _ _ i hl => ?_, fun _ _ _ _ i hl => ?_⟩
    · rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, heq⟩
      · exact (hF1 c hc).1 _ _ _ _ i h
      · injection heq with _ _ hs hp hn hr _; subst hs hp hn hr; exact (hF1_0 c hc).2 pk n seed srcIdx skIdx hsk
    · rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, h⟩
      · exact (hF1 c hc).2 _ _ _ _ i h
      · nomatch h
  · intro _ _ _ _ _ i hl
    rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, heq⟩
    · exact hF2a _ _ _ _ _ i h
    · injection heq with _ _ _ _ _ hr _; subst hr; exact hF2b_0 pk n seed rIdx srcIdx skIdx hsk
  · intro _ _ _ _ _ i hl
    rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, h⟩
    · exact hF2b _ _ _ _ _ i h
    · nomatch h

theorem trRecvFreshAllAt_decSkippedTr
    {r₀ : ProtocolSetup} {tr : ExecTrace} {p : Participant}
    {stateIdx skIdx rIdx srcIdx : Nat}
    {st : TRState} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32} (hFreshAll : TRRecvFreshAllAt r₀ tr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hsk : tr.EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo p) pk n seed rIdx srcIdx) skIdx)
    (hreach : (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).Reachable
      reachability) :
    TRRecvFreshAllAt r₀ (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) := by
  have hcur := isCurrentSnapshot_of_decSkippedTr_reachable hst hreach
  refine trRecvFreshAllAt_of_step hFreshAll (by unfold decSkippedTr; dy_le) (decSkippedTr_length ..)
    (by unfold decSkippedTr; dsimp only
        have hm : tr.length + 4 = ((((tr.append (⟨key⟩ : Network.ExecEntryT)).append
            (⟨TREvent.SkippedKeyUsed (st.sessionInfo p) skIdx⟩ : TREntry)).append
            (⟨TREvent.Received p st.peer pk n ptTerm⟩ : TREntry)).append
            (⟨TREvent.MessageKey (st.sessionInfo p) .receiver seed pqSalt n rIdx stateIdx⟩ : TREntry)).length := by
          simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        rw [hm]; exact Trace.at?_append _ _)
    (fun j hj => by
      unfold decSkippedTr; dsimp only
      rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
          at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
          at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl])
    (fun hq => let ⟨hcf, hrel⟩ := hFreshAll p stateIdx st hq hst hcur
      ⟨trRecvCountersFresh_decSkippedTr_spqr_fsi hcf hsk,
       trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ _ h => eventLoggedAt_decSkippedTr_skippedKeyStored_fsi.mp h) hrel⟩)
    (fun q s hpi =>
      ⟨fun _ _ _ _ _ _ hl => (eventLoggedAt_decSkippedTr_messageKey_fsi hl).elim id
          (fun h => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h)),
       fun _ _ _ _ _ _ hl => eventLoggedAt_decSkippedTr_skippedKeyStored_fsi.mp hl⟩)

theorem trRecvFreshAllAt_decryptSkipped_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hreach : ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr).Reachable
      reachability)
    (hFreshAll : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr) := by
  revert hreach; unfold Move.next Move.act; rw [run_bind_pure_val]; unfold messageDecryptSkipped
  rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · exact fun _ => hFreshAll
  · dsimp only; rw [RecvHistStep2.run_bind_snd, receiveSignalMsg_snd_fsi]
    rcases ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
    · exact fun _ => hFreshAll
    · dsimp only; rw [RecvHistStep2.run_bind_snd, show ((DY.getEntry skIdx : Traceful TREntry).run tr).1 =
        (tr.at? skIdx : Option TREntry) by rw [DY.getEntry_eq_1, Traceful.run_mk],
        show ((DY.getEntry skIdx : Traceful TREntry).run tr).2.val = tr by rw [DY.getEntry_eq_1, Traceful.run_mk]]
      rcases hsk : (tr.at? skIdx : Option TREntry) with _ | e
      · exact fun _ => hFreshAll
      · rcases e with ⟨ev⟩; dsimp only; cases ev with
        | SkippedKeyStored s pk n seed rIdx srcIdx =>
          dsimp only; rw [RecvHistStep2.run_bind_snd, guard_snd_fsi]
          by_cases hg : s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧ (TripleRatchet.findRecvChain st.toDRState.recv pk).isSome = true
          · rcases hg with ⟨rfl, rfl, rfl, hfc⟩
            rw [show ((_root_.guard _ : Traceful Unit).run tr).1 = some () by simp [_root_.guard, hfc, Traceful.run_pure]]
            dsimp only; rw [RecvHistStep2.run_bind_snd, guardTrace_snd_fsi]
            rcases ((guardTrace _).run tr).1 with _ | ⟨⟩
            · exact fun _ => hFreshAll
            · dsimp only; rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
              · rw [Traceful.run_failure]; exact fun _ => hFreshAll
              · dsimp only; rw [RecvHistStep2.run_bind_snd, (sendMessage_run_fsi key tr).1, (sendMessage_run_fsi key tr).2]
                have hFresh_k := trRecvFreshAllAt_append_non (⟨key⟩ : Network.ExecEntryT) rfl rfl hFreshAll
                dsimp only; rw [RecvHistStep2.run_bind_snd, receiveMessage_snd_fsi]
                rcases ((DY.Network.receiveMessage pqIdx).run _).1 with _ | pqSalt
                · exact fun _ => hFresh_k
                · dsimp only; rw [RecvHistStep2.run_bind_snd, verifyMacAndDecrypt_snd_fsi]
                  rcases ((verifyMacAndDecrypt st msg pqSalt seed).run _).1 with _ | ptTerm
                  · exact fun _ => hFresh_k
                  · dsimp only; unfold logMessageKeyAndStore
                    simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
                      Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
                    exact fun hreach => trRecvFreshAllAt_decSkippedTr hFreshAll hst (by rwa [DY.Trace.EventLoggedAt_eq_1]) hreach
          · rw [show ((_root_.guard _ : Traceful Unit).run tr).1 = none by simp [_root_.guard, hg, Traceful.run_failure]]
            exact fun _ => hFreshAll
        | _ => dsimp only; rw [Traceful.run_failure]; exact fun _ => hFreshAll

theorem trRecvFreshAll_snoc_decryptSkipped
    {r₀ : ProtocolSetup} {ms : List Move} {me : Participant}
    {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool} (hreach : (runTraceMoves r₀
      (ms ++ [Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped])).Reachable
      reachability)
    (hFreshAll : TRRecvFreshAll r₀ ms) :
    TRRecvFreshAll r₀ (ms ++ [Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc] at hreach ⊢
  exact trRecvFreshAllAt_decryptSkipped_next hreach hFreshAll

/-! ## `Move.decrypt` Freshness Preservation -/

theorem trRecvFreshAllAt_decTailTr_noRatchet
    {r₀ : ProtocolSetup} {tr : ExecTrace} {p : Participant} {stateIdx : Nat}
    {st : TRState} {c c' : RecvChain} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hFreshAll : TRRecvFreshAllAt r₀ tr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hNodupRk : (st.recv.map RecvChain.ratchetKey).Nodup) (hfind : findRecvChain st.recv pk = some c)
    (hcons : consumeMessageKey c n = some (seed, c'))
    (hreach : (decTailTr (tr.append (⟨key⟩ : Network.ExecEntryT)) p stateIdx st c c'
      pk seed pqSalt ptTerm spqr' n).Reachable reachability) :
    TRRecvFreshAllAt r₀ (decTailTr (tr.append (⟨key⟩ : Network.ExecEntryT)) p stateIdx st c c'
        pk seed pqSalt ptTerm spqr' n) := by
  have hcur := isCurrentSnapshot_of_decTailTr_reachable (Trace.append_le tr _) hst hreach
  have hle_tail := decTailTr_le_rfb1 (tr.append (⟨key⟩ : Network.ExecEntryT)) p stateIdx st c c' pk seed pqSalt ptTerm spqr' n
  refine trRecvFreshAllAt_of_step hFreshAll (Trace.le_trans _ _ _ (Trace.append_le tr _) hle_tail) (decTailTr_length ..)
    (at?_stEntry_decTailTr_last_rfb1 ..)
    (fun j hj => by rw [at?_stEntry_decTailTr_lt_rfb1 _ _ _ _ _ _ _ _ _ _ _ _ hj, at?_append_non_entry _ _ rfl])
    (fun hq => by
      obtain ⟨hcf₀, hrel₀⟩ := hFreshAll p stateIdx st hq hst hcur
      have hcf_pre := trRecvCountersFresh_append_non (⟨key⟩ : Network.ExecEntryT) rfl hcf₀
      have hrel_pre := trSkippedRIdxChainRel_append_non (⟨key⟩ : Network.ExecEntryT) rfl hrel₀
      have hc_mem := List.mem_of_find?_eq_some hfind
      have hprops := consumeMessageKey_props hcons
      have hrk : c.ratchetKey = pk := beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hfind)
      refine ⟨trRecvCountersFresh_decTailTr_consumeMessageKey hcf_pre hc_mem hNodupRk hcons (consumeMessageKey_counter_lt_rfb1 hcons), ?_⟩
      change TRSkippedRIdxChainRel (decTailTr _ p stateIdx st c c' pk seed pqSalt ptTerm spqr' n) p _
      rw [← hrk]; exact trSkippedRIdxChainRel_decTailTr_existing hcf_pre hrel_pre hc_mem hprops.2.1 hprops.2.2.1)
    (fun q s hpi =>
      ⟨fun _ _ _ _ _ _ hl => (eventLoggedAt_decTailTr_messageKey_rfb1 hl).elim
          (fun h => (eventLoggedAt_append_non_tr_rfb1 _ _ rfl _ _).mp h)
          (fun ⟨h, _⟩ => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h)),
       fun _ _ _ _ _ _ hl => (eventLoggedAt_decTailTr_skippedKeyStored_rfb1 hl).elim
          (fun h => (eventLoggedAt_append_non_tr_rfb1 _ _ rfl _ _).mp h)
          (fun ⟨_, _, h, _⟩ => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h))⟩)

theorem trRecvFreshAllAt_decTailTr_ratchet
    {r₀ : ProtocolSetup} {tr : ExecTrace} {p : Participant} {stateIdx : Nat}
    {st : TRState} {c' : RecvChain} {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hFreshAll : TRRecvFreshAllAt r₀ tr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hNodupRk : (st.recv.map RecvChain.ratchetKey).Nodup) (hfind : findRecvChain st.recv pk = none)
    (hcons : consumeMessageKey (trDhRatchetState st pk tr.length).2 n = some (seed, c'))
    (hreach : (decTailTr (decRatchetPreTr tr p (trDhRatchetState st pk tr.length).1 pk key)
      p stateIdx (trDhRatchetState st pk tr.length).1 (trDhRatchetState st pk tr.length).2 c'
      pk seed pqSalt ptTerm spqr' n).Reachable reachability) :
    TRRecvFreshAllAt r₀ (decTailTr (decRatchetPreTr tr p (trDhRatchetState st pk tr.length).1 pk key)
        p stateIdx (trDhRatchetState st pk tr.length).1 (trDhRatchetState st pk tr.length).2 c'
        pk seed pqSalt ptTerm spqr' n) := by
  let st1 := (trDhRatchetState st pk tr.length).1
  let c := (trDhRatchetState st pk tr.length).2
  have hcur := isCurrentSnapshot_of_decTailTr_reachable (decRatchetPreTr_le_rfb1 tr p st1 pk key) hst hreach
  have hle_pre := decRatchetPreTr_le_rfb1 tr p st1 pk key
  have hle_tail := decTailTr_le_rfb1 (decRatchetPreTr tr p st1 pk key) p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n
  refine trRecvFreshAllAt_of_step hFreshAll (Trace.le_trans _ _ _ hle_pre hle_tail) (decTailTr_length ..)
    (at?_stEntry_decTailTr_last_rfb1 ..)
    (fun j hj => by rw [at?_stEntry_decTailTr_lt_rfb1 _ _ _ _ _ _ _ _ _ _ _ _ hj, at?_stEntry_decRatchetPreTr_rfb1])
    (fun hq => by
      obtain ⟨hcf₀, hrel₀⟩ := hFreshAll p stateIdx st hq hst hcur
      have hrk' := consumeMessageKey_ratchetKey_rfb1 hcons
      refine ⟨trRecvCountersFresh_decTailTr_ratchet_consumeMessageKey hcf₀ hNodupRk hfind hcons (consumeMessageKey_counter_lt_rfb1 hcons),
        trSkippedRIdxChainRel_ratchet hcf₀ hrel₀ hrk' rfl ((consumeMessageKey_rIdx_eq_rfb1 hcons).trans rfl) rfl fun d hd => ?_⟩
      rcases mem_setRecvChain_iff_of_nodup_rfb1 hd hrk' with h | ⟨hd1, hdc⟩
      · exact .inl h
      · exact (mem_trDhRatchetState_recv hd1).elim .inr fun h => absurd h hdc)
    (fun q s hpi =>
      ⟨fun _ _ _ _ _ _ hl => (eventLoggedAt_decTailTr_messageKey_rfb1 hl).elim
          eventLoggedAt_decRatchetPreTr_messageKey_rfb1 (fun ⟨h, _⟩ => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h)),
       fun _ _ _ _ _ _ hl => (eventLoggedAt_decTailTr_skippedKeyStored_rfb1 hl).elim
          eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 (fun ⟨_, _, h, _⟩ => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h))⟩)

theorem trRecvFreshAllAt_decrypt_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool} (hNodup : ∀ st,
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st →
      (st.recv.map RecvChain.ratchetKey).Nodup)
    (hreach : ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr).Reachable reachability)
    (hFreshAll : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) := by
  revert hreach; unfold Move.next Move.act; rw [run_bind_pure_val]
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · exact fun _ => hFreshAll
  · have hNodupRk := hNodup st hst
    dsimp only; rw [RecvHistStep2.run_bind_snd, receiveSignalMsg_snd_fsi]
    rcases ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
    · exact fun _ => hFreshAll
    · dsimp only; rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c
      · cases hlow : x25519LowOrder msg.ratchetKey
        · obtain ⟨hens1, hens2⟩ := RecvDec.ensureReceiverChain_run_ratchet tr hfind hlow
          let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
          let c := (trDhRatchetState st msg.ratchetKey tr.length).2
          let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
          have hFresh_r := trRecvFreshAllAt_append_non (⟨32⟩ : DY.Random.ExecEntryT) rfl rfl hFreshAll
          rw [RecvHistStep2.run_bind_snd, hens1, hens2]; dsimp only
          rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
          · rw [Traceful.run_failure]; exact fun _ => hFresh_r
          · dsimp only; rcases Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
            · rw [Traceful.run_failure]; exact fun _ => hFresh_r
            · dsimp only; rw [RecvHistStep2.run_bind_snd, (sendMessage_run_fsi key tr_r).1, (sendMessage_run_fsi key tr_r).2]
              have hFresh_rk := trRecvFreshAllAt_append_non (⟨key⟩ : Network.ExecEntryT) rfl rfl hFresh_r
              dsimp only; rw [RecvHistStep2.run_bind_snd, receiveMessage_snd_fsi]
              rcases ((DY.Network.receiveMessage pqIdx).run _).1 with _ | pqSalt
              · exact fun _ => hFresh_rk
              · dsimp only; rw [RecvHistStep2.run_bind_snd, verifyMacAndDecrypt_snd_fsi]
                rcases ((verifyMacAndDecrypt st1 msg pqSalt seed).run _).1 with _ | ptTerm
                · exact fun _ => hFresh_rk
                · dsimp only; simp only [↓reduceIte]
                  rw [RecvHistStep2.run_bind_snd, (logEvent_run_fsi _ _).1, (logEvent_run_fsi _ _).2]; dsimp only
                  rw [RecvHistStep2.run_bind_snd, (logEvent_run_fsi _ _).1, (logEvent_run_fsi _ _).2]; dsimp only
                  obtain ⟨hsk1, hsk2⟩ := RecvDec.logSkippedKeys_run (st1.sessionInfo me) msg.ratchetKey
                    c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
                    (decRatchetPreTr tr me st1 msg.ratchetKey key)
                  have hpre : (((tr_r.append (⟨key⟩ : Network.ExecEntryT)).append
                      (⟨TREvent.DHRatchet me st1.peer msg.ratchetKey (DY.DiffieHellman.dhPk st1.dhs)⟩ : TREntry)).append
                      (⟨TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2)⟩ : TREntry)) =
                      decRatchetPreTr tr me st1 msg.ratchetKey key := rfl
                  rw [hpre, RecvHistStep2.run_bind_snd, hsk1, hsk2]; dsimp only; unfold logMessageKeyAndStore
                  simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
                    Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
                  exact fun hreach => trRecvFreshAllAt_decTailTr_ratchet hFreshAll hst hNodupRk hfind hcons hreach
        · have hens_fail : ((ensureReceiverChain st msg.ratchetKey).run tr).1 = none ∧
              ((ensureReceiverChain st msg.ratchetKey).run tr).2.val = tr := by
            sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
            unfold DY.Libsignal.TripleRatchet.recvChainFor TRState.toDRState
            dsimp only; rw [hfind]; simp only [hlow, ↓reduceIte, Traceful.run_failure, and_self]
          rw [RecvHistStep2.run_bind_snd, hens_fail.1, hens_fail.2]; exact fun _ => hFreshAll
      · obtain ⟨hens1, hens2⟩ := RecvDec.ensureReceiverChain_run_noRatchet tr hfind
        rw [RecvHistStep2.run_bind_snd, hens1, hens2]; dsimp only
        rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
        · rw [Traceful.run_failure]; exact fun _ => hFreshAll
        · dsimp only; rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
          · rw [Traceful.run_failure]; exact fun _ => hFreshAll
          · dsimp only; rw [RecvHistStep2.run_bind_snd, (sendMessage_run_fsi key tr).1, (sendMessage_run_fsi key tr).2]
            have hFresh_k := trRecvFreshAllAt_append_non (⟨key⟩ : Network.ExecEntryT) rfl rfl hFreshAll
            dsimp only; rw [RecvHistStep2.run_bind_snd, receiveMessage_snd_fsi]
            rcases ((DY.Network.receiveMessage pqIdx).run _).1 with _ | pqSalt
            · exact fun _ => hFresh_k
            · dsimp only; rw [RecvHistStep2.run_bind_snd, verifyMacAndDecrypt_snd_fsi]
              rcases ((verifyMacAndDecrypt st msg pqSalt seed).run _).1 with _ | ptTerm
              · exact fun _ => hFresh_k
              · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hsk1, hsk2⟩ := RecvDec.logSkippedKeys_run (st.sessionInfo me) msg.ratchetKey
                  c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat) (tr.append (⟨key⟩ : Network.ExecEntryT))
                rw [RecvHistStep2.run_bind_snd, hsk1, hsk2]; dsimp only; unfold logMessageKeyAndStore
                simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
                  Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
                exact fun hreach => trRecvFreshAllAt_decTailTr_noRatchet hFreshAll hst hNodupRk hfind hcons hreach

theorem trRecvFreshAll_snoc_decrypt
    {r₀ : ProtocolSetup} {ms : List Move} {me : Participant}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool} (hNodup : ∀ st,
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st →
      (st.recv.map RecvChain.ratchetKey).Nodup)
    (hreach : (runTraceMoves r₀ (ms ++ [Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped])).Reachable
      reachability)
    (hFreshAll : TRRecvFreshAll r₀ ms) :
    TRRecvFreshAll r₀ (ms ++ [Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc] at hreach ⊢
  exact trRecvFreshAllAt_decrypt_next hNodup hreach hFreshAll

/-! ## `encrypt`, `encryptAbort`, `encryptFail`, and Exposure Freshness Preservation -/

theorem trRecvFreshAllAt_append_tr_other {r₀ : ProtocolSetup} {tr : ExecTrace} (ev : TREvent)
    (hNoMK : ∀ sinfo seed pqSalt n r pIdx, ev ≠ TREvent.MessageKey sinfo .receiver seed pqSalt n r pIdx)
    (hNoSK : ∀ sinfo pk n seed r srcIdx, ev ≠ TREvent.SkippedKeyStored sinfo pk n seed r srcIdx)
    (h : TRRecvFreshAllAt r₀ tr) : TRRecvFreshAllAt r₀ (tr.append (⟨ev⟩ : TREntry)) := fun q stateIdx st hq hget hcur => by
  rw [getLocalState_fst, at?_append_non_entry _ (⟨ev⟩ : TREntry) rfl, ← getLocalState_fst] at hget
  rw [isCurrentSnapshot_append_non_st _ (⟨ev⟩ : TREntry) rfl] at hcur
  obtain ⟨hcf, hsk⟩ := h q stateIdx st hq hget hcur
  exact ⟨trRecvCountersFresh_append_trEntry_other_fsi (hNoMK _) (hNoSK _) hcf,
    trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ i hl =>
      ((eventLoggedAt_append_trEntry_iff_rfb1 tr ⟨ev⟩ _ i).mp hl).elim id fun ⟨_, h⟩ => False.elim (hNoSK _ _ _ _ _ _ h)) hsk⟩

theorem trRecvFreshAllAt_append_store {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (st' : TRState)
    (hcf' : (p = r₀.alice ∨ p = r₀.bob) → TRRecvCountersFresh tr p st')
    (hsk' : (p = r₀.alice ∨ p = r₀.bob) → TRSkippedRIdxChainRel tr p st')
    (h : TRRecvFreshAllAt r₀ tr) : TRRecvFreshAllAt r₀ (tr.append (⟨⟨p, st'⟩⟩ : StEntry)) := fun q idx st_q hq hget hcur => by
  rcases getLocalState_append_stEntry_ne_or_old (tr := tr) (fun _ => rfl) p st' q idx st_q hget with ⟨rfl, _, rfl⟩ | hold
  · exact ⟨trRecvCountersFresh_append_non _ rfl (hcf' hq), trSkippedRIdxChainRel_append_non _ rfl (hsk' hq)⟩
  · have hlt : idx < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr idx; rw [at?_of_getLocalState_rfb1 hold] at this; exact this
    obtain ⟨hcf, hsk⟩ := h q idx st_q hq hold (isCurrentSnapshot_of_le_rfb1 (Trace.append_le tr _) hlt hcur)
    exact ⟨trRecvCountersFresh_append_non _ rfl hcf, trSkippedRIdxChainRel_append_non _ rfl hsk⟩

theorem trRecvFreshAllAt_encrypt_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (stateIdx coinsLen pqIdx : Nat)
    (wrap : Option (Nat × Nat) := none)
    (hreach : ((Move.encrypt p stateIdx coinsLen pqIdx wrap).next tr).Reachable reachability)
    (hFresh₀ : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.encrypt p stateIdx coinsLen pqIdx wrap).next tr) := by
  revert hreach; unfold Move.next Move.act; rw [run_bind_pure_val]; unfold messageEncrypt
  rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 with _ | st
  · exact fun _ => hFresh₀
  · dsimp only; rw [RecvHistStep2.run_bind_snd, guard_snd_fsi]
    rcases ((_root_.guard (st.ns ≠ TripleRatchet.u32Max) : Traceful Unit).run tr).1 with _ | ⟨⟩
    · exact fun _ => hFresh₀
    · dsimp only
      let tr1 := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      let tr2 := tr1.append (⟨coinsLen⟩ : DY.Random.ExecEntryT)
      let key := (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
      let tr3 := tr2.append (⟨key⟩ : DY.Network.ExecEntryT)
      have hFresh₃ : TRRecvFreshAllAt r₀ tr3 :=
        trRecvFreshAllAt_append_non _ rfl rfl (trRecvFreshAllAt_append_non _ rfl rfl (trRecvFreshAllAt_append_non _ rfl rfl hFresh₀))
      rw [RecvHistStep2.run_bind_snd, (genRand_run_fsi 32 tr).1, (genRand_run_fsi 32 tr).2]; dsimp only
      rw [RecvHistStep2.run_bind_snd, (genRand_run_fsi coinsLen tr1).1, (genRand_run_fsi coinsLen tr1).2]; dsimp only
      have htr1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rw [htr1, RecvHistStep2.run_bind_snd, (sendMessage_run_fsi key tr2).1, (sendMessage_run_fsi key tr2).2]; dsimp only
      rw [RecvHistStep2.run_bind_snd, receiveMessage_snd_fsi]
      rcases ((DY.Network.receiveMessage pqIdx).run tr3).1 with _ | pqSalt
      · exact fun _ => hFresh₃
      · dsimp only; unfold logMessageKeyAndStore
        simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.Network.sendMessage_eq_1,
          DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
        intro hreach
        have hcur := isCurrentSnapshot_of_enc7_reachable hst hreach
        let tr5 := (tr3.append
            (⟨TREvent.Sent p st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)⟩ : TREntry)).append
            (⟨TREvent.MessageKey (st.sessionInfo p) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx⟩ : TREntry)
        have hFresh₅ : TRRecvFreshAllAt r₀ tr5 := trRecvFreshAllAt_append_tr_other _
            (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h)
          (trRecvFreshAllAt_append_tr_other _ (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h) hFresh₃)
        have hget₅ : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr5).1 = some st := by
          rw [getLocalState_fst]; repeat rw [at?_append_non_entry _ _ rfl]
          rw [← getLocalState_fst]; exact hst
        have hcur₅ : isCurrentSnapshot tr5 stateIdx = true := by
          repeat rw [isCurrentSnapshot_append_non_st _ _ rfl]
          exact hcur
        exact trRecvFreshAllAt_append_non _ rfl rfl (trRecvFreshAllAt_append_store p _
          (fun hp => (hFresh₅ p stateIdx st hp hget₅ hcur₅).1)
          (fun hp => (hFresh₅ p stateIdx st hp hget₅ hcur₅).2) hFresh₅)

theorem trRecvFreshAll_snoc_encrypt_reach
    {r₀ : ProtocolSetup} {ms₁ : List Move} (p : Participant) (stateIdx coinsLen pqIdx : Nat)
    (wrap : Option (Nat × Nat) := none)
    (hreach : (runTraceMoves r₀ (ms₁ ++ [Move.encrypt p stateIdx coinsLen pqIdx wrap])).Reachable reachability)
    (h : TRRecvFreshAll r₀ ms₁) :
    TRRecvFreshAll r₀ (ms₁ ++ [Move.encrypt p stateIdx coinsLen pqIdx wrap]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc] at hreach ⊢
  exact trRecvFreshAllAt_encrypt_next p stateIdx coinsLen pqIdx wrap hreach h

theorem trRecvFreshAllAt_encryptAbort_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (stateIdx : Nat) (h : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.encryptAbort p stateIdx).next tr) := by
  unfold Move.next Move.act; rw [run_bind_pure_val]; unfold messageEncryptAbort
  rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 with _ | st
  · exact h
  · dsimp only; simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, Traceful.run_failure]
    exact trRecvFreshAllAt_append_non (⟨32⟩ : DY.Random.ExecEntryT) rfl rfl h

theorem trRecvFreshAll_snoc_encryptAbort
    {r₀ : ProtocolSetup} {ms₁ : List Move} (p : Participant) (stateIdx : Nat) (h : TRRecvFreshAll r₀ ms₁) :
    TRRecvFreshAll r₀ (ms₁ ++ [Move.encryptAbort p stateIdx]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc]; exact trRecvFreshAllAt_encryptAbort_next p stateIdx h

theorem trRecvFreshAll_snoc_encryptFail
    {r₀ : ProtocolSetup} {ms₁ : List Move} (p : Participant) (stateIdx coinsLen : Nat) (h : TRRecvFreshAll r₀ ms₁) :
    TRRecvFreshAll r₀ (ms₁ ++ [Move.encryptFail p stateIdx coinsLen]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc]; set tr := runTraceMoves r₀ ms₁
  unfold Move.next Move.act; dsimp only
  rw [RecvHistStep2.run_bind_snd, show (TripleRatchet.traceLength.run tr).1 = some tr.length by unfold TripleRatchet.traceLength; rw [Traceful.run_mk],
      show (TripleRatchet.traceLength.run tr).2.val = tr by unfold TripleRatchet.traceLength; rw [Traceful.run_mk]]
  dsimp only; rw [run_bind_pure_val]; unfold messageEncrypt; rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 with _ | st
  · exact h
  · dsimp only; rw [RecvHistStep2.run_bind_snd, guard_snd_fsi]
    rcases ((_root_.guard (st.ns ≠ TripleRatchet.u32Max) : Traceful Unit).run tr).1 with _ | ⟨⟩
    · exact h
    · dsimp only
      let tr1 := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      let tr2 := tr1.append (⟨coinsLen⟩ : DY.Random.ExecEntryT)
      let key := (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
      let tr3 := tr2.append (⟨key⟩ : DY.Network.ExecEntryT)
      have htr1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hnone : (tr3.at? (tr.length + 3) : Option DY.Network.ExecEntryT) = none :=
        at?_eq_none_of_le tr3 (by dsimp only [tr3, tr2, tr1]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
      rw [RecvHistStep2.run_bind_snd, (genRand_run_fsi 32 tr).1, (genRand_run_fsi 32 tr).2]; dsimp only
      rw [RecvHistStep2.run_bind_snd, (genRand_run_fsi coinsLen tr1).1, (genRand_run_fsi coinsLen tr1).2, htr1]; dsimp only
      rw [RecvHistStep2.run_bind_snd, (sendMessage_run_fsi key tr2).1, (sendMessage_run_fsi key tr2).2]; dsimp only
      rw [RecvHistStep2.run_bind_snd, show ((DY.Network.receiveMessage (tr.length + 3)).run tr3).1 = none by
        simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk, hnone], receiveMessage_snd_fsi]
      exact trRecvFreshAllAt_append_non _ rfl rfl (trRecvFreshAllAt_append_non _ rfl rfl (trRecvFreshAllAt_append_non _ rfl rfl h))

private theorem trRecvFreshAllAt_log_send_other {r₀ : ProtocolSetup} {tr : ExecTrace} (ev : TREvent) (b : DY.Bytes)
    (hNoMK : ∀ sinfo seed pqSalt n r pIdx, ev ≠ TREvent.MessageKey sinfo .receiver seed pqSalt n r pIdx)
    (hNoSK : ∀ sinfo pk n seed r srcIdx, ev ≠ TREvent.SkippedKeyStored sinfo pk n seed r srcIdx)
    (h : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((ProtocolEvent.logEvent ev >>= fun _ => DY.Network.sendMessage b).run tr).2.val := by
  simp only [logEvent_eq_1, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
  exact trRecvFreshAllAt_append_non (⟨b⟩ : DY.Network.ExecEntryT) rfl rfl
    (trRecvFreshAllAt_append_tr_other ev hNoMK hNoSK h)

theorem trRecvFreshAll_snoc_exposeKey
    {r₀ : ProtocolSetup} {ms₁ : List Move} (p : Participant) (stateIdx : Nat) (kc : KeyComponent)
    (h : TRRecvFreshAll r₀ ms₁) :
    TRRecvFreshAll r₀ (ms₁ ++ [Move.exposeKey p stateIdx kc]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc]; unfold Move.next Move.act; rw [run_bind_pure_val]
  unfold exposeKey; rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run _).1 with _ | st
  · exact h
  · cases kc with
    | ckr pk =>
      dsimp only; rcases findRecvChain st.recv pk with _ | c
      · rw [Traceful.run_failure]; exact h
      · simp only [logEvent_eq_1, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
          Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
        exact trRecvFreshAllAt_append_non (⟨_⟩ : DY.Network.ExecEntryT) rfl rfl
          (trRecvFreshAllAt_append_tr_other _ (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h) h)
    | _ => exact trRecvFreshAllAt_log_send_other _ _ (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h) h

theorem trRecvFreshAll_snoc_exposeSpqr
    {r₀ : ProtocolSetup} {ms₁ : List Move} (p : Participant) (stateIdx : Nat) (h : TRRecvFreshAll r₀ ms₁) :
    TRRecvFreshAll r₀ (ms₁ ++ [Move.exposeSpqr p stateIdx]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc]; unfold Move.next Move.act; rw [run_bind_pure_val]
  unfold exposeSpqr; rw [RecvHistStep2.run_bind_snd, getLocalState_snd]
  rcases ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run _).1 with _ | st
  · exact h
  · exact trRecvFreshAllAt_log_send_other _ _ (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h) h

theorem trRecvFreshAll_snoc_exposeSkipped
    {r₀ : ProtocolSetup} {ms₁ : List Move} (skIdx : Nat) (h : TRRecvFreshAll r₀ ms₁) :
    TRRecvFreshAll r₀ (ms₁ ++ [Move.exposeSkipped skIdx]) := by
  change TRRecvFreshAllAt r₀ _; rw [runTrace_snoc]; unfold Move.next Move.act; rw [run_bind_pure_val]
  unfold exposeSkipped; simp only [Traceful.run_bind, DY.getEntry_eq_1, Traceful.run_mk]
  split
  · simp only; split
    · simp only [Traceful.run_bind, guardTrace, Traceful.run_mk]; split
      · simp only [logEvent_eq_1, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
          Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
        exact trRecvFreshAllAt_append_non (⟨_⟩ : DY.Network.ExecEntryT) rfl rfl
          (trRecvFreshAllAt_append_tr_other _ (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h) h)
      · exact h
    · rw [Traceful.run_failure]; dsimp only; rw [Traceful.run_mk]; exact h
  · dsimp only; exact h

end Symbolic.Swarm.CREF.TR
