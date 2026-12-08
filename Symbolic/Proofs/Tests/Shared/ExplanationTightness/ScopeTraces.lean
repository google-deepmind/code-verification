/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.Adversary -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.DiffieHellman
import Symbolic.Specifications.Model.EquationalTheory.Kem
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

public section

set_option autoImplicit false

/-!
# Theorem 1 Corollary Premise Tightness Traces

Provides event-absence lemmas on the shared PQXDH compromise traces and defines the KCI witness
trace `trKCI` (`trIKA` extended with `compromiseIK "bob"`) for proving tightness of the premise
conjuncts of `HandshakeForwardSecrecy`, `HNDLResistance`, `SessionIndependence`,
`PeerAuthentication`, and `KCIResistance`.
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.ScopeTraces

open Symbolic.Proofs.DyWP.ComposedWP (append2_ev_at at?_mono evIdxOf evIdxOf_append_ev evIdxOf_append_ev_false eventLoggedAt_mono)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (advEkSk advForgedBobCt advForgedBobKeys
  advIkA advIkB advPqSk advPqskB advSetup advSpkB advSpkSk breakDHTr breakKEMTr compIkTr
  compIkTr_reach compPqTr compSpkTr forgedBobStartTr forgedBundlePrefix forgedPreKeyPrefix
  forgedPreKeyStage2 invertTr isBrokenDH isBrokenKEM isCompIK isCompIkOf isCompOPK isCompPQ
  isCompSPK logged_after_of_singleton trBrokenDHA trBrokenDHA_pre trBrokenDHB trBrokenDHB_pre
  trIKA trIKA_bobDone trIKA_compIK trIKA_pre trIKA_reach trIKB trIKB_pre trSPKB trSPKB_pre
  trThm7Case3_kem trThm7Case3_pq)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (evIdx evIdx_t4_false ikA ikB not_logged
  pqskB spkB t4 t4_facts t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvP aliceTr aliceTrOpt evIdxOf_aliceTrOpt_false)
open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys IsHandshakeBlock SessionStateExposed LoggedBefore
  SameOPK HandshakeAuthWasCompromised ResponderSessionAgreement)

private theorem evIdx_trIKA_nil {p : PQXDHEvent → Bool}
    (hc : p (.CompromisedIK "alice" (dhPk advIkA)) = false := by rfl)
    (hb : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.BobDone "bob" "alice" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trIKA p = [] := by
  dsimp only [evIdx, trIKA, trIKA_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ hc]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_trIKB_nil {p : PQXDHEvent → Bool}
    (hc : p (.CompromisedIK "bob" (dhPk advIkB)) = false := by rfl)
    (ha : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.AliceDone "alice" "bob" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trIKB p = [] := by
  dsimp only [evIdx, trIKB, aliceTr, trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ ha]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ hc]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_trSPKB_nil {p : PQXDHEvent → Bool}
    (hc : p (.CompromisedSPK "bob" (dhPk advSpkB)) = false := by rfl)
    (hb : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.BobDone "bob" "alice" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trSPKB p = [] := by
  dsimp only [evIdx, trSPKB, trSPKB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, compSpkTr, advSetup]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ hc]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_trBrokenDHA_nil {p : PQXDHEvent → Bool} (hc : p .BrokenDH = false := by rfl)
    (ha : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.AliceDone "alice" "bob" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trBrokenDHA p = [] := by
  dsimp only [evIdx, trBrokenDHA, aliceTr, trBrokenDHA_pre, forgedBundlePrefix, invertTr, breakDHTr, advSetup]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ ha]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ hc]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_trBrokenDHB_nil {p : PQXDHEvent → Bool} (hc : p .BrokenDH = false := by rfl)
    (hb : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.BobDone "bob" "alice" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trBrokenDHB p = [] := by
  dsimp only [evIdx, trBrokenDHB, trBrokenDHB_pre, forgedBobStartTr, forgedPreKeyPrefix, forgedPreKeyStage2, invertTr, breakDHTr, advSetup]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ hc]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_t5_nil {p : PQXDHEvent → Bool}
    (ha : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.AliceDone "alice" "bob" x1 x2 x3 x4 x5 x6 x7 x8) = false)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false) (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false) :
    evIdxOf PQXDHEvent t5 p = [] := by
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ ha]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_trThm7Case3_kem_eq {p : PQXDHEvent → Bool} (hkem : p .BrokenKEM = false := by rfl)
    (ha : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.AliceDone "alice" "bob" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trThm7Case3_kem p = cond (p .BrokenDH) [31] [] := by
  dsimp only [evIdx, trThm7Case3_kem, invertTr, breakKEMTr, breakDHTr]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ hkem]; dy_ev_peel
  rw [evIdxOf_append_ev, evIdx_t5_nil ha h1 h2 h3, t5_length]; cases p .BrokenDH <;> rfl

private theorem evIdx_trThm7Case3_pq_eq {p : PQXDHEvent → Bool}
    (hpq : p (.CompromisedPQSPK "bob" (kemPk pqskB)) = false := by rfl)
    (ha : ∀ x1 x2 x3 x4 x5 x6 x7 x8, p (.AliceDone "alice" "bob" x1 x2 x3 x4 x5 x6 x7 x8) = false := by intros; rfl)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl) :
    evIdx trThm7Case3_pq p = cond (p .BrokenDH) [31] [] := by
  dsimp only [evIdx, trThm7Case3_pq, compPqTr, invertTr, breakDHTr]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ hpq]; dy_ev_peel
  rw [evIdxOf_append_ev, evIdx_t5_nil ha h1 h2 h3, t5_length]; cases p .BrokenDH <;> rfl

/-! ## Event-absence lemmas on compromise traces -/

abbrev isAnyAliceDone : PQXDHEvent → Bool := fun | .AliceDone .. => true | _ => false

theorem not_thm8Agreement_of_no_aliceDone {tr : ExecTrace} (hidx : evIdx tr isAnyAliceDone = [])
    (a : Participant) (spk pqpk : Bytes) (opk : Option Bytes) (i : Nat) :
    ¬ ResponderSessionAgreement a spk pqpk opk i tr := by
  rintro ⟨b', ikA', ikB', spk', opk', ek', ct', keys', j, hj, _⟩
  exact not_logged hidx (e := .AliceDone a b' ikA' ikB' spk' pqpk opk' ek' ct' keys') rfl ⟨j, hj⟩

theorem trIKA_no_compIK_bob :
    ¬ trIKA.EventLogged (PQXDHEvent.CompromisedIK "bob" (dhPk advIkB)) :=
  not_logged (p := isCompIkOf "bob") (evIdx_trIKA_nil (by decide)) rfl

theorem trIKA_no_compSPK (s : Bytes) :
    ¬ trIKA.EventLogged (PQXDHEvent.CompromisedSPK "bob" s) :=
  not_logged (p := isCompSPK) evIdx_trIKA_nil rfl

theorem trIKA_no_compPQ (q : Bytes) :
    ¬ trIKA.EventLogged (PQXDHEvent.CompromisedPQSPK "bob" q) :=
  not_logged (p := isCompPQ) evIdx_trIKA_nil rfl

theorem trIKA_no_compOPK (o : Bytes) :
    ¬ trIKA.EventLogged (PQXDHEvent.CompromisedOPK "bob" o) :=
  not_logged (p := isCompOPK) evIdx_trIKA_nil rfl

theorem trIKA_no_brokenDH : ¬ trIKA.EventLogged PQXDHEvent.BrokenDH :=
  not_logged (p := isBrokenDH) evIdx_trIKA_nil rfl

theorem trIKA_no_brokenKEM : ¬ trIKA.EventLogged PQXDHEvent.BrokenKEM :=
  not_logged (p := isBrokenKEM) evIdx_trIKA_nil rfl

theorem trIKA_no_thm8Agreement :
    ¬ ResponderSessionAgreement "alice" (dhPk advSpkB) (kemPk advPqskB) none 29 trIKA :=
  not_thm8Agreement_of_no_aliceDone evIdx_trIKA_nil _ _ _ _ _

theorem trIKB_no_compIK_alice :
    ¬ trIKB.EventLogged (PQXDHEvent.CompromisedIK "alice" (dhPk advIkA)) :=
  not_logged (p := isCompIkOf "alice") (evIdx_trIKB_nil (by decide)) rfl

theorem trIKB_no_compSPK (s : Bytes) :
    ¬ trIKB.EventLogged (PQXDHEvent.CompromisedSPK "bob" s) :=
  not_logged (p := isCompSPK) evIdx_trIKB_nil rfl

theorem trIKB_no_compPQ (q : Bytes) :
    ¬ trIKB.EventLogged (PQXDHEvent.CompromisedPQSPK "bob" q) :=
  not_logged (p := isCompPQ) evIdx_trIKB_nil rfl

theorem trIKB_no_compOPK (o : Bytes) :
    ¬ trIKB.EventLogged (PQXDHEvent.CompromisedOPK "bob" o) :=
  not_logged (p := isCompOPK) evIdx_trIKB_nil rfl

theorem trIKB_no_brokenDH : ¬ trIKB.EventLogged PQXDHEvent.BrokenDH :=
  not_logged (p := isBrokenDH) evIdx_trIKB_nil rfl

theorem trIKB_no_brokenKEM : ¬ trIKB.EventLogged PQXDHEvent.BrokenKEM :=
  not_logged (p := isBrokenKEM) evIdx_trIKB_nil rfl

theorem trSPKB_no_compIK (p : Participant) (ik : Bytes) : ¬ trSPKB.EventLogged (PQXDHEvent.CompromisedIK p ik) :=
  not_logged (p := isCompIK) evIdx_trSPKB_nil rfl

theorem trSPKB_no_compPQ (q : Bytes) :
    ¬ trSPKB.EventLogged (PQXDHEvent.CompromisedPQSPK "bob" q) :=
  not_logged (p := isCompPQ) evIdx_trSPKB_nil rfl

theorem trSPKB_no_compOPK (o : Bytes) :
    ¬ trSPKB.EventLogged (PQXDHEvent.CompromisedOPK "bob" o) :=
  not_logged (p := isCompOPK) evIdx_trSPKB_nil rfl

theorem trSPKB_no_brokenDH : ¬ trSPKB.EventLogged PQXDHEvent.BrokenDH :=
  not_logged (p := isBrokenDH) evIdx_trSPKB_nil rfl

theorem trSPKB_no_brokenKEM : ¬ trSPKB.EventLogged PQXDHEvent.BrokenKEM :=
  not_logged (p := isBrokenKEM) evIdx_trSPKB_nil rfl

theorem trSPKB_no_thm8Agreement :
    ¬ ResponderSessionAgreement "alice" (dhPk advSpkB) (kemPk advPqskB) none 29 trSPKB :=
  not_thm8Agreement_of_no_aliceDone evIdx_trSPKB_nil _ _ _ _ _

theorem trBrokenDHA_no_compIK (p : Participant) (ik : Bytes) :
    ¬ trBrokenDHA.EventLogged (PQXDHEvent.CompromisedIK p ik) :=
  not_logged (p := isCompIK) evIdx_trBrokenDHA_nil rfl

theorem trBrokenDHA_no_compSPK (s : Bytes) :
    ¬ trBrokenDHA.EventLogged (PQXDHEvent.CompromisedSPK "bob" s) :=
  not_logged (p := isCompSPK) evIdx_trBrokenDHA_nil rfl

theorem trBrokenDHA_no_compPQ (q : Bytes) :
    ¬ trBrokenDHA.EventLogged (PQXDHEvent.CompromisedPQSPK "bob" q) :=
  not_logged (p := isCompPQ) evIdx_trBrokenDHA_nil rfl

theorem trBrokenDHA_no_compOPK (o : Bytes) :
    ¬ trBrokenDHA.EventLogged (PQXDHEvent.CompromisedOPK "bob" o) :=
  not_logged (p := isCompOPK) evIdx_trBrokenDHA_nil rfl

theorem trBrokenDHA_no_brokenKEM : ¬ trBrokenDHA.EventLogged PQXDHEvent.BrokenKEM :=
  not_logged (p := isBrokenKEM) evIdx_trBrokenDHA_nil rfl

theorem trBrokenDHB_no_compIK (p : Participant) (ik : Bytes) :
    ¬ trBrokenDHB.EventLogged (PQXDHEvent.CompromisedIK p ik) :=
  not_logged (p := isCompIK) evIdx_trBrokenDHB_nil rfl

theorem trBrokenDHB_no_compSPK (s : Bytes) :
    ¬ trBrokenDHB.EventLogged (PQXDHEvent.CompromisedSPK "bob" s) :=
  not_logged (p := isCompSPK) evIdx_trBrokenDHB_nil rfl

theorem trBrokenDHB_no_thm8Agreement :
    ¬ ResponderSessionAgreement "alice" (dhPk advSpkB) (kemPk advPqskB) none 29 trBrokenDHB :=
  not_thm8Agreement_of_no_aliceDone evIdx_trBrokenDHB_nil _ _ _ _ _

theorem trThm7Case3_kem_dh_after : ∀ j, trThm7Case3_kem.EventLoggedAt PQXDHEvent.BrokenDH j → 27 < j :=
  logged_after_of_singleton (p := isBrokenDH) (k := 31) evIdx_trThm7Case3_kem_eq rfl (by omega)

theorem trThm7Case3_kem_no_compIK (p : Participant) (ik : Bytes) :
    ¬ trThm7Case3_kem.EventLogged (PQXDHEvent.CompromisedIK p ik) :=
  not_logged (p := isCompIK) evIdx_trThm7Case3_kem_eq rfl

theorem trThm7Case3_kem_no_compSPK (s : Bytes) :
    ¬ trThm7Case3_kem.EventLogged (PQXDHEvent.CompromisedSPK "bob" s) :=
  not_logged (p := isCompSPK) evIdx_trThm7Case3_kem_eq rfl

theorem trThm7Case3_kem_no_compPQ (q : Bytes) :
    ¬ trThm7Case3_kem.EventLogged (PQXDHEvent.CompromisedPQSPK "bob" q) :=
  not_logged (p := isCompPQ) evIdx_trThm7Case3_kem_eq rfl

theorem trThm7Case3_pq_dh_after : ∀ j, trThm7Case3_pq.EventLoggedAt PQXDHEvent.BrokenDH j → 27 < j :=
  logged_after_of_singleton (p := isBrokenDH) (k := 31) evIdx_trThm7Case3_pq_eq rfl (by omega)

theorem trThm7Case3_pq_no_brokenKEM : ¬ trThm7Case3_pq.EventLogged PQXDHEvent.BrokenKEM :=
  not_logged (p := isBrokenKEM) evIdx_trThm7Case3_pq_eq rfl

theorem trThm7Case3_pq_no_compIK (p : Participant) (ik : Bytes) :
    ¬ trThm7Case3_pq.EventLogged (PQXDHEvent.CompromisedIK p ik) :=
  not_logged (p := isCompIK) evIdx_trThm7Case3_pq_eq rfl

theorem trThm7Case3_pq_no_compSPK (s : Bytes) :
    ¬ trThm7Case3_pq.EventLogged (PQXDHEvent.CompromisedSPK "bob" s) :=
  not_logged (p := isCompSPK) evIdx_trThm7Case3_pq_eq rfl

/-! ## KCI witness trace `trKCI` -/

/-- `trIKA` extended with `compromiseIK "bob"` after `BobDone`. -/
@[expose] def trKCI : ExecTrace := compIkTr trIKA "bob" advIkB

theorem trKCI_reach : trKCI.Reachable reachability :=
  compIkTr_reach (idx := 9) trIKA_reach (at?_mono (by
    dsimp only [trIKA, forgedBobStartTr, trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2,
      compIkTr, advSetup]; dy_le) t4_facts.2.2.2.1)

theorem trKCI_bobDone : trKCI.EventLoggedAt
      (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA) (dhPk advSpkB) (kemPk advPqskB)
        none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 :=
  eventLoggedAt_mono (by dsimp only [trKCI, compIkTr]; dy_le) trIKA_bobDone

theorem trKCI_compIK_alice :
    trKCI.EventLoggedAt (PQXDHEvent.CompromisedIK "alice" (dhPk advIkA)) 22 :=
  eventLoggedAt_mono (by dsimp only [trKCI, compIkTr]; dy_le) trIKA_compIK

theorem trKCI_compIK_bob :
    trKCI.EventLoggedAt (PQXDHEvent.CompromisedIK "bob" (dhPk advIkB)) 36 :=
  append2_ev_at trIKA _ _ (by
    dsimp only [trIKA, forgedBobStartTr, trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2,
      compIkTr, advSetup]; simp only [dylean_trace_simps, t4_length])

theorem trKCI_no_thm8Agreement :
    ¬ ResponderSessionAgreement "alice" (dhPk advSpkB) (kemPk advPqskB) none 29 trKCI :=
  not_thm8Agreement_of_no_aliceDone (by
    dsimp only [evIdx, trKCI, compIkTr]; dy_ev_peel; exact evIdx_trIKA_nil (p := isAnyAliceDone)) _ _ _ _ _

theorem trKCI_thm8Excuse :
    HandshakeAuthWasCompromised "bob" "alice" (dhPk advIkA) (dhPk advSpkB) 29 trKCI :=
  .inl ⟨22, trKCI_compIK_alice, by omega⟩

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.ScopeTraces
