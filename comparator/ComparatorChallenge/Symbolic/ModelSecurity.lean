/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model

/-!
# Comparator challenge: model security (`Symbolic/Theorems/ModelSecurity.lean`)

**Trusted: the statements.** Each theorem below has the same name and statement as in
`Symbolic/Theorems/ModelSecurity.lean`, with `sorry` as its proof, importing only the specification
module. See `comparator/README.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.ForwardSecrecy

open DY
open DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (DerivesChain DerivesMsgKey trMsgKeys)
open DY.Libsignal.TripleRatchet.Cheval (CompromisedKey MessageSeedUsed)

theorem forward_secrecy
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (seed pqSalt : Bytes)
    (hUsed : MessageSeedUsed tr seed pqSalt)
    (hKnown : seed.AttackerKnows tr ∨ (trMsgKeys pqSalt seed).cipherKey.AttackerKnows tr) :
    CompromisedKey tr seed ∨
    (∃ ck, DerivesMsgKey ck seed ∧ CompromisedKey tr ck) ∨
    (∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck seed ∧ CompromisedKey tr rk) :=
  sorry

end Proven.ForwardSecrecy

namespace Proven.PostCompromiseSecurity

open DY
open DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (DerivesChain DerivesMsgKey RootDescends createChain trMsgKeys)
open DY.Libsignal.TripleRatchet.Cheval (CompromisedKey HonestDHKey MessageSeedUsed)

theorem post_compromise_security
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (seed pqSalt rk_prev ownSk peerSk : Bytes)
    (hUsed : MessageSeedUsed tr seed pqSalt)
    (hKnown : seed.AttackerKnows tr ∨ (trMsgKeys pqSalt seed).cipherKey.AttackerKnows tr)
    (hOwnHon : HonestDHKey tr ownSk)
    (hPeerHon : HonestDHKey tr peerSk) :
    let (rk_heal, ck_heal) := createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk
    (DerivesMsgKey ck_heal seed ∨ ∃ ck, DerivesChain rk_heal ck ∧ DerivesMsgKey ck seed) →
    CompromisedKey tr seed ∨
    (∃ ck, DerivesMsgKey ck seed ∧ CompromisedKey tr ck) ∨
    (∃ rk ck, RootDescends rk_heal rk ∧ DerivesChain rk ck ∧ DerivesMsgKey ck seed ∧
      CompromisedKey tr rk) ∨
    ((∃ rk, RootDescends rk rk_prev ∧ CompromisedKey tr rk) ∧
      (CompromisedKey tr ownSk ∨ CompromisedKey tr peerSk)) :=
  sorry

end Proven.PostCompromiseSecurity

namespace Proven.Handshake

open DY
open DY.Libsignal.Composed
open DY.Libsignal.PQXDH (
  HandshakeCompletedAt HandshakeKeys LoggedBefore OPKAbsentOrCompromised PQProtectionBypassed
  PQXDHEvent ResponderSessionAgreement SameOPK SessionStateExposed
)

theorem alice_initiator_secrecy
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i)
    (k : Bytes)
    (hBlock : k = keys.rk ∨ k = keys.ck ∨ k = keys.pqr)
    (hKnown : k.AttackerKnows tr) :
    ((∃ j, tr.EventLoggedAt (PQXDHEvent.CompromisedIK b ikB) j ∧
        (j < i ∨ (tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧
          (tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk) ∨
            tr.EventLogged PQXDHEvent.BrokenKEM)))) ∨
      (∃ j, tr.EventLoggedAt PQXDHEvent.BrokenDH j ∧
        (j < i ∨ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk) ∨
          tr.EventLogged PQXDHEvent.BrokenKEM))) ∨
    SessionStateExposed tr keys k :=
  sorry

theorem bob_responder_secrecy
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i)
    (k : Bytes)
    (hBlock : k = keys.rk ∨ k = keys.ck ∨ k = keys.pqr)
    (hKnown : k.AttackerKnows tr) :
    ((LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
        LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
        LoggedBefore PQXDHEvent.BrokenDH i tr) ∨
      (tr.EventLogged (PQXDHEvent.CompromisedIK b ikB) ∧
        tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧
        OPKAbsentOrCompromised b opk i tr ∧
        PQProtectionBypassed b pqpk tr) ∨
      (tr.EventLogged PQXDHEvent.BrokenDH ∧ PQProtectionBypassed b pqpk tr)) ∨
    SessionStateExposed tr keys k :=
  sorry

theorem authentication
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i) :
    ResponderSessionAgreement a spk pqpk opk i tr ∨
    (LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
      LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
      LoggedBefore PQXDHEvent.BrokenDH i tr) :=
  sorry

theorem peer_authentication
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i)
    (hNoComp : ¬ (LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
      LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
      LoggedBefore PQXDHEvent.BrokenDH i tr)) :
    ResponderSessionAgreement a spk pqpk opk i tr :=
  sorry

theorem handshake_forward_secrecy
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes)
    (keys : HandshakeKeys) (i : Nat)
    (hDone : HandshakeCompletedAt tr a b ikA ikB spk pqpk opk keys i)
    (hPrem :
      (∀ j, tr.EventLoggedAt (PQXDHEvent.CompromisedIK a ikA) j → i < j) ∧
      (∀ j, tr.EventLoggedAt (PQXDHEvent.CompromisedIK b ikB) j → i < j) ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk) ∧
      ¬ tr.EventLogged PQXDHEvent.BrokenDH ∧ ¬ tr.EventLogged PQXDHEvent.BrokenKEM) :
    ∀ k, (k = keys.rk ∨ k = keys.ck ∨ k = keys.pqr) →
      ¬ SessionStateExposed tr keys k → ¬ k.AttackerKnows tr :=
  sorry

theorem kci_resistance
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i)
    (hCompB : tr.EventLogged (PQXDHEvent.CompromisedIK b ikB))
    (hNoAuth : ¬ (LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
      LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
      LoggedBefore PQXDHEvent.BrokenDH i tr)) :
    ResponderSessionAgreement a spk pqpk opk i tr :=
  sorry

theorem session_independence
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes)
    (keys : HandshakeKeys) (i : Nat)
    (hDone : HandshakeCompletedAt tr a b ikA ikB spk pqpk opk keys i)
    (hPrem :
      ¬ tr.EventLogged (PQXDHEvent.CompromisedIK a ikA) ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedIK b ikB) ∧
      ¬ tr.EventLogged PQXDHEvent.BrokenDH ∧ ¬ tr.EventLogged PQXDHEvent.BrokenKEM ∧
      (∀ s, tr.EventLogged (PQXDHEvent.CompromisedSPK b s) → s ≠ spk) ∧
      (∀ q, tr.EventLogged (PQXDHEvent.CompromisedPQSPK b q) → q ≠ pqpk) ∧
      (∀ o, tr.EventLogged (PQXDHEvent.CompromisedOPK b o) → ¬ SameOPK (some o) opk)) :
    ∀ k, (k = keys.rk ∨ k = keys.ck ∨ k = keys.pqr) →
      ¬ SessionStateExposed tr keys k → ¬ k.AttackerKnows tr :=
  sorry

theorem hndl_resistance
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes)
    (keys : HandshakeKeys) (i : Nat)
    (hDone : HandshakeCompletedAt tr a b ikA ikB spk pqpk opk keys i)
    (hPrem :
      (∀ j, tr.EventLoggedAt PQXDHEvent.BrokenDH j → i < j) ∧
      ¬ tr.EventLogged PQXDHEvent.BrokenKEM ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedIK a ikA) ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedIK b ikB) ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧
      ¬ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk)) :
    ∀ k, (k = keys.rk ∨ k = keys.ck ∨ k = keys.pqr) →
      ¬ SessionStateExposed tr keys k → ¬ k.AttackerKnows tr :=
  sorry

end Proven.Handshake
