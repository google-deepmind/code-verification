/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
import Symbolic.Proofs.TopLevelHelpers.Composed.FS
import Symbolic.Proofs.TopLevelHelpers.Composed.Handshake
import Symbolic.Proofs.TopLevelHelpers.Composed.PCS

/-!
# Protocol Security Theorems in the Composed Symbolic Model

**Trusted: the statements.**

Proves ten symbolic security properties over every reachable trace of the composed
PQXDH + SPQR + Triple Ratchet Dolev-Yao model (`Symbolic/Specifications/Security/Model.lean`),
with unbounded sessions and participants, optional one-time prekeys, and dynamic state and
primitive compromises:
- **Ratchet security** (`forward_secrecy`, `post_compromise_security`), extending Cheval, Jacomme &
  Richards (IEEE S&P 2026) from message 0 onward (classical DH ratchet security; SPQR state leaks
  excuse nothing).
- **Handshake security** (`alice_initiator_secrecy`, `bob_responder_secrecy`, `authentication`, and
  five corollaries), lifting Theorems 1 and 7–9 of Bhargavan et al. (USENIX Security 2024) with
  per-block session-state leak excuses (`SessionStateExposed`).

Alice initiates using Bob's prekey bundle and sends first; Bob publishes the bundle and receives
first. `Symbolic/Theorems/Security.lean` lifts all ten theorems to the compiled binary via
`Symbolic/Theorems/RefinementPreservation.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.ForwardSecrecy

open DY
open DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (DerivesChain DerivesMsgKey trMsgKeys)
open DY.Libsignal.TripleRatchet.Cheval (CompromisedKey MessageSeedUsed)

/-- Forward secrecy (Cheval et al., 2026, Table 2): the attacker learns a used message-key seed
or its derived cipher key only by compromising that seed, an ancestor chain key, or an ancestor
root key. -/
theorem forward_secrecy
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (seed pqSalt : Bytes)
    (hUsed : MessageSeedUsed tr seed pqSalt)
    (hKnown : seed.AttackerKnows tr ∨ (trMsgKeys pqSalt seed).cipherKey.AttackerKnows tr) :
    CompromisedKey tr seed ∨
    (∃ ck, DerivesMsgKey ck seed ∧ CompromisedKey tr ck) ∨
    (∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck seed ∧ CompromisedKey tr rk) :=
  Symbolic.Proofs.TopLevelHelpers.Composed.FS.forward_secrecy
    tr hReach seed pqSalt hUsed hKnown

end Proven.ForwardSecrecy

namespace Proven.PostCompromiseSecurity

open DY
open DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (DerivesChain DerivesMsgKey RootDescends createChain trMsgKeys)
open DY.Libsignal.TripleRatchet.Cheval (CompromisedKey HonestDHKey MessageSeedUsed)

/-- Post-compromise security (Cheval et al., 2026, Table 2): after a healing DH ratchet step
between honest keys `ownSk` and `peerSk`, a prior root-key compromise explains a post-heal message
key only if `ownSk` or `peerSk` was also compromised, or a post-heal key was leaked. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.PCS.post_compromise_security
    tr hReach seed pqSalt rk_prev ownSk peerSk hUsed hKnown hOwnHon hPeerHon

end Proven.PostCompromiseSecurity

namespace Proven.Handshake

open DY
open DY.Libsignal.Composed
open DY.Libsignal.PQXDH (
  HandshakeCompletedAt HandshakeKeys LoggedBefore OPKAbsentOrCompromised PQProtectionBypassed
  PQXDHEvent ResponderSessionAgreement SameOPK SessionStateExposed
)

/-- Initiator handshake secrecy (Bhargavan et al., 2024, Theorem 7): the attacker learns one of
Alice's handshake key blocks only if Bob's identity key or DH was compromised before completion, or
compromised afterward alongside a post-quantum bypass (and `spk` compromise for `IK_B`), or that
block was directly exposed. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.alice_initiator_secrecy
    tr hReach a b ikA ikB spk pqpk opk ek ct keys i hDone k hBlock hKnown

/-- Responder handshake secrecy (Bhargavan et al., 2024, Theorem 9): the attacker learns one of
Bob's handshake key blocks only via pre-acceptance authentication compromise, compromise of all of
Bob's session secrets including PQ protection, broken DH with PQ bypass, or direct state exposure. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.bob_responder_secrecy
    tr hReach b a ikB ikA spk pqpk opk ek ct keys i hDone k hBlock hKnown

/-- Handshake authentication of Alice to Bob (Bhargavan et al., 2024, Theorem 8): whenever Bob
accepts, Alice previously completed a matching handshake unless Alice's identity key, Bob's signed
prekey, or DH was compromised beforehand. -/
theorem authentication
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i) :
    ResponderSessionAgreement a spk pqpk opk i tr ∨
    (LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
      LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
      LoggedBefore PQXDHEvent.BrokenDH i tr) :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.authentication
    tr hReach b a ikB ikA spk pqpk opk ek ct keys i hDone

/-- Peer authentication (Bhargavan et al., 2024, Theorem 1): direct corollary of `authentication`
when no pre-acceptance authentication compromise occurred. -/
theorem peer_authentication
    (tr : ExecTrace) (hReach : tr.Reachable reachability)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat)
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i)
    (hNoComp : ¬ (LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
      LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
      LoggedBefore PQXDHEvent.BrokenDH i tr)) :
    ResponderSessionAgreement a spk pqpk opk i tr :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.peer_authentication
    tr hReach b a ikB ikA spk pqpk opk ek ct keys i hDone hNoComp

/-- Handshake forward secrecy (Bhargavan et al., 2024, Theorem 1): compromising either party's
identity key after handshake completion reveals no unexposed handshake key block when the session's
signed prekeys, DH, and KEM remain uncompromised. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.handshake_forward_secrecy
    tr hReach a b ikA ikB spk pqpk opk keys i hDone hPrem

/-- Key-compromise impersonation resistance (Bhargavan et al., 2024, Theorem 1): compromising Bob's
own identity key does not break authentication of Alice when Alice's identity key, Bob's signed
prekey, and DH were uncompromised before acceptance. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.kci_resistance
    tr hReach b a ikB ikA spk pqpk opk ek ct keys i hDone hCompB hNoAuth

/-- Session independence (Bhargavan et al., 2024, Theorem 1): compromising prekeys belonging to
other sessions reveals no unexposed handshake key block while identity keys, DH, and KEM remain
uncompromised. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.session_independence
    tr hReach a b ikA ikB spk pqpk opk keys i hDone hPrem

/-- Harvest-now-decrypt-later resistance (Bhargavan et al., 2024, Theorem 1): breaking classical DH
strictly after handshake completion reveals no unexposed handshake key block while the KEM and
session keys remain uncompromised. -/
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
  Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.hndl_resistance
    tr hReach a b ikA ikB spk pqpk opk keys i hDone hPrem

end Proven.Handshake
