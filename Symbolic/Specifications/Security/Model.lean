/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.Instance
public import Symbolic.Specifications.Security.Queries

/-!
# Symbolic Security Statements over Reachable Traces

**Trusted: definitions used by the statement.** Quantifies the ten polymorphic whole-trace security
queries (`Symbolic/Specifications/Security/Queries.lean`) over reachable traces of the concrete
`Composed.reachability` instance (`Symbolic/Specifications/Model/Instance.lean`) to define
`AllModelSecurityQueriesHold` and its ten component properties.
-/

@[expose] public section

namespace DY.Libsignal.Composed.Security

open DY.Libsignal.Composed
open TripleRatchet (TREvent)
open TripleRatchet.Cheval
open PQXDH (PQXDHEvent AliceInitiatorSecrecyQuery BobResponderSecrecyQuery
  AuthenticationQuery PeerAuthenticationQuery ForwardSecrecyQuery KCIQuery
  SessionIndependenceQuery HNDLQuery)

section

/-- Ratchet forward secrecy across all reachable composed-protocol traces. -/
def ForwardSecrecy : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → FSQuery tr

/-- Ratchet post-compromise security across all reachable composed-protocol traces. -/
def PostCompromiseSecurity : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → PCSQuery tr

/-- Initiator handshake secrecy across all reachable composed-protocol traces (Theorem 7). -/
def AliceInitiatorSecrecy : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    AliceInitiatorSecrecyQuery tr (fun t => t.AttackerKnows tr)

/-- Responder handshake secrecy across all reachable composed-protocol traces (Theorem 9). -/
def BobResponderSecrecy : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    BobResponderSecrecyQuery tr (fun t => t.AttackerKnows tr)

/-- Responder authentication of Alice across all reachable composed-protocol traces (Theorem 8). -/
def Authentication : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → AuthenticationQuery tr

/-- Peer authentication across all reachable composed-protocol traces (Theorem 1). -/
def PeerAuthentication : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → PeerAuthenticationQuery tr

/-- Handshake forward secrecy across all reachable composed-protocol traces (Theorem 1). -/
def HandshakeForwardSecrecy : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    ForwardSecrecyQuery tr (fun t => t.AttackerKnows tr)

/-- Key-compromise-impersonation resistance across all reachable composed-protocol traces (Theorem 1). -/
def KCIResistance : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → KCIQuery tr

/-- Session independence across all reachable composed-protocol traces (Theorem 1). -/
def SessionIndependence : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    SessionIndependenceQuery tr (fun t => t.AttackerKnows tr)

/-- Harvest-now-decrypt-later resistance across all reachable composed-protocol traces (Theorem 1). -/
def HNDLResistance : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    HNDLQuery tr (fun t => t.AttackerKnows tr)

/-- Conjunction of all ten security properties over reachable traces of `Composed.reachability`. -/
def AllModelSecurityQueriesHold : Prop :=
  ForwardSecrecy ∧
  PostCompromiseSecurity ∧
  AliceInitiatorSecrecy ∧
  BobResponderSecrecy ∧
  Authentication ∧
  PeerAuthentication ∧
  HandshakeForwardSecrecy ∧
  KCIResistance ∧
  SessionIndependence ∧
  HNDLResistance

end

end DY.Libsignal.Composed.Security
