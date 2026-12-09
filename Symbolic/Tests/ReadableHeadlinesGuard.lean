/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Specifications.Refinement.RefinementPreservation
public import Symbolic.Specifications.Security.Binary
public import Symbolic.Specifications.Security.Model
public import Symbolic.Specifications.Security.Readable
public import Symbolic.Theorems.ModelSecurity
public import Symbolic.Theorems.RefinementPreservation
import Symbolic.Proofs.Readable.HeadlineEquiv

/-!
# Definitional Equality and Standard-Axioms Guards for Canonical Readable Symbolic Headlines

Verifies:
1. All 10 canonical `Proven.{ForwardSecrecy,PostCompromiseSecurity,Handshake}.*` theorems
   (`Symbolic/Theorems/ModelSecurity.lean`) are definitionally equal (`defeq`) to
   `DY.Libsignal.Composed.Security.*`.
2. Canonical `Proven.RefinementPreservation.comp_refinement_preservation_cli`
   (`Symbolic/Theorems/RefinementPreservation.lean`) is `defeq` to
   `CompRefinementPreservationCli`.
3. The parametric binary readable bridges (`compRefinesCliBinaryReadable_iff`,
   `signalSessionSecureReadable_iff`, `signalSessionSecureReadable_of_refines`,
   `not_signalSessionSecureReadable_of_not_secure`, `real_prims_admissible_readable_proof` in
   `Symbolic/Proofs/Readable/HeadlineEquiv.lean`) have exact types and depend solely on Lean's three
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.Tests.ReadableHeadlinesGuard

open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal.Composed.Refinement.Cli (
  CompRefinementPreservationCli CompRefinesCliBinary RealPrimsAdmissible
)
open DY.Libsignal.Composed.Security (
  AliceInitiatorSecrecy Authentication BobResponderSecrecy ForwardSecrecy HandshakeForwardSecrecy
  HNDLResistance KCIResistance PeerAuthentication PostCompromiseSecurity SessionIndependence
  SignalSessionSecure
)
open DY.Libsignal.Composed.Security.Readable (
  CompRefinesCliBinaryReadable SignalSessionSecureReadable
)

/-! ## Definitional Equality (`defeq`) Against Named Specification Definitions -/

example : ForwardSecrecy :=
  Proven.ForwardSecrecy.forward_secrecy

example : PostCompromiseSecurity :=
  Proven.PostCompromiseSecurity.post_compromise_security

example : AliceInitiatorSecrecy :=
  Proven.Handshake.alice_initiator_secrecy

example : BobResponderSecrecy :=
  Proven.Handshake.bob_responder_secrecy

example : Authentication :=
  Proven.Handshake.authentication

example : PeerAuthentication :=
  Proven.Handshake.peer_authentication

example : HandshakeForwardSecrecy :=
  Proven.Handshake.handshake_forward_secrecy

example : KCIResistance :=
  Proven.Handshake.kci_resistance

example : SessionIndependence :=
  Proven.Handshake.session_independence

example : HNDLResistance :=
  Proven.Handshake.hndl_resistance

example (R : Inputs → Option Outcome → Prop) : CompRefinementPreservationCli R :=
  Proven.RefinementPreservation.comp_refinement_preservation_cli R

example : RealPrimsAdmissible :=
  Symbolic.Proofs.Readable.HeadlineEquiv.real_prims_admissible_readable_proof

example (bytes : List (BitVec 8)) :
    CompRefinesCliBinaryReadable bytes ↔ CompRefinesCliBinary bytes :=
  Symbolic.Proofs.Readable.HeadlineEquiv.compRefinesCliBinaryReadable_iff bytes

example (bytes : List (BitVec 8)) :
    SignalSessionSecureReadable bytes ↔ SignalSessionSecure bytes :=
  Symbolic.Proofs.Readable.HeadlineEquiv.signalSessionSecureReadable_iff bytes

/-! ## Standard-Axioms Guards (`#print axioms`) -/

/-- info: 'Proven.ForwardSecrecy.forward_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.ForwardSecrecy.forward_secrecy

/-- info: 'Proven.PostCompromiseSecurity.post_compromise_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.PostCompromiseSecurity.post_compromise_security

/-- info: 'Proven.Handshake.alice_initiator_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.alice_initiator_secrecy

/-- info: 'Proven.Handshake.bob_responder_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.bob_responder_secrecy

/-- info: 'Proven.Handshake.authentication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.authentication

/-- info: 'Proven.Handshake.peer_authentication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.peer_authentication

/-- info: 'Proven.Handshake.handshake_forward_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.handshake_forward_secrecy

/-- info: 'Proven.Handshake.kci_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.kci_resistance

/-- info: 'Proven.Handshake.session_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.session_independence

/-- info: 'Proven.Handshake.hndl_resistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proven.Handshake.hndl_resistance

/--
info: 'Proven.RefinementPreservation.comp_refinement_preservation_cli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Proven.RefinementPreservation.comp_refinement_preservation_cli

/--
info: 'Symbolic.Proofs.Readable.HeadlineEquiv.real_prims_admissible_readable_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Symbolic.Proofs.Readable.HeadlineEquiv.real_prims_admissible_readable_proof

/--
info: 'Symbolic.Proofs.Readable.HeadlineEquiv.compRefinesCliBinaryReadable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Symbolic.Proofs.Readable.HeadlineEquiv.compRefinesCliBinaryReadable_iff

/--
info: 'Symbolic.Proofs.Readable.HeadlineEquiv.signalSessionSecureReadable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Symbolic.Proofs.Readable.HeadlineEquiv.signalSessionSecureReadable_iff

/--
info: 'Symbolic.Proofs.Readable.HeadlineEquiv.signalSessionSecureReadable_of_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Symbolic.Proofs.Readable.HeadlineEquiv.signalSessionSecureReadable_of_refines

/--
info: 'Symbolic.Proofs.Readable.HeadlineEquiv.not_signalSessionSecureReadable_of_not_secure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Symbolic.Proofs.Readable.HeadlineEquiv.not_signalSessionSecureReadable_of_not_secure

end Symbolic.Tests.ReadableHeadlinesGuard
