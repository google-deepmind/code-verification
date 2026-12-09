/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SkippedVarFresh -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TROpen
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedNotJunkFixPure -- proof-setup: allow-public-import

/-!
# Fresh-Alias Exclusion Predicate for Skipped Keys

Defines `SkippedFreshAliasExclB` and auxiliary congruence/inversion lemmas for `recvSeed` and
`SkippedVarConcl`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain recvChainFor findRecvChain consumeMessageKey computeMac
  messageVersion)
open DY.Libsignal.TripleRatchet
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk (SkippedVarConcl)

abbrev snjf_recvChainFor_of_recvSeed := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.snjf_recvChainFor_of_recvSeed

abbrev snjf_skippedVarConcl_congr_ik := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.snjf_skippedVarConcl_congr_ik

/-- Excludes a fresh DH-ratchet alias `pk` whose skipped message key comes from a responder's
initial receive chain with `msg₀.counter < c_src.index`. -/
abbrev SkippedFreshAliasExclB := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.SkippedFreshAliasExclB

end Symbolic.Swarm.CREF.CliPure
