/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.PkDispatchAtPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.GhostTransferRkPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.SlotsZ6Pure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk -- shake: keep
import Mathlib.MeasureTheory.Integral.Bochner.Basic -- shake: keep
import VCVio.Prelude.Core -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.NoTrWireU -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1AtPureA -- proof-setup: allow-public-import

/-!
# Cached Skipped-Key Decrypt Witness Lemmas at a Fixed Explanation

Constructs symbolic wire, SPQR receive, MAC, and decryption witnesses at `(g, ms₁)` for the cached
skipped-key branch from either attacker knowledge of `seed` or an authentic decrypt representation
`AuthenticDecryptRepB3_g1`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr SpqrSem at?_append_of_lt compromisesCurrentFrom_append forall₂_append gamma_concat getLocalState_fst getLocalState_snd leValue_leBytes length_leBytes newRandoms_append_rnd ownSaltsFrom_append p25519_lt p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (computeMac messageVersion)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf saltToBytes)
open Symbolic.Swarm.CREF.TR.RecvRep hiding gamma_litOf
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (gamma_symEnc_tr gamma_kdfExtract_tr
  gamma_trunc8_tr)

abbrev SpqrSem := OpaqueSymbolSemantics
abbrev spqrSemOf := compSemOf

abbrev gamma_trMsgKeys_congr := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.gamma_trMsgKeys_congr

abbrev gamma_computeMac_congr_key := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.gamma_computeMac_congr_key

abbrev AuthenticDecryptRepB3_g1 := AuthenticDecryptRepB3AtSt

abbrev honestSend_pqRatchet_witness_of_pqFromHonest_tr := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.honestSend_pqRatchet_witness_of_pqFromHonest_tr

abbrev authentic_decrypt_witness_of_not_empty_nw := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.authentic_decrypt_witness_of_not_empty_nw

abbrev skipped_decryptWitness_of_seedKnown_at := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.skipped_decryptWitness_of_seedKnown_at

abbrev skipped_decryptWitness_of_authentic_at := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.skipped_decryptWitness_of_authentic_at

abbrev decryptWitness_of_g1_disj_at := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.decryptWitness_of_g1_disj_at

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
