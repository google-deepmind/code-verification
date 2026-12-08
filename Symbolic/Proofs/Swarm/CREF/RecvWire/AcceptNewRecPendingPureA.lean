/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecBasePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
public import Symbolic.Proofs.Swarm.CREF.TR.SpqrSemDef -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieBRatchetPureA -- proof-setup: allow-public-import

/-!
# Whisper Receive Pending Pre-Key Branch Helpers

Helper lemmas for the `PureAliceInitPending` disjunct across DH-ratchet receive steps.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
open Symbolic.Swarm.CREF.TR hiding at?_append_of_lt gamma_concat gamma_dhPk getLocalState_fst leValue_leBytes length_leBytes newRandoms_append_rnd p25519_lt p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.DiffieHellman DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain setRecvChain consumeMessageKey
  chainKeyAt kdfCk maxForwardJumps computeMac messageVersion x25519LowOrder)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin (Role evalOpen inMemAnswers)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.R3 (ratchetStateOf)
open Proofs.libsignal.SR (messageDecryptSignalW)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec
  receiverChainToChainRec)
open CryptoVerification.SessionModel.AdvanceAndFrame (mem_set_or)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState decRatchetPreTr decrypt_next_ratchet_eq
  trNsBound_of_append_stEntry)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (receiverKeyUsedB_false_of_gt_rIdx_tr)

abbrev a2b_pend_skippedKeyUsedB_decRatchetPreTr :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_skippedKeyUsedB_decRatchetPreTr
abbrev a2b_pend_receiverKeyUsedB_decRatchetPreTr :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_receiverKeyUsedB_decRatchetPreTr
abbrev a2b_pend_evalRecvWireWithCoinsW_ratchetDH_inv := @a2b_evalRecvWireWithCoinsW_ratchetDH_inv
abbrev a2b_pend_runTrace_decrypt_ratchet :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_runTrace_decrypt_ratchet
abbrev a2b_pend_at?_stEntry_decRatchetPreTr :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_at?_stEntry_decRatchetPreTr
abbrev a2b_pend_trNsBound_decRatchet := @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_trNsBound_decRatchet
abbrev a2b_pend_trRecordStateInv_decRatchet_single :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_trRecordStateInv_decRatchet_single

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
