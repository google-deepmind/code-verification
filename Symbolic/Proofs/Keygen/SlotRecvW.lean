/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvRep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.Init
import Symbolic.Proofs.DyWP.TraceWP
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Sign
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Refinement.EncodeWithSound
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecSkipStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBExclPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CHistStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3GlueSkOkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecRecvRkOkRatchetDHPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetWAtHelpersPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewDecrypt
import Symbolic.Proofs.Swarm.CREF.RecvWire.FreshStepInit
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.ByteChainReselect.WireRebuild
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeel
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStampInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBob
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBobSid
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepPQ
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepStart
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TR.SkippedSeedLineage
import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk

/-!
# Shared Direct-`ExplainsKeygen` Whisper `recv` Slot (`SlotRecvW`)

Proves the closed `realOpaqueSem` ↔ `realPEParams` SPQR receive bridge, three-branch
`tryDecryptFromRecord` decomposition (`.skipped`, `.existing`, `.ratchet`), representation
non-emptiness and byte-chain reselection, `runTraceN` G1 MAC-authenticity / attacker-known-seed
dichotomy, symbolic `Step.messageDecrypt` / `Step.messageDecryptSkipped` execution and universal
`StepInvAtKg` preservation, and the shared whisper `recv` step theorem (`recv_whisper_step_explained`)
for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvW

open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (
  ChainKey Crypto IdentityKey MessageKeyGenerator MessageType PublicKey RatchetState
  SessionState SignalMessage SignalProtocolError Spqr TripleRatchet
)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PEParams pqxdhSpqrModel pqxdhSpqrSession)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (spqrV1 spqrV1Recv)
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoVerification.SignalSession (realCrypto realPEParams realPqxdhPrims)
open DY (ExecTrace Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics gamma gamma' litOf spqrKeyBytes
)
open DY.Libsignal.Composed.Refinement.Cli (ModelAgree)
open DY.Libsignal.Composed.Refinement.Keygen (
  RealPrimsMatchKg realOpaqueSem realSpqrRecvKeyKg realSpqrRecvStateKg recvRepresentationsOnKg
  spqrHeadedKg
)
open DY.Libsignal.Refinement (EncodingVariation canonicalVariation trWireBytes)
open DY.Libsignal.TripleRatchet (TRSignalMsg TRState parseTrSignalMsg trMsgKeys)
open DY.Libsignal.TripleRatchet.Refinement (trWireBytes_covered_uniform)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.R3 (DecryptOkBranch decryptW_ok_branch ratchetStateOf)
open Proofs.libsignal.SR (AesW SessionState.tryDecryptFromRecordW interpW)
open Symbolic.Swarm.CREF.Cli (
  ModelHookBridge gamma_interpOfParams hmacFnOf_interpOfParams interpOfParams
  mlkemOf_interpOfParams modelAgree_interpOfParams modelHookBridge_interpOfParams pureSpqrOf
  sha256CompressFunction_interpOfParams spqrModelOf_interpOfParams
  tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (
  SpqrInitDirOK gamma_spqrRecvKey gamma_spqrRecvState spqrRecvOf_of_recv_ok
  spqrRecv_zero_isSome_of_not_empty_of_initDir
)
open Symbolic.Swarm.CREF.TR.RecvRep (
  gamma_concat gamma_litOf gamma_trWireMsg gamma_x25519KeyTerm knows_litOf knows_x25519KeyTerm
  length_litOf parseTrSignalMsg_concat_trWireMsg u8OfNat_mod16_toNat x25519KeyTerm
)
open Symbolic.Swarm.TRREF.SpqrSemOf (
  saltToBytes spqrModelOf spqrRecvKeyOf spqrRecvStateOf spqrV1RecvWithMac
)

open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState maxForwardJumps)
open CryptoGames.LibsignalSession.Mut (exec)
open CryptoGames.LibsignalSession.RatchetState (advanceChain setReceiverChainKey)
open CryptoGames.MLKEM (kyber1024KeyPair)
open CryptoVerification.E2E (RecordExtras)
open CryptoVerification.LibsignalProtoCodec (emptyProtoSignalMessage loopsTo_nil)
open CryptoVerification.LibsignalSpqrV1 (length_hmacWith)
open CryptoVerification.SignalSession (Inputs Outcome PqParty)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement (StepsWF VisEntry decVis ecKey encryptAbortAfterSpqrIdx
  encryptOwnSpqrKeyIdx lastSent parsePreKeyWire randTerm recvSeed rngEntry runSteps sessionBaseKeys
  sessionHandshakeEvents sessionHasDecrypted stepView)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen (BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg
  DrawsMatchKeygen ExplainsKeygen FitsCmdKg GhostWFKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen
  MatchesEventsKeygen ModelRunWFN OutputsMatchKeygen PqFromHonestKg ReadCollisionKeygen
  ReadsFaithfullyKeygen RecvCollisionOnKeygen ReselectCollisionOnKeygen TrialCtxKg activeBobBaseKeyKg
  assumedInjectiveKg availableStatesKeygen bobDoneBaseKeysKg bobDoneLrBaseKeysKg bobDonePqPksKg
  honestSaltsOfKeygen ownKeysKeygen runEventOfKg runTraceN runWrappedKg setupTraceN
  storedRatchetKeysKeygen trialTermsKg whisperTrialsKeygen)
open DY.Libsignal.Composed.Refinement.Step (toInput)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent bobHandshake lookupIdentity opkUsedB serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold FieldItem WireFields WireTypeOk aesCbcDecryptSymbol
  aesCbcEncryptSymbol encodeField loopsTo_encodeField paddedVarint setField sha256CompressFunction
  trFields trItemEncode x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.Rust (recordBytes)
open DY.Libsignal.TripleRatchet (PendingDecrypt RecvChain SessionInfo TREvent chainKeyAt computeMac
  consumeMessageKey findRecvChain getStoredLocalStateAt? isCurrentSnapshot litByte logMessageKeyAndStore
  logSkippedKeys messageDecrypt_eq_inline messageVersion receiverKeyUsedB recvChainFor recvHalfStep
  setRecvChain skippedKeyUsedB trHonestWireMsg traceLength u32Max)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet.TREvent (MessageKey Received SkippedKeyUsed)
open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (getLocalState storeLocalState storeLocalState_eq_1)
open DY.ProtocolEvent (logEvent logEvent_eq_1)
open DY.ReachabilityConfig (make)
open DY.TraceEntryHas (proj)
open Swarm.Phase0WholeFunctionBridge (receiverChainToChainRec sessionToRecordRec sessionToSessionRec)
open Symbolic.Proofs.DyWP.GhostFrame (gammaAgreeLt_of_addr_sigma)
open Symbolic.Proofs.DyWP.TraceWP (serIkRand32Ok_of_mem_availableStatesKeygen)
open Symbolic.Proofs.Keygen.SlotEnv (SendsFitKg SkippedInstallByteFreshKg StepInvAtKg TrStE
  finalInitIdsKg sentBodiesKg stepIn_next stepIn_preCond_of stepsWF_append_iff)
open Symbolic.Swarm.COMPOSED.CompRatchet (compScheduleInv_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStateStoredAt bind_getLocalState_tr_at bind_guardP_at
  bind_receiveMessage_at getLocalState_tr_fst run_bind_assoc_snd run_genRand_bind_snd run_pure_bind_snd)
open Symbolic.Swarm.CREF (g2s_tel_of_le)
open Symbolic.Swarm.CREF.Cli (interpOfParams_other sessionToRecordRecPending)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pinCoins)
open Symbolic.Swarm.CREF.CliPure.TR.CHistStep (RecRecvRkOk recRecvRkOk_of_stateRel)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (a2b_currentSnapshot_unique gamma_trunc8_tr
  receiverKeyUsedB_append_non_tr_a2 receiverKeyUsedB_decTailTr skippedKeyUsedB_append_non_tr_a2
  skippedKeyUsedB_decTailTr stateRel_and_consumeMessageKey_of_existing_tr)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (stateRel_sessionToRecordRec_extract_TR)
open Symbolic.Swarm.CREF.TR (StateRel TRKeyShape serializedKey)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt StateStampsLt TraceEntriesLt
  at?_eq_some_of_getLocalState_some traceEntriesLt_of_reachable)
open Symbolic.Swarm.CREF.TR.G1 (gamma_eq_of_shape_eq gamma_kdfExtract_tr notSpqrHeaded
  parseTrSignalMsg_eq_some_inv)
open Symbolic.Swarm.CREF.TR.G1.Spine (Good LoggedIkmRk SpineRkK)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry at?_append_non_entry at?_eq_none_of_le decRatchetPreTr
  decSkippedTr getLocalState_snd receiveMessage_run receiveSignalMsg_run run_bind_pure_val
  trDhRatchetState verifyMacAndDecrypt_run)

/-! ## 1. Closed `realOpaqueSem` ↔ `realPEParams` SPQR Recv & 3-Branch Decrypt Decomposition -/

theorem realPEParams_modelAgree {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp) :
    ModelAgree interp realPEParams :=
  hmatch

theorem realPEParams_modelHookBridge {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp) :
    ModelHookBridge (interpOfParams interp realPEParams) realPEParams :=
  modelHookBridge_interpOfParams (realPEParams_modelAgree hmatch)

theorem spqrV1RecvWithMac_interpOfParams_real {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp) :
    spqrV1RecvWithMac (sha256CompressFunction (interpOfParams interp realPEParams))
      (Symbolic.Swarm.TRREF.SpqrSemOf.mlkemOf (interpOfParams interp realPEParams))
      (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOf (interpOfParams interp realPEParams)) =
      spqrV1Recv realCrypto.F realPqxdhPrims.K := by
  unfold spqrV1RecvWithMac
  rw [sha256CompressFunction_interpOfParams, mlkemOf_interpOfParams, hmacFnOf_interpOfParams, ← hmatch.1]
  change CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
      (Symbolic.Swarm.TRREF.SpqrSemOf.spqrDepsWithMac realCrypto.F realPqxdhPrims.K
        (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOfSha realCrypto.F))
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) =
    spqrV1Recv realCrypto.F realPqxdhPrims.K
  rw [Symbolic.Swarm.TRREF.SpqrSemOf.spqrDepsWithMac_hmacFnOfSha]
  rfl

theorem realSpqrRecvStateKg_eq_of_interp {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) (st msg : HwBytes) :
    realSpqrRecvStateKg st msg = spqrRecvStateOf (interpOfParams interp realPEParams) st msg := by
  unfold realSpqrRecvStateKg spqrRecvStateOf Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateB
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB
  rw [spqrV1RecvWithMac_interpOfParams_real hmatch]
  cases (spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg <;> rfl

theorem realSpqrRecvKeyKg_eq_of_interp {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) (st msg : HwBytes) :
    realSpqrRecvKeyKg st msg = spqrRecvKeyOf (interpOfParams interp realPEParams) st msg := by
  unfold realSpqrRecvKeyKg spqrRecvKeyOf Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvKeyB
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB
  rw [spqrV1RecvWithMac_interpOfParams_real hmatch]
  cases (spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | ok p => rcases p with ⟨_, _ | _⟩ <;> rfl
  | error _ => rfl

theorem gamma_spqrRecv_realOpaqueSem {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    (g : Ghost) (spqr msgPq : DY.Bytes) (pqSt pqMsg newPqrState : HwBytes) (pqrKey : Salt)
    (hst : gamma interp (realOpaqueSem interp) g spqr = pqSt)
    (hmsg : gamma interp (realOpaqueSem interp) g msgPq = pqMsg)
    (hrecv : (spqrV1 realCrypto.F realPqxdhPrims.K).recv pqSt pqMsg = .ok (newPqrState, pqrKey)) :
    gamma interp (realOpaqueSem interp) g
      (({ st := spqr, msg := msgPq } : DY.Spqr.RecvState.SubF DY.Bytes).pack) = newPqrState ∧
    gamma interp (realOpaqueSem interp) g (({ st := spqr, msg := msgPq } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes (saltToBytes pqrKey) := by
  let i' := interpOfParams interp realPEParams
  have hmodel : spqrModelOf i' = spqrV1 realCrypto.F realPqxdhPrims.K :=
    spqrModelOf_interpOfParams (realPEParams_modelAgree hmatch)
  have hrecv' : (spqrModelOf i').recv pqSt pqMsg = .ok (newPqrState, pqrKey) := by
    rw [hmodel]; exact hrecv
  obtain ⟨hst_of, hkey_of⟩ := spqrRecvOf_of_recv_ok i' hrecv'
  rw [gamma_spqrRecvState, gamma_spqrRecvKey, hst, hmsg]
  dsimp only [realOpaqueSem]
  rw [realSpqrRecvStateKg_eq_of_interp hmatch, realSpqrRecvKeyKg_eq_of_interp hmatch, hst_of, hkey_of]
  exact ⟨rfl, rfl⟩

/-- `SignalMessage.verifyMacWithAddresses = true` drops the address check and yields
`SignalMessage.verifyMac = true`. -/
theorem verifyMac_of_verifyMacWithAddresses {F : CryptoGames.LibsignalSession.ShaCompress}
    {m : SignalMessage} {expected : Option HwBytes} {sender receiver : IdentityKey} {macKey : BitVec 256}
    (h : m.verifyMacWithAddresses F expected sender receiver macKey = true) :
    m.verifyMac F sender receiver macKey = true :=
  (Bool.and_eq_true _ _).mp h |>.1

theorem tryDecryptFromRecord_realPEParams_branch {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    {expected : Option HwBytes} {msg : SignalMessage} {msgType : MessageType}
    {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hok : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected msg msgType rc st = (.ok pt, st')) :
    let i' := interpOfParams interp realPEParams
    ∃ (remIk : IdentityKey) (r2 : RatchetState) (mkGen : MessageKeyGenerator) (newPqrState : HwBytes) (pqrKey : Salt),
      st.version.toNat = msg.messageVersion.toNat ∧
      st.remoteIdentity = some remIk ∧
      (spqrV1 realCrypto.F realPqxdhPrims.K).recv st.pqRatchetState msg.pqRatchet = .ok (newPqrState, pqrKey) ∧
      (interpW i').dec (mkGen.generateKeys (cryptoOf' i').F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' i').F pqrKey).iv msg.ciphertext = some pt ∧
      st' = { st with
        rootKey := r2.rootKey
        previousCounter := r2.previousCounter
        senderChain := r2.senderChain
        receiverChains := r2.receiverChains
        pqRatchetState := newPqrState
        pendingPreKey := false } ∧
      DecryptOkBranch (cryptoOf' i') (ratchetStateOf st) remIk st.localIdentity expected msg
        msgType rc pqrKey r2 mkGen := by
  let i' := interpOfParams interp realPEParams
  have hbr := realPEParams_modelHookBridge hmatch
  have hW : SessionState.tryDecryptFromRecordW (cryptoOf' i') (interpW i') (pureSpqrOf i')
      expected msg msgType rc st = (.ok pt, st') := by
    rw [← tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge hbr]; exact hok
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr, hDec, hSt', hBranch⟩ := decryptW_ok_branch hW
  have hmodel : spqrModelOf i' = spqrV1 realCrypto.F realPqxdhPrims.K :=
    spqrModelOf_interpOfParams (realPEParams_modelAgree hmatch)
  refine ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, ?_, hDec, hSt', hBranch⟩
  simpa only [pureSpqrOf, hmodel] using hSpqr

/-- Any byte string `b` parsed by `SignalMessage.tryFrom` has a canonical symbolic representation
in `recvRepresentationsOnKg interp S g tr b` on any trace `tr`. -/
theorem recvRepresentationsOnKg_nonempty_of_tryFrom
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (b : HwBytes) (parsed : SignalMessage)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) :
    ∃ (t : DY.Bytes) (msg : TRSignalMsg), t ∈ recvRepresentationsOnKg interp S g tr b ∧
      parseTrSignalMsg t = some msg ∧
      msg.ratchetKey = x25519KeyTerm parsed.senderRatchetKey.bytes.toList ∧
      msg.ciphertext = litOf parsed.ciphertext ∧
      msg.pqRatchet = litOf parsed.pqRatchet := by
  obtain ⟨v, f, mac, _hv, hb, hmac_len, hv3, hv4, hrk_len, hc_lt, hpc_lt, hver_m, hrk_m, hctr_m, _hpc_m, hct_m⟩ :=
    trWireBytes_covered_uniform b parsed hTryFrom
  let rk_term := x25519KeyTerm f.ratchetKey
  let ct_term := litOf f.ciphertext
  let pq_term := litOf parsed.pqRatchet
  let mac_term := litOf mac
  let wire := DY.TrWire.trWireMsg (UInt8.ofNat f.version) rk_term
    (UInt32.ofNat f.counter) (UInt32.ofNat f.previousCounter) ct_term pq_term v
  let t := DY.Concat.concat wire mac_term
  let msg : TRSignalMsg :=
    { wire := wire
      mac := mac_term
      version := UInt8.ofNat f.version % 16
      ratchetKey := rk_term
      counter := UInt32.ofNat f.counter
      ciphertext := ct_term
      pqRatchet := pq_term }
  have hrk_gamma : gamma interp S g rk_term = f.ratchetKey := gamma_x25519KeyTerm interp S g f.ratchetKey hrk_len
  have hct_gamma : gamma interp S g ct_term = f.ciphertext := gamma_litOf interp S g f.ciphertext
  have hpq_gamma : gamma interp S g pq_term = parsed.pqRatchet := gamma_litOf interp S g parsed.pqRatchet
  have hmac_gamma : gamma interp S g mac_term = mac := gamma_litOf interp S g mac
  have hmac_sym_len : mac_term.length = DY.Trunc.trunc8Length := by
    dsimp only [mac_term]; rw [length_litOf, hmac_len]; rfl
  have hparse : parseTrSignalMsg t = some msg :=
    parseTrSignalMsg_concat_trWireMsg f.version rk_term f.counter f.previousCounter
      ct_term pq_term v mac_term hmac_sym_len
  have hv_toNat : (UInt8.ofNat f.version).toNat = f.version := Nat.mod_eq_of_lt (by omega)
  have hc_toNat : (UInt32.ofNat f.counter).toNat = f.counter := Nat.mod_eq_of_lt hc_lt
  have hpc_toNat : (UInt32.ofNat f.previousCounter).toNat = f.previousCounter := Nat.mod_eq_of_lt hpc_lt
  have hwire_gamma : gamma interp S g wire = trWireBytes (g.addr wire) v f parsed.pqRatchet := by
    dsimp only [wire]
    rw [gamma_trWireMsg, hrk_gamma, hct_gamma, hpq_gamma, hv_toNat, hc_toNat, hpc_toNat]
    cases f; rfl
  have hb_inst : b = trWireBytes (g.addr wire) v f parsed.pqRatchet ++ mac := hb (g.addr wire) parsed.pqRatchet
  have ht_gamma : gamma interp S g t = b := by
    dsimp only [t]; rw [gamma_concat, hwire_gamma, hmac_gamma, ← hb_inst]
  have hmac_len8 : mac.length = 8 := hmac_len
  have htake : b.take (b.length - 8) = trWireBytes (g.addr wire) v f parsed.pqRatchet := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]; exact List.take_left' rfl
  have hdrop : b.drop (b.length - 8) = mac := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]; exact List.drop_left' rfl
  have hknows : t.AttackerKnows tr :=
    DY.Concat.attacker_knows_concat wire mac_term tr (DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _
        (knows_x25519KeyTerm _ _) (knows_litOf _ _) (knows_litOf _ _))
      (knows_litOf _ _)
  have hMem : t ∈ recvRepresentationsOnKg interp S g tr b := by
    refine ⟨hknows, ht_gamma, by rw [hparse]; rfl, fun msg' hmsg' => ?_⟩
    have hmsg_eq : msg' = msg := by rw [hparse] at hmsg'; exact (Option.some.inj hmsg').symm
    subst hmsg_eq
    refine ⟨by dsimp only [msg]; rw [hwire_gamma, htake], by dsimp only [msg]; rw [hmac_gamma, hdrop],
            by
              dsimp only [msg, mac_term]
              unfold spqrHeadedKg litOf
              rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF,
                  DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF,
                  DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF,
                  DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF,
                  DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF,
                  DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF,
                  DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]
              rfl,
            fun m hm_try => ?_⟩
    have hm_parsed : m = parsed := by rw [hTryFrom] at hm_try; exact (Except.ok.inj hm_try).symm
    subst hm_parsed
    refine ⟨by dsimp only [msg]; rw [hct_gamma, hct_m], by dsimp only [msg]; rw [hrk_gamma, hrk_m],
            by dsimp only [msg]; rw [hpq_gamma],
            by dsimp only [msg]; rw [hc_toNat, hctr_m],
            by dsimp only [msg]; rw [u8OfNat_mod16_toNat f.version (by omega), hver_m]⟩
  exact ⟨t, msg, hMem, hparse, by dsimp only [msg, rk_term]; rw [hrk_m],
    by dsimp only [msg, ct_term]; rw [hct_m],
    rfl⟩

/-! ## 2A. `DyWP` Trace/Ghost/Fs Bridges (`0 ≤ nA, nB ≤ 100`) -/

private abbrev TTRStEntryRw := TrStE
private abbrev stepIn_next_rw := @stepIn_next
private abbrev step_le_next_rw := @Symbolic.Proofs.Keygen.SlotEnv.step_le_next
private abbrev runSteps_append_rw := @Symbolic.Proofs.Keygen.SlotEnv.runSteps_append
private abbrev runSteps_le_rw := @Symbolic.Proofs.Keygen.SlotEnv.runSteps_le
private abbrev noCorruptReg_of_matchesEventsAtKeygen := @Symbolic.Proofs.DyWP.TraceWP.noCorruptReg_of_matchesEventsAtKeygen
private abbrev mem_availableStatesKeygen_of_trStateStoredAt := @Symbolic.Proofs.DyWP.TraceWP.mem_availableStatesKeygen_of_trStateStoredAt
private abbrev mem_availableStatesKeygen_of_getLocalState_kg := @Symbolic.Proofs.DyWP.TraceWP.mem_availableStatesKeygen_of_getLocalState
private abbrev macKdfSafe_kg_trunc8_inv_strong := @Symbolic.Proofs.DyWP.TraceWP.macKdfSafe_kg_trunc8_inv_strong
private abbrev spineRkK_recvSeed_runTraceN := @Symbolic.Proofs.DyWP.TraceWP.spineRkK_recvSeed_runTraceN
private abbrev spineRkK_of_skippedKeyStored_runTraceN := @Symbolic.Proofs.DyWP.TraceWP.spineRkK_of_skippedKeyStored_runTraceN
private abbrev honestSkelUniq_of_good_runTraceN := @Symbolic.Proofs.DyWP.TraceWP.honestSkelUniq_of_good_runTraceN
private abbrev plaintextTermsKg_is_randTerm := @Symbolic.Proofs.DyWP.TraceWP.plaintextTermsKg_is_randTerm
private abbrev trunc8_not_mem_plaintextTermsKg := @Symbolic.Proofs.DyWP.TraceWP.trunc8_not_mem_plaintextTermsKg
private abbrev aliceKemLen32_of_matchesEventsKeygen := @Symbolic.Proofs.DyWP.TraceWP.aliceKemLen32_of_matchesEventsKeygen
private abbrev spqrEmptyMsg_false_of_honest_trunc8_kg := @Symbolic.Proofs.DyWP.TraceWP.spqrEmptyMsg_false_of_honest_trunc8
private abbrev dummySetupOfKg := Symbolic.Proofs.DyWP.TraceWP.dummySetupOfKg
private abbrev trRecvFreshAllKg_of_explains := @Symbolic.Proofs.DyWP.TraceWP.trRecvFreshAllKg_of_explains
private abbrev skippedKeySrcLt_runTraceN_kg := @Symbolic.Proofs.DyWP.TraceWP.skippedKeySrcLt_runTraceN
private abbrev append_length_kg := @Symbolic.Proofs.DyWP.TraceWP.append_length
private abbrev at?_eq_some_lt_length_kg := @Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some
private abbrev at?_append_length_kg := @Symbolic.Proofs.DyWP.TraceWP.at?_append_length
private abbrev at?_append_self_kg := @Symbolic.Proofs.DyWP.TraceWP.at?_append_length
private abbrev runSteps_reachable_kg := @Symbolic.Proofs.DyWP.TraceWP.runSteps_reachable
private abbrev step_network_next_kg := Symbolic.Proofs.DyWP.GhostFrame.step_network_next
private theorem runSteps_map_network_le_kg (tr : ExecTrace) : ∀ (ext : List DY.Bytes),
    tr ≤ runSteps (ext.map .network) tr
  | [] => DY.Trace.le_refl _
  | x :: xs =>
    DY.Trace.le_trans _ _ _ (by rw [step_network_next_kg]; exact DY.Trace.append_le tr _)
      (runSteps_map_network_le_kg ((DY.Libsignal.Composed.Refinement.Step.network x).next tr) xs)
private abbrev stepsWF_map_network_kg := Symbolic.Proofs.DyWP.GhostFrame.stepsWF_map_network
private abbrev stateStampsLt_availableStatesKeygen_kg := @Symbolic.Proofs.DyWP.GhostFrame.stateStampsLt_availableStatesKeygen
private abbrev explainsKeygen_of_agree_stampsLt_kg := @Symbolic.Proofs.DyWP.GhostFrame.explainsKeygen_of_agree_stampsLt
private abbrev recvCollisionOnKeygen_append_networks_iff_kg := @Symbolic.Proofs.DyWP.GhostFrame.recvCollisionOnKeygen_append_networks_iff
private abbrev matchesEventsAtKeygen_append_invisible_kg := @Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_append_invisible
private abbrev bobDir_of_recv_step_same_keys_kg := @Symbolic.Proofs.DyWP.FsBootEnv.bobDir_of_step_same_keys

private theorem stepIn_ok_rw (c : DY.ReachabilityConfig) [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (DY.Libsignal.Composed.Refinement.stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem preCond_of_stepIn_kg (c : DY.ReachabilityConfig) [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) (h : reachability.PreCond (DY.Libsignal.Composed.Refinement.stepIn c x) tr) :
    c.PreCond x tr :=
  (inst.pf_pre x tr).mpr h

private theorem spqrInitDirOK_of_getLocalState_runTraceN {ks : KeygenSetup}
    {ss : List DY.Libsignal.Composed.Refinement.Step} {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((getLocalState p stateIdx : Traceful TRState).run (runTraceN ks ss)).1 = some st) :
    SpqrInitDirOK st.spqr :=
  Symbolic.Proofs.DyWP.TraceWP.spqrInitDirOK_of_getLocalState_runTraceN ks ss hst

private theorem hmac_wire_attackerKnows_inv_memo_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step}
    (hreach : (runTraceN ks ss).Reachable reachability)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    {salt₁ seed₁ peerIk myIk mac' inp₀ : DY.Bytes}
    (hseed_kdf : ∃ ck₁ : DY.Bytes, seed₁ = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01))
    (hmac' : mac' = DY.Trunc.trunc8 inp₀) (hinp_ak : inp₀.AttackerKnows (runTraceN ks ss))
    (hsh : (gamma' interp S g inp₀).shape =
      (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ seed₁).macKey
        (DY.Concat.concat peerIk (DY.Concat.concat myIk msg₀.wire)))).shape) :
    let T := runTraceN ks ss
    ∃ salt₀ seed₀ : DY.Bytes, salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T ∧
      (gamma' interp S g salt₀).shape = (gamma' interp S g salt₁).shape ∧
      (gamma' interp S g seed₀).shape = (gamma' interp S g seed₁).shape ∧
      (∀ e ∈ (gamma' interp S g seed₀).memo, e ∈ (gamma' interp S g mac').memo) := by
  obtain ⟨salt₀, seed₀, h1, h2, h3, h4, hm⟩ :=
    Symbolic.Proofs.DyWP.TraceWP.hmac_wire_attackerKnows_inv_memo_of_kdf hreach hparse₀ hseed_kdf hinp_ak hsh
  exact ⟨salt₀, seed₀, h1, h2, h3, h4, fun e he => hmac' ▸
    Symbolic.Swarm.CREF.TR.G1.memo_mem_of_trunc8 interp S g inp₀ (hm e he)⟩

private theorem gamma_eq_of_stampsLt_agree_kg
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g g₁ : Ghost) (ts : Nat)
    (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) (b : DY.Bytes) (h : StampsLt interp S g ts b) :
    gamma interp S g₁ b = gamma interp S g b :=
  Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_gamma (gammaAgreeLt_of_addr_sigma interp S haddr hσ) h

private theorem matchesEventsAtKeygen_visStampsLt_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds bobBk tr ss evs vis}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hreach : tr.Reachable reachability) (hwf : StepsWF ss tr) {ts : Nat} (hlen : (runSteps ss tr).length ≤ ts)
    (htr : TraceEntriesLt interp S g ts (runSteps ss tr)) :
    ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v :=
  Symbolic.Proofs.DyWP.GhostFrame.visStampsLt_of_matchesEventsAtKeygen hlen htr hreach hwf (DY.Trace.le_refl _) hm

private theorem recvRepresentationsOnKg_of_agree_stampsLt_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ts : Nat}
    {tr T : ExecTrace} {b : HwBytes} {t : DY.Bytes} (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i)
    (hle : tr ≤ T) (htr : TraceEntriesLt interp S g ts T) :
    t ∈ recvRepresentationsOnKg interp S g₁ tr b ↔ t ∈ recvRepresentationsOnKg interp S g tr b :=
  Symbolic.Proofs.DyWP.GhostFrame.recvRepresentationsOnKg_congr_of_traceEntriesLt
    (gammaAgreeLt_of_addr_sigma interp S haddr hσ) (g2s_tel_of_le hle htr)

private theorem bobDoneBaseKeysKg_stampsLt_kg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr T : ExecTrace} (hle : tr ≤ T) (htr : TraceEntriesLt interp S g ts T) {ek : DY.Bytes}
    (hek : ek ∈ bobDoneBaseKeysKg tr) :
    StampsLt interp S g ts ek :=
  Symbolic.Proofs.DyWP.GhostFrame.stampsLt_bobDoneBaseKeysKg (g2s_tel_of_le hle htr) hek

private theorem stampsLt_honestSaltsOfKeygen_kg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {ks : KeygenSetup} {ss : List DY.Libsignal.Composed.Refinement.Step} {T : ExecTrace}
    (hle : runTraceN ks ss ≤ T) (htr : TraceEntriesLt interp S g ts T) :
    ∀ s ∈ honestSaltsOfKeygen ks ss, StampsLt interp S g ts s :=
  Symbolic.Proofs.DyWP.GhostFrame.stampsLt_honestSaltsOfKeygen (g2s_tel_of_le hle htr)

private theorem recvCollisionOnKeygen_of_agree_stampsLt_iff_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ts : Nat} {tr : ExecTrace}
    {vis : List VisEntry} {salts : List DY.Bytes} {t : DY.Bytes}
    (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i)
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (hvis : ∀ v ∈ vis, Symbolic.Swarm.CREF.TR.FreshSigma.VisStampsLt interp S g ts v)
    (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s) (ht_lt : StampsLt interp S g ts t) :
    RecvCollisionOnKeygen interp ks S g₁ tr vis salts t ↔ RecvCollisionOnKeygen interp ks S g tr vis salts t :=
  Symbolic.Proofs.DyWP.GhostFrame.recvCollisionOnKeygen_congr_of_gammaAgree
    (gammaAgreeLt_of_addr_sigma interp S haddr hσ)
    hreach hlen (traceEntriesLt_of_reachable interp S g ts hreach hlen)
    hvis hsalts ht_lt

private theorem readCollisionKeygen_of_agree_stampsLt_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ts : Nat} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {evs : List CliEventKg} (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) (hmw : ModelRunWFN ks ss)
    (hlen : (runTraceN ks ss).length ≤ ts) (hrc : ReadCollisionKeygen interp kemKeyGen ks S g₁ ss evs) :
    ReadCollisionKeygen interp kemKeyGen ks S g ss evs := by
  by_contra hnrc
  exact Symbolic.Proofs.DyWP.GhostFrame.readCollisionKeygen_congr_of_gammaAgree
    (gammaAgreeLt_of_addr_sigma interp S haddr hσ)
    (Symbolic.Proofs.DyWP.GhostFrame.gammaAgreeLt_rev_of_addr_sigma interp S haddr hσ)
    hmw hlen
    (traceEntriesLt_of_reachable interp S g ts (Symbolic.Proofs.Keygen.SlotEnv.modelRunWFN_reachable hmw) hlen)
    hnrc hrc

private theorem not_readCollisionKeygen_snoc_signalMsg_decrypt_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss pre : List DY.Libsignal.Composed.Refinement.Step}
    {evs₁ : List CliEventKg} {vis : List VisEntry}
    {ev : RunEvent} {m : DY.Libsignal.Composed.Refinement.Step} {msgIdx : Nat}
    (hm_evs : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs₁ vis)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs₁) (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hm_dec : (∃ p stIdx pqIdx rc, m = .messageDecrypt p stIdx msgIdx pqIdx rc) ∨
      (∃ p stIdx skIdx pqIdx rc, m = .messageDecryptSkipped p stIdx msgIdx skIdx pqIdx rc))
    (hno_col : ∀ t, (runTraceN ks (ss ++ pre)).getMessageSentAt msgIdx = some t →
      ¬ RecvCollisionOnKeygen interp ks S g (runTraceN ks (ss ++ pre)) vis (honestSaltsOfKeygen ks ss) t) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss ++ pre ++ [m]) (evs₁ ++ [.run ev]) := by
  have hm_vis : m.cls ≠ .invisible := by
    rcases hm_dec with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp [DY.Libsignal.Composed.Refinement.Step.cls]
  refine Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1 hm_evs hnrc hpre hm_vis ?_
  rcases hm_dec with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
    exact fun ⟨_, t, _, hsent, hrc⟩ => hno_col t hsent hrc

private theorem stepsWF_append_split_kg (l₁ l₂ : List DY.Libsignal.Composed.Refinement.Step) (tr : ExecTrace)
    (h : StepsWF (l₁ ++ l₂) tr) :
    StepsWF l₁ tr ∧
    StepsWF l₂ (runSteps l₁ tr) :=
  (stepsWF_append_iff l₁ l₂ tr).mp h

private def freezeAddrItemRw (addr₀ : HwBytes) : FieldItem → FieldItem
  | .known 6 kp vp => .extra 6 (.bytes addr₀) kp vp
  | it => it

private def freezeAddrVarRw (addr₀ pq : HwBytes) (v₀ : EncodingVariation) : EncodingVariation :=
  DY.Libsignal.TripleRatchet.Refinement.withSentinel
    { v₀ with fields := (trFields addr₀ v₀ pq).map (freezeAddrItemRw addr₀) }

private theorem trItemEncode_freezeAddrItemRw (addr₀ addr₁ pq : HwBytes) (v₀ : EncodingVariation)
    (fs : List FieldItem) (f : WireFields) (it : FieldItem) :
    trItemEncode addr₁ { v₀ with fields := fs } f pq (freezeAddrItemRw addr₀ it) = trItemEncode addr₀ v₀ f pq it := by
  cases it with
  | known t kp vp =>
    by_cases h6 : t = 6
    · subst h6; rfl
    · by_cases h5 : t = 5
      · subst h5; rfl
      · have hfr : freezeAddrItemRw addr₀ (.known t kp vp) = .known t kp vp := by
          cases t with
          | zero => rfl
          | succ n =>
            rcases n with _ | _ | _ | _ | _ | n
            · rfl
            · rfl
            · rfl
            · rfl
            · exact absurd rfl h5
            · cases n with
              | zero => exact absurd rfl h6
              | succ _ => rfl
        rw [hfr]
        simp only [trItemEncode, h5, h6, ↓reduceIte]
        exact DY.Libsignal.TripleRatchet.Refinement.encode_withFields v₀ fs f (.known t kp vp)
  | extra t x kp vp =>
    exact DY.Libsignal.TripleRatchet.Refinement.encode_withFields v₀ fs f (.extra t x kp vp)

private theorem flatMap_freezeAddrItemRw (addr₀ addr₁ pq : HwBytes) (v₀ : EncodingVariation)
    (fs : List FieldItem) (f : WireFields) :
    ∀ l : List FieldItem, (l.map (freezeAddrItemRw addr₀)).flatMap
        (trItemEncode addr₁ { v₀ with fields := fs } f pq) =
      l.flatMap (trItemEncode addr₀ v₀ f pq)
  | [] => rfl
  | it :: l => by
    simp only [List.map_cons, List.flatMap_cons, trItemEncode_freezeAddrItemRw addr₀ addr₁ pq v₀ fs f it,
      flatMap_freezeAddrItemRw addr₀ addr₁ pq v₀ fs f l]

private theorem trWireBytes_freezeAddrVarRw (addr₀ addr₁ pq : HwBytes) (v₀ : EncodingVariation) (f : WireFields) :
    trWireBytes addr₁ (freezeAddrVarRw addr₀ pq v₀) f pq = trWireBytes addr₀ v₀ f pq := by
  have hne : freezeAddrVarRw addr₀ pq v₀ ≠ canonicalVariation :=
    DY.Libsignal.TripleRatchet.Refinement.withSentinel_ne_canonical _
  unfold trWireBytes
  have htf : trFields addr₁ (freezeAddrVarRw addr₀ pq v₀) pq =
      .known 0 0 0 :: (trFields addr₀ v₀ pq).map (freezeAddrItemRw addr₀) := by
    simp only [trFields, hne, ↓reduceIte]; rfl
  rw [htf]
  have hvl : (freezeAddrVarRw addr₀ pq v₀).versionLowNibble = v₀.versionLowNibble := rfl
  rw [hvl, List.flatMap_cons]
  have h0 : trItemEncode addr₁ (freezeAddrVarRw addr₀ pq v₀) f pq (.known 0 0 0) = [] := rfl
  rw [h0, List.nil_append]
  unfold freezeAddrVarRw DY.Libsignal.TripleRatchet.Refinement.withSentinel
  rw [flatMap_freezeAddrItemRw addr₀ addr₁ pq v₀ _ f (trFields addr₀ v₀ pq)]

private theorem length_trWireMsg_rw (v : UInt8) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) (ev : EncodingVariation) :
    (DY.TrWire.trWireMsg v rk c pc ct pq ev).length = 1 + rk.length + 4 + 4 + ct.length + pq.length := by
  simp only [DY.TrWire.trWireMsg]
  grind [DY.TrWire.TrWireMsg.SubF.length]

private theorem reselect_exists_of_macFn_kg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {body : HwBytes} {m : SignalMessage} (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} (ht₀ : t₀ ∈ recvRepresentationsOnKg interp S g tr body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) {rk : DY.Bytes}
    (hγ_pk : gamma interp S g rk = m.senderRatchetKey.bytes.toList) (hrkK : rk.AttackerKnows tr)
    (macFn : DY.Bytes → DY.Bytes) (hK : ∀ w, w.AttackerKnows tr → (macFn w).AttackerKnows tr)
    (hγ : ∀ w, gamma interp S g w = gamma interp S g msg₀.wire →
      gamma interp S g (macFn w) = gamma interp S g msg₀.mac)
    (hlen : ∀ w, (macFn w).length = DY.Trunc.trunc8Length) (hns : ∀ w, spqrHeadedKg (macFn w) = false) :
    ∃ t₁ msg₁, msg₁.mac = macFn msg₁.wire ∧ gamma interp S g msg₁.wire = gamma interp S g msg₀.wire ∧
      gamma interp S g msg₁.mac = gamma interp S g msg₀.mac ∧
      msg₁.version = msg₀.version ∧
      msg₁.ratchetKey = rk ∧
      msg₁.counter = msg₀.counter ∧
      msg₁.ciphertext = msg₀.ciphertext ∧
      msg₁.pqRatchet = msg₀.pqRatchet ∧
      t₁ = DY.Concat.concat msg₁.wire msg₁.mac ∧
      t₁ ∈ recvRepresentationsOnKg interp S g tr body ∧
      parseTrSignalMsg t₁ = some msg₁ := by
  have hinv : ∃ (v₀ : UInt8) (pc₀ : UInt32) (ev₀ : EncodingVariation), t₀ = DY.Concat.concat msg₀.wire msg₀.mac ∧
      msg₀.mac.length = DY.Trunc.trunc8Length ∧
      msg₀.wire = DY.TrWire.trWireMsg v₀ msg₀.ratchetKey msg₀.counter pc₀ msg₀.ciphertext msg₀.pqRatchet ev₀ ∧
      msg₀.version = v₀ % 16 := by
    obtain ⟨v₀, pc₀, ev₀, hwire₀, hver⟩ := parseTrSignalMsg_eq_some_inv hparse₀
    unfold parseTrSignalMsg at hparse₀
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hparse₀
    obtain ⟨⟨wire, mac⟩, hsp, f, _hwf, hmsg⟩ := hparse₀
    subst hmsg
    dsimp only at hwire₀ ⊢
    obtain ⟨hcat, hlen⟩ := Symbolic.Swarm.CREF.TR.G1.split_eq_some_concat_and_length_tr32 hsp
    have hcat_len : t₀.length = wire.length + mac.length := by
      rw [hcat, DY.Concat.length_concat]
    have hw_pos : wire.length > 0 := by rw [hwire₀, length_trWireMsg_rw]; omega
    have htr8 : DY.Trunc.trunc8Length = 8 := rfl
    have hmac_len : mac.length = DY.Trunc.trunc8Length := by rw [htr8] at hlen ⊢; omega
    exact ⟨v₀, pc₀, ev₀, hcat, hmac_len, hwire₀, hver⟩
  obtain ⟨v₀, pc₀, ev₀, ht₀_cat, hmac₀_len, hwire₀_eq, hver_raw⟩ := hinv
  have hsplit_kn : msg₀.wire.AttackerKnows tr ∧ msg₀.mac.AttackerKnows tr := by
    have hsp := DY.Concat.attacker_knows_split t₀ (t₀.length - DY.Trunc.trunc8Length) tr ht₀.1
    have hlen₀ : t₀.length - DY.Trunc.trunc8Length = msg₀.wire.length := by
      rw [ht₀_cat, DY.Concat.length_concat, hmac₀_len]; omega
    rw [hlen₀, ht₀_cat, DY.Concat.split_concat] at hsp
    exact hsp
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args v₀ msg₀.ratchetKey msg₀.counter pc₀
    msg₀.ciphertext msg₀.pqRatchet ev₀ tr (hwire₀_eq ▸ hsplit_kn.1)
  obtain ⟨hwire₀_take, hmac₀_drop, _hmac₀_ns, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  obtain ⟨hct₀_gam, hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ m htry
  let addr₀ := g.addr (DY.TrWire.trWireMsg v₀ msg₀.ratchetKey msg₀.counter pc₀ msg₀.ciphertext msg₀.pqRatchet ev₀)
  let pqBytes := gamma interp S g msg₀.pqRatchet
  let ev₁ := freezeAddrVarRw addr₀ pqBytes ev₀
  let wire₁ := DY.TrWire.trWireMsg v₀ rk msg₀.counter pc₀ msg₀.ciphertext msg₀.pqRatchet ev₁
  let mac₁ := macFn wire₁
  let t₁ := DY.Concat.concat wire₁ mac₁
  let msg₁ : TRSignalMsg :=
    { wire := wire₁
      mac := mac₁
      version := msg₀.version
      ratchetKey := rk
      counter := msg₀.counter
      ciphertext := msg₀.ciphertext
      pqRatchet := msg₀.pqRatchet }
  have hwire₁_kn : wire₁.AttackerKnows tr :=
    DY.TrWire.attacker_knows_trWireMsg v₀ rk msg₀.counter pc₀
      msg₀.ciphertext msg₀.pqRatchet ev₁ tr hrkK hargs₀.2.1 hargs₀.2.2
  have hmac₁_kn : mac₁.AttackerKnows tr := hK wire₁ hwire₁_kn
  have ht₁_kn : t₁.AttackerKnows tr := DY.Concat.attacker_knows_concat wire₁ mac₁ tr hwire₁_kn hmac₁_kn
  have hmac₁_len : mac₁.length = DY.Trunc.trunc8Length := hlen wire₁
  have hparse₁ : parseTrSignalMsg t₁ = some msg₁ := by
    unfold parseTrSignalMsg
    have hlen₁ : t₁.length - DY.Trunc.trunc8Length = wire₁.length := by
      dsimp only [t₁]; rw [DY.Concat.length_concat, hmac₁_len]; omega
    rw [hlen₁]
    dsimp only [t₁]
    rw [DY.Concat.split_concat]
    dsimp only [wire₁, msg₁]
    simp only [Bind.bind, Pure.pure, Option.bind_some, DY.TrWire.trWireMsgFields?_trWireMsg, ← hver_raw]
  have hwire₁_gamma_eq : gamma interp S g wire₁ = gamma interp S g msg₀.wire := by
    dsimp only [wire₁, ev₁]
    rw [hwire₀_eq, gamma_trWireMsg, gamma_trWireMsg, hγ_pk, hrk₀_gam]
    exact trWireBytes_freezeAddrVarRw addr₀ (g.addr wire₁) pqBytes ev₀ _
  have hmac₁_gamma_eq : gamma interp S g mac₁ = gamma interp S g msg₀.mac := hγ wire₁ hwire₁_gamma_eq
  have hwire₁_take : gamma interp S g wire₁ = body.take (body.length - 8) := hwire₁_gamma_eq.trans hwire₀_take
  have hmac₁_drop : gamma interp S g mac₁ = body.drop (body.length - 8) := hmac₁_gamma_eq.trans hmac₀_drop
  have ht₁_gamma : gamma interp S g t₁ = body := by
    dsimp only [t₁]
    rw [gamma_concat, hwire₁_gamma_eq, hmac₁_gamma_eq, ← gamma_concat, ← ht₀_cat]
    exact ht₀.2.1
  have ht₁_rep : t₁ ∈ recvRepresentationsOnKg interp S g tr body := by
    refine ⟨ht₁_kn, ht₁_gamma, by rw [hparse₁]; rfl, fun msg' hmsg' => ?_⟩
    rw [hparse₁] at hmsg'
    injection hmsg' with hmsg_eq; subst hmsg_eq
    refine ⟨hwire₁_take, hmac₁_drop, hns wire₁, fun m' hm'_try => ?_⟩
    have hm'_eq : m' = m := by rw [htry] at hm'_try; exact (Except.ok.inj hm'_try).symm
    subst hm'_eq
    exact ⟨hct₀_gam, hγ_pk, hpq₀_gam, hctr₀_nat, hver₀_nat⟩
  exact ⟨t₁, msg₁, rfl, hwire₁_gamma_eq, hmac₁_gamma_eq, rfl, rfl, rfl, rfl, rfl, rfl, ht₁_rep, hparse₁⟩

/-! ## Section 2B: Unified G1 MAC-Authenticity & Attacker-Known-Seed Dichotomy (`runTraceN`) -/
private theorem eq_of_shape_eq_serializedIk_rand32
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {u k : DY.Bytes} {t : Nat}
    (hu : u = serializedIk k) (hsh : (gamma' interp S g u).shape = (gamma' interp S g (serializedIk
        (DY.DiffieHellman.dhPk (randTerm t 32)))).shape) :
    u = serializedIk (DY.DiffieHellman.dhPk (randTerm t 32)) := by
  rw [hu] at hsh ⊢
  unfold serializedIk DY.Libsignal.PQXDH.encodeEC at hsh ⊢
  rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hsh
  have hk_sh := (Symbolic.Swarm.CREF.TR.G1.concat_injective hsh).2
  have hk_eq := Symbolic.Swarm.CREF.TR.G1.eq_dhPk_randTerm32_of_shape_eq interp S g t hk_sh.symm
  rw [hk_eq]

private theorem whisperTrialsKeygen_mem_of_recvSeed (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) {st₀ : TRState} {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hst₀ : st₀ ∈ availableStatesKeygen ks tr) (hseed : recvSeed st₀ msg₀ = some mkSeed) :
    ∃ ctx ∈ whisperTrialsKeygen interp ks S g tr msg₀, ctx.peerIk = st₀.peerIk ∧ ctx.myIk = st₀.myIk ∧
      ctx.ownSalts = ownKeysKeygen ks tr st₀ msg₀ ∧
      ctx.seed? = some mkSeed := by
  unfold recvSeed at hseed
  split at hseed
  · next hver =>
    split at hseed
    · cases hseed
    · next c fresh hrc =>
      simp only [Option.map_eq_some_iff] at hseed
      obtain ⟨⟨s, c'⟩, hcmk, rfl⟩ := hseed
      have hc_mem : c ∈ (st₀.toDRState.recv.filter fun c1 =>
              decide (gamma interp S g c1.ratchetKey = gamma interp S g msg₀.ratchetKey)) ++
          match findRecvChain st₀.recv msg₀.ratchetKey, recvHalfStep st₀.toDRState msg₀.ratchetKey with
          | none, some (_, c1) => [c1]
          | _, _ => [] := by
        unfold recvChainFor at hrc
        cases hfind : findRecvChain st₀.toDRState.recv msg₀.ratchetKey with
        | some c0 =>
          have hfind' : findRecvChain st₀.recv msg₀.ratchetKey = some c0 := hfind
          rw [hfind'] at hrc; injection hrc with hpair; cases hpair
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
          · unfold findRecvChain at hfind
            exact List.mem_of_find?_eq_some hfind
          · unfold findRecvChain at hfind
            have hbe : (c.ratchetKey == msg₀.ratchetKey) = true := by
              simpa [DY.Libsignal.TripleRatchet.TRState.toDRState] using List.find?_some hfind
            rw [beq_iff_eq.mp hbe]; exact decide_eq_true rfl
        | none =>
          have hfind' : findRecvChain st₀.recv msg₀.ratchetKey = none := hfind
          rw [hfind'] at hrc
          by_cases hlow : DY.X25519.x25519LowOrder msg₀.ratchetKey = true
          · simp only [hlow, ↓reduceIte] at hrc; cases hrc
          · simp only [hlow, Bool.false_eq_true, ↓reduceIte] at hrc
            injection hrc with hpair; cases hpair
            refine List.mem_append_right _ ?_
            have hhs : recvHalfStep st₀.toDRState msg₀.ratchetKey =
                some ((DY.Libsignal.TripleRatchet.createChain st₀.rk msg₀.ratchetKey st₀.dhs).1,
                  { ratchetKey := msg₀.ratchetKey,
                    chainKey := (DY.Libsignal.TripleRatchet.createChain st₀.rk msg₀.ratchetKey st₀.dhs).2,
                    index := 0, rIdx := st₀.rIdx + 2 }) := by
              unfold recvHalfStep; simp [hlow]
            rw [hhs]; exact List.mem_singleton.mpr rfl
      refine ⟨{ peerIk := st₀.peerIk, myIk := st₀.myIk,
                extra := [c.chainKey, c'.chainKey] ++ DY.Libsignal.TripleRatchet.skippedSeeds c msg₀.counter,
                ownSalts := ownKeysKeygen ks tr st₀ msg₀,
                seed? := some s }, ?_, rfl, rfl, rfl, rfl⟩
      unfold whisperTrialsKeygen
      simp only [hver, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨st₀, hst₀, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc_mem, ?_⟩)⟩
      rw [hcmk]
  · cases hseed

private theorem whisperTrialsKeygen_mem_of_skippedKeyStored (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    {p₀ : Participant} {st₀ : TRState} {msg₀ : TRSignalMsg} {pk mkSeed : DY.Bytes} {rIdx srcIdx skIdx : Nat}
    (hver₀ : msg₀.version = messageVersion) (hst₀ : st₀ ∈ availableStatesKeygen ks tr)
    (hfind₀ : (findRecvChain st₀.toDRState.recv pk).isSome = true) (hlog : tr.EventLoggedAt
      (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo p₀) pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interp S g pk = gamma interp S g msg₀.ratchetKey) :
    ∃ ctx ∈ whisperTrialsKeygen interp ks S g tr msg₀, ctx.peerIk = st₀.peerIk ∧ ctx.myIk = st₀.myIk ∧
      ctx.ownSalts = ownKeysKeygen ks tr st₀ msg₀ ∧
      ctx.seed? = some mkSeed := by
  have hlt : skIdx < tr.length := by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog
    have := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.ProtocolEvent.ExecEntryT TREvent) tr skIdx
    rw [hlog] at this; exact this
  have hget : tr.getEventAt TREvent skIdx =
      some (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo p₀) pk msg₀.counter mkSeed rIdx srcIdx) := by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog; rw [DY.Trace.getEventAt_eq_1, hlog]
  refine ⟨{ peerIk := st₀.peerIk, myIk := st₀.myIk, extra := [],
            ownSalts := ownKeysKeygen ks tr st₀ msg₀,
            seed? := some mkSeed }, ?_, rfl, rfl, rfl, rfl⟩
  unfold whisperTrialsKeygen
  simp only [hver₀, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨st₀, hst₀, List.mem_append_right _ (List.mem_filterMap.mpr ⟨skIdx, List.mem_range.mpr hlt, ?_⟩)⟩
  rw [hget]
  simp only [hfind₀, hγ_rk, and_self, ↓reduceIte, DY.Libsignal.TripleRatchet.DRState.sessionInfo]

private theorem assumedInjectiveKg_trunc8 (x : DY.Bytes) : assumedInjectiveKg (DY.Trunc.trunc8 x) = true := by
  unfold assumedInjectiveKg
  have hv : (DY.Trunc.trunc8 x).view? DY.Trunc.Trunc8.SubF = some { input := x } :=
    DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) { input := x }
  rw [hv]; simp

private theorem spqrHeadedKg_trunc8 (x : DY.Bytes) :
    DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg (DY.Trunc.trunc8 x) = false := by
  have ht : DY.Trunc.trunc8 x = ({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack := rfl
  unfold DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg
  rw [ht, DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _,
    DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF _,
    DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF _,
    DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF _,
    DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF _,
    DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF _,
    DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF _]
  rfl

private theorem g1a_case_split_kg {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    {salts : List DY.Bytes} {b : HwBytes} {t₀ : DY.Bytes} {msg₀ : TRSignalMsg}
    {st₀ : TRState} {mkSeed k_own : DY.Bytes} {ctx : TrialCtxKg} (hM : MatchesEventsKeygen interp kemKeyGen ks S g
      (setupTraceN ks) ss evs vis)
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g (runTraceN ks ss) b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hNotCol : ¬ RecvCollisionOnKeygen interp ks S g
      (runTraceN ks ss) vis salts t₀)
    (hctx : ctx ∈ whisperTrialsKeygen interp ks S g (runTraceN ks ss) msg₀)
    (hpeer : ctx.peerIk = st₀.peerIk) (hmy : ctx.myIk = st₀.myIk)
    (hseed_ctx : ctx.seed? = some mkSeed) (hk_own : k_own ∈ ctx.ownSalts) (hMacBytes : b.drop (b.length - 8) =
      gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire)) :
    let tr := runTraceN ks ss
    mkSeed.AttackerKnows tr ∨
    ∃ (salt₁ mac' inp₀ : DY.Bytes), salt₁ ∈ salts ∧
      (gamma interp S g (trMsgKeys salt₁ mkSeed).cipherKey = gamma interp S g (trMsgKeys k_own mkSeed).cipherKey ∧
       gamma interp S g (trMsgKeys salt₁ mkSeed).macKey = gamma interp S g (trMsgKeys k_own mkSeed).macKey ∧
       gamma interp S g (trMsgKeys salt₁ mkSeed).iv = gamma interp S g (trMsgKeys k_own mkSeed).iv) ∧
      mac' = DY.Trunc.trunc8 inp₀ ∧
      mac'.AttackerKnows tr ∧
      gamma interp S g mac' = gamma interp S g msg₀.mac ∧
      DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg mac' = false ∧
      (gamma' interp S g inp₀).shape =
        (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ mkSeed).macKey
          (DY.Concat.concat st₀.peerIk (DY.Concat.concat st₀.myIk msg₀.wire)))).shape := by
  intro tr
  by_cases hSeedK : mkSeed.AttackerKnows tr
  · exact Or.inl hSeedK
  · right
    have hNotMemo : ¬ DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g
        (fun u => u.AttackerKnows tr) tr vis
        (t₀ :: (whisperTrialsKeygen interp ks S g tr msg₀).flatMap (trialTermsKg salts msg₀)) [] := by
      intro h; apply hNotCol; unfold RecvCollisionOnKeygen
      rw [hparse₀]; exact Or.inl h
    have hNotUnknown : ¬ DY.Libsignal.Composed.Refinement.Keygen.UnknownSeedMacGuessKg interp S g
        (fun u => u.AttackerKnows tr) salts msg₀
        (whisperTrialsKeygen interp ks S g tr msg₀) := by
      intro h; apply hNotCol; unfold RecvCollisionOnKeygen
      rw [hparse₀]; exact Or.inr (Or.inl h)
    have hmac₀_gamma : gamma interp S g msg₀.mac = b.drop (b.length - 8) := (ht₀.2.2.2 msg₀ hparse₀).2.1
    have hmac₀_ns : DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg msg₀.mac = false :=
      (ht₀.2.2.2 msg₀ hparse₀).2.2.1
    have hmac₀_kn : msg₀.mac.AttackerKnows tr :=
      Symbolic.Swarm.CREF.TR.G1.attackerKnows_mac_of_parseTrSignalMsg ht₀.1 hparse₀
    have hmac_ctx : gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey ctx.peerIk ctx.myIk msg₀.wire) =
        gamma interp S g msg₀.mac := by
      rw [hpeer, hmy, hmac₀_gamma, hMacBytes]
    have hExSalt : ∃ salt₁ ∈ salts,
        gamma interp S g (trMsgKeys salt₁ mkSeed).cipherKey = gamma interp S g (trMsgKeys k_own mkSeed).cipherKey ∧
        gamma interp S g (trMsgKeys salt₁ mkSeed).macKey = gamma interp S g (trMsgKeys k_own mkSeed).macKey ∧
        gamma interp S g (trMsgKeys salt₁ mkSeed).iv = gamma interp S g (trMsgKeys k_own mkSeed).iv := by
      by_contra hnone
      apply hNotUnknown
      refine ⟨ctx, hctx, mkSeed, hseed_ctx, k_own, hk_own, hmac_ctx, hSeedK, fun salt hs heq => ?_⟩
      apply hnone
      exact ⟨salt, hs, congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩
    obtain ⟨salt₁, hsalt₁, hTriple⟩ := hExSalt
    let rhsHmac := DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ mkSeed).macKey
      (DY.Concat.concat st₀.peerIk (DY.Concat.concat st₀.myIk msg₀.wire))
    let cmac := computeMac (trMsgKeys salt₁ mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire
    have hcmac_gamma : gamma interp S g cmac = gamma interp S g msg₀.mac := by
      have h1 := Symbolic.Swarm.CREF.TR.G1.gamma_computeMac_congr_macKey interp S g
        (trMsgKeys salt₁ mkSeed).macKey (trMsgKeys k_own mkSeed).macKey
        st₀.peerIk st₀.myIk msg₀.wire hTriple.2.1
      rw [h1, ← hMacBytes, hmac₀_gamma]
    by_cases hcmac_ak : cmac.AttackerKnows tr
    · exact ⟨salt₁, cmac, rhsHmac, hsalt₁, hTriple, rfl, hcmac_ak, hcmac_gamma, spqrHeadedKg_trunc8 rhsHmac, rfl⟩
    · have hcmac_mem_newT : cmac ∈ t₀ :: (whisperTrialsKeygen interp ks S g tr msg₀).flatMap
            (trialTermsKg salts msg₀) := by
        refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ctx, hctx, ?_⟩)
        unfold trialTermsKg
        rw [hseed_ctx, hpeer, hmy]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨salt₁, hsalt₁, ?_⟩)
        exact List.mem_append_left _ (by simp [cmac])
      have hcmac_in_new : (cmac, (gamma' interp S g cmac).shape, gamma interp S g cmac) ∈
          (t₀ :: (whisperTrialsKeygen interp ks S g tr msg₀).flatMap (trialTermsKg salts msg₀)).flatMap
            (fun t => (gamma' interp S g t).memo) :=
        List.mem_flatMap.mpr ⟨cmac, hcmac_mem_newT,
          Symbolic.Swarm.CREF.TR.G1.self_mem_memo_computeMac_tr interp S g _ _ _ _⟩
      have hmac₀_ne : gamma interp S g msg₀.mac ≠ [] := by
        intro hnil
        have hlen8 : (gamma interp S g cmac).length = 8 := by
          unfold cmac computeMac DY.Libsignal.TripleRatchet.hmac
          rw [gamma_trunc8_tr, List.length_take, gamma_kdfExtract_tr, length_hmacWith]
          decide
        rw [hcmac_gamma, hnil] at hlen8; cases hlen8
      have hno : Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded msg₀.mac :=
        Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀
      have hns : notSpqrHeaded msg₀.mac := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg at hmac₀_ns
        unfold notSpqrHeaded
        simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff] at hmac₀_ns
        exact ⟨hmac₀_ns.1.1.1.1.1.1, hmac₀_ns.1.1.1.1.1.2, hmac₀_ns.1.1.1.1.2,
          hmac₀_ns.1.1.1.2, hmac₀_ns.1.1.2, hmac₀_ns.1.2, hmac₀_ns.2⟩
      have hmac₀_in_t₀ : (msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac) ∈
          (gamma' interp S g t₀).memo := by
        rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse₀]
        exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _
          (Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g msg₀.mac hmac₀_ne hns hno)
      have hmac₀_in_new : (msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac) ∈
          (t₀ :: (whisperTrialsKeygen interp ks S g tr msg₀).flatMap (trialTermsKg salts msg₀)).flatMap
            (fun t => (gamma' interp S g t).memo) :=
        List.mem_flatMap.mpr ⟨t₀, List.mem_cons_self, hmac₀_in_t₀⟩
      have hShMac : (gamma' interp S g msg₀.mac).shape = (gamma' interp S g cmac).shape := by
        by_contra hne
        apply hNotMemo
        refine ⟨(msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac), hmac₀_in_new,
          (cmac, (gamma' interp S g cmac).shape, gamma interp S g cmac),
          List.mem_append_right _ hcmac_in_new,
          hne, Or.inr (assumedInjectiveKg_trunc8 rhsHmac), ?_, ?_, hcmac_gamma.symm⟩
        · intro _
          exact ⟨by rw [List.append_nil]; exact trunc8_not_mem_plaintextTermsKg hM rhsHmac,
            assumedInjectiveKg_trunc8 rhsHmac, hcmac_ak⟩
        · intro hpt; rw [List.append_nil] at hpt
          exact False.elim (trunc8_not_mem_plaintextTermsKg hM rhsHmac hpt)
      have hview : DY.Bytes.view? (gamma' interp S g msg₀.mac).shape DY.Trunc.Trunc8.SubF =
          some { input := (gamma' interp S g rhsHmac).shape } := by
        rw [hShMac]
        unfold cmac computeMac
        rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_trunc8_tr]
        exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _
      obtain ⟨inp₀, hmac_eq, hsh_inp⟩ :=
        (Symbolic.Swarm.CREF.TR.RecvDecStep.view?_trunc8_shape_eq_some_iff interp S g msg₀.mac
          (gamma' interp S g rhsHmac).shape).mp hview
      exact ⟨salt₁, msg₀.mac, inp₀, hsalt₁, hTriple, hmac_eq, hmac₀_kn, rfl, hmac₀_ns, hsh_inp⟩

private theorem g1cAttackerBuiltSeedExcl_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step}
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hKem32 : Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interp S g (runTraceN ks ss))
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    {salt₁ mkSeed peerIk myIk mac' inp₀ : DY.Bytes} {b_p : Bool}
    (hseed_kdf : ∃ ck₁ : DY.Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01)) (hspine : SpineRkK
      (·.AttackerKnows (runTraceN ks ss))
      (LoggedIkmRk (runTraceN ks ss))
      b_p mkSeed)
    (hgood : Good (runTraceN ks ss) mkSeed) (hnk : ¬ mkSeed.AttackerKnows (runTraceN ks ss))
    (hmac' : mac' = DY.Trunc.trunc8 inp₀) (hinp_ak : inp₀.AttackerKnows (runTraceN ks ss))
    (hsh : (gamma' interp S g inp₀).shape =
      (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ mkSeed).macKey
        (DY.Concat.concat peerIk (DY.Concat.concat myIk msg₀.wire)))).shape) :
    False := by
  obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh, hmemo₀⟩ :=
    hmac_wire_attackerKnows_inv_memo_kg hreach hparse₀ hseed_kdf hmac' hinp_ak hsh
  have hv := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_and_ikmHolesK hspine
  exact Symbolic.Swarm.CREF.TR.G1.Spine.false_of_oneSidedPeelAK interp S g hreach
    (Symbolic.Swarm.CREF.TR.G1.Spine.spineDown_good hreach)
    (fun h => Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.ikmHolesKemK_of_loggedIkmRk interp S g hreach hKem32 h)
    (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.seedSepAK_good_of_reachable interp S g hreach hKem32 mac' mkSeed)
    hv hgood hnk hseed₀_ak hmemo₀ (fun _ he => he) hseed₀_sh

private def AuthenticDecryptRepKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (b ptext : HwBytes) (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed : DY.Bytes) : Prop :=
  ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt : DY.Bytes),
    t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr b ∧
    t'.AttackerKnows tr ∧
    pqSalt.AttackerKnows tr ∧
    gamma interp S g t' = b ∧
    parseTrSignalMsg t' = some msg' ∧
    msg'.version = msg₀.version ∧
    msg'.ratchetKey = msg₀.ratchetKey ∧
    msg'.counter = msg₀.counter ∧
    gamma interp S g msg'.pqRatchet = gamma interp S g msg₀.pqRatchet ∧
    DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
    msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
    DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv msg'.ciphertext = some ptTerm ∧
    gamma interp S g ptTerm = ptext

private theorem recv_mac_authentic_or_seed_known_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step} {evs : List CliEventKg}
    {vis : List VisEntry} {salts : List DY.Bytes} {b ptext : HwBytes} {parsed : SignalMessage}
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} {st₀ : TRState} {mkSeed k_own : DY.Bytes} {ctx : TrialCtxKg} {b_p : Bool}
    (hEq : ExternCryptoLawsHold interp) (hgwf : GhostWFKeygen ks g vis)
    (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis)
    (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g (runTraceN ks ss) b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollisionOnKeygen interp ks S g (runTraceN ks ss) vis salts t₀)
    (hst₀ : st₀ ∈ availableStatesKeygen ks (runTraceN ks ss)) (hctx : ctx ∈ whisperTrialsKeygen interp ks S g
      (runTraceN ks ss) msg₀)
    (hpeer : ctx.peerIk = st₀.peerIk) (hmy : ctx.myIk = st₀.myIk)
    (hseed_ctx : ctx.seed? = some mkSeed) (hk_own : k_own ∈ ctx.ownSalts)
    (hseed_kdf : ∃ ck₁ : DY.Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01)) (hspine : SpineRkK
      (·.AttackerKnows (runTraceN ks ss))
      (LoggedIkmRk (runTraceN ks ss))
      b_p mkSeed)
    (hgood : Good (runTraceN ks ss) mkSeed) (hMacBytes : b.drop (b.length - 8) =
      gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interp aesCbcDecryptSymbol [parsed.ciphertext, gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    let tr := runTraceN ks ss
    mkSeed.AttackerKnows tr ∨ AuthenticDecryptRepKg interp S g tr b ptext msg₀ st₀ mkSeed := by
  intro tr
  by_cases hSeedK : mkSeed.AttackerKnows tr
  · exact Or.inl hSeedK
  · right
    have hKem32 := aliceKemLen32_of_matchesEventsKeygen hgwf hM
    have hnc := noCorruptReg_of_matchesEventsAtKeygen hM
    rcases g1a_case_split_kg hM ht₀ hparse₀ hNotCol hctx hpeer hmy hseed_ctx hk_own hMacBytes with
      hSeedK' | ⟨salt₁, mac', inp₀, _hsalt₁, hTriple, hmac_eq, hmac'_kn, hmac'_gam, hmac'_ns, hsh_inp⟩
    · exact False.elim (hSeedK hSeedK')
    · have htrunc_ak : (DY.Trunc.trunc8 inp₀).AttackerKnows tr := hmac_eq ▸ hmac'_kn
      have hnot_inp : ¬ inp₀.AttackerKnows tr := fun hinp_ak =>
        g1cAttackerBuiltSeedExcl_kg hreach hKem32 hparse₀ hseed_kdf hspine hgood hSeedK hmac_eq hinp_ak hsh_inp
      rcases macKdfSafe_kg_trunc8_inv_strong ks ss inp₀ hreach htrunc_ak with
        hinp_ak | ⟨pqSalt', seed', myIk', peerIk', a', ns', pn', m', pqMsg', t_s, st_s,
          hinp_eq, hpq_ak, ht'_ak, ha_eq, hst_s, hmyIk_s, hpeerIk_s, hseed_s⟩
      · exact False.elim (hnot_inp hinp_ak)
      · have hempty_pq : DY.Spqr.spqrEmptyMsg pqMsg' = false :=
          spqrEmptyMsg_false_of_honest_trunc8_kg hreach (hinp_eq ▸ htrunc_ak) (hinp_eq ▸ hnot_inp)
        have hmac_eq' : mac' = computeMac (trMsgKeys pqSalt' seed').macKey
            myIk' peerIk' (trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
              (DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m')
              pqMsg') := by
          unfold computeMac; rw [← hinp_eq]; exact hmac_eq
        have hsh_inp' : (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt' seed').macKey
              (DY.Concat.concat myIk' (DY.Concat.concat peerIk' (trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
                  (DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m')
                  pqMsg'))))).shape =
            (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ mkSeed).macKey
              (DY.Concat.concat st₀.peerIk (DY.Concat.concat st₀.myIk msg₀.wire)))).shape := by
          rw [← hinp_eq]; exact hsh_inp
        obtain ⟨hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh⟩ :=
          Symbolic.Swarm.CREF.TR.G1.shape_inp_honest_inj interp S g hsh_inp'
        obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := parseTrSignalMsg_eq_some_inv hparse₀
        have hwire_sh' : (gamma' interp S g (DY.TrWire.trWireMsg messageVersion (DY.DiffieHellman.dhPk a') ns' pn'
              (DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m')
              pqMsg' DY.TrWire.canonicalVariation)).shape =
            (gamma' interp S g (DY.TrWire.trWireMsg v₀ msg₀.ratchetKey msg₀.counter pc₀
              msg₀.ciphertext msg₀.pqRatchet ev₀)).shape := by
          rw [← hwire₀_eq]; exact hwire_sh
        obtain ⟨_, _, hrk_sh, hctr_eq, _, hsh_ct, hsh_pq, _⟩ :=
          Symbolic.Swarm.CREF.TR.G1.trWireMsg_shape_eq_imp_addr_eq interp interp S S g g
            messageVersion (DY.DiffieHellman.dhPk a') ns' pn'
            (DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m')
            pqMsg' DY.TrWire.canonicalVariation
            v₀ msg₀.ratchetKey msg₀.counter pc₀ msg₀.ciphertext msg₀.pqRatchet ev₀ hwire_sh'
        have hrk_eq : DY.DiffieHellman.dhPk a' = msg₀.ratchetKey := by
          rw [ha_eq] at hrk_sh ⊢
          exact Symbolic.Swarm.CREF.TR.G1.eq_dhPk_randTerm32_of_shape_eq interp S g t_s hrk_sh
        have hseed_eq : seed' = mkSeed := by
          rw [← hseed_s] at hseed_sh ⊢
          exact honestSkelUniq_of_good_runTraceN interp S g hreach hKem32 hst_s hgood hseed_sh
        have hst₀_ik := serIkRand32Ok_of_mem_availableStatesKeygen hreach hnc hst₀
        have hst_s_ik := serIkRand32Ok_of_mem_availableStatesKeygen hreach hnc hst_s
        obtain ⟨t₁, hmy₀⟩ := hst₀_ik.1
        obtain ⟨t₂, hpeer₀⟩ := hst₀_ik.2.1
        obtain ⟨ts1, hmy_s⟩ := hst_s_ik.1
        obtain ⟨ts2, hpeer_s⟩ := hst_s_ik.2.1
        have hmyIk_eq : myIk' = st₀.peerIk := by
          rw [hpeer₀] at hmyIk_sh ⊢
          exact eq_of_shape_eq_serializedIk_rand32 interp S g (hmyIk_s.symm.trans hmy_s) hmyIk_sh
        have hpeerIk_eq : peerIk' = st₀.myIk := by
          rw [hmy₀] at hpeerIk_sh ⊢
          exact eq_of_shape_eq_serializedIk_rand32 interp S g (hpeerIk_s.symm.trans hpeer_s) hpeerIk_sh
        have hDecOk_salt₁ : interp aesCbcDecryptSymbol [parsed.ciphertext,
             gamma interp S g (trMsgKeys salt₁ mkSeed).cipherKey,
             (gamma interp S g (trMsgKeys salt₁ mkSeed).iv).take 16] = some ptext := by
          rw [hTriple.1, hTriple.2.2]; exact hDecOk
        let ct_s := DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m'
        let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn' ct_s pqMsg'
        let t' := DY.Concat.concat wire_s mac'
        let msg' : TRSignalMsg :=
          { wire := wire_s, mac := mac', version := messageVersion,
            ratchetKey := DY.DiffieHellman.dhPk a', counter := ns',
            ciphertext := ct_s, pqRatchet := pqMsg' }
        have ht'_kn : t'.AttackerKnows tr := by dsimp only [t']; rw [hmac_eq]; exact ht'_ak
        have hpq_gamma : gamma interp S g pqSalt' = gamma interp S g salt₁ :=
          gamma_eq_of_shape_eq interp S g pqSalt' salt₁ hpq_sh
        have hseed_gamma : gamma interp S g seed' = gamma interp S g mkSeed :=
          gamma_eq_of_shape_eq interp S g seed' mkSeed hseed_sh
        have hwire_gamma_eq : gamma interp S g wire_s = gamma interp S g msg₀.wire :=
          gamma_eq_of_shape_eq interp S g wire_s msg₀.wire hwire_sh
        have hct_gamma_eq : gamma interp S g ct_s = gamma interp S g msg₀.ciphertext :=
          gamma_eq_of_shape_eq interp S g ct_s msg₀.ciphertext hsh_ct
        have hpqMsg_gamma_eq : gamma interp S g pqMsg' = gamma interp S g msg₀.pqRatchet :=
          gamma_eq_of_shape_eq interp S g pqMsg' msg₀.pqRatchet hsh_pq
        have hrk_gamma_eq : gamma interp S g (DY.DiffieHellman.dhPk a') = gamma interp S g msg₀.ratchetKey :=
          gamma_eq_of_shape_eq interp S g (DY.DiffieHellman.dhPk a') msg₀.ratchetKey hrk_sh
        obtain ⟨hwire₀_take, hmac₀_drop, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
        have hwire_take : gamma interp S g wire_s = b.take (b.length - 8) := hwire_gamma_eq.trans hwire₀_take
        have hmac'_drop : gamma interp S g mac' = b.drop (b.length - 8) := hmac'_gam.trans hmac₀_drop
        have ht'_gamma : gamma interp S g t' = b := by
          dsimp only [t']
          rw [Symbolic.Swarm.CREF.TR.gamma_concat, hwire_take, hmac'_drop, List.take_append_drop]
        have hparse' : parseTrSignalMsg t' = some msg' := by
          dsimp only [t', msg']
          rw [hmac_eq']
          exact Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_trHonestWireMsg_computeMac
            (DY.DiffieHellman.dhPk a') ns' pn' ct_s pqMsg'
            (trMsgKeys pqSalt' seed').macKey myIk' peerIk'
        have ht'_mem : t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr b := by
          refine ⟨ht'_kn, ht'_gamma, by rw [hparse']; rfl, fun msg1 hmsg1 => ?_⟩
          rw [hparse'] at hmsg1; injection hmsg1 with hmsg1; subst hmsg1
          refine ⟨hwire_take, hmac'_drop, hmac'_ns, fun m1 hm1 => ?_⟩
          obtain ⟨hct_m, hrk_m, hpq_m, hctr_m, hver_m⟩ := htry₀ m1 hm1
          exact ⟨hct_gamma_eq.trans hct_m, hrk_gamma_eq.trans hrk_m, hpqMsg_gamma_eq.trans hpq_m,
            by dsimp only [msg']; rw [hctr_eq, hctr_m],
            by dsimp only [msg']; rw [hver₀.symm, hver_m]⟩
        obtain ⟨hct₀_parsed, _, _, _, _⟩ := htry₀ parsed hTryFrom
        have hm_ptext : gamma interp S g m' = ptext :=
          Symbolic.Swarm.CREF.TR.G1.gamma_m_eq_ptext_of_decOk interp hEq S g hpq_gamma hseed_gamma
            (hct_gamma_eq.trans hct₀_parsed) hDecOk_salt₁
        refine ⟨t', msg', m', pqSalt', ht'_mem, ht'_kn, hpq_ak, ht'_gamma, hparse',
          hver₀.symm, hrk_eq, hctr_eq, hpqMsg_gamma_eq, hempty_pq, ?_, ?_, hm_ptext⟩
        · dsimp only [msg']; rw [← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]; exact hmac_eq'
        · dsimp only [msg', ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _

/-! ### Section 2B-2: Honest `SendMsg` Extraction, Forged Wire Witness, and Unified G1 Decrypt Witness -/

private theorem paddedVarint_zero_len_le_kg : ∀ (k n : Nat), n < 128 ^ (k + 1) → (paddedVarint n 0).length ≤ k + 1
  | 0, n, hn => by
    rw [paddedVarint]
    simp only [show n < 128 by omega, and_self, ↓reduceIte, List.length_singleton, Nat.le_refl]
  | k + 1, n, hn => by
    rw [paddedVarint]
    by_cases h128 : n < 128
    · simp only [h128, and_self, ↓reduceIte, List.length_singleton]; omega
    · simp only [h128, false_and, ↓reduceIte, List.length_cons]
      have hdiv : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.pow_succ] at hn; omega
      have ih := paddedVarint_zero_len_le_kg k (n / 128) hdiv
      omega

private theorem paddedVarint_zero_len_le_10_kg {n : Nat} (hn : n < 2 ^ 64) : (paddedVarint n 0).length ≤ 10 :=
  paddedVarint_zero_len_le_kg 9 n (by omega)

private theorem fieldWF_bytes_zero_kg {tag : Nat} {b : HwBytes}
    (ht1 : 1 ≤ tag) (ht2 : tag ≤ 6) (hb : b.length < 2 ^ 64) (hwt : WireTypeOk tag (.bytes b)) :
    DY.Libsignal.Refinement.FieldWF tag 0 0 (.bytes b) where
  tag_pos := ht1
  tag_lt := by omega
  key_len := paddedVarint_zero_len_le_10_kg (by simp [DY.TrWire.PbValue.wireType, CryptoVerification.LibsignalProtoCodec.WireType.toNat]; omega)
  head_lt := hb
  head_len := paddedVarint_zero_len_le_10_kg hb
  wireType := hwt

private theorem fieldWF_varint_zero_kg {tag n : Nat} (ht1 : 1 ≤ tag) (ht2 : tag ≤ 6) (hn : n < 2 ^ 64)
    (hwt : WireTypeOk tag (.varint n)) :
    DY.Libsignal.Refinement.FieldWF tag 0 0 (.varint n) where
  tag_pos := ht1
  tag_lt := by omega
  key_len := paddedVarint_zero_len_le_10_kg (by simp [DY.TrWire.PbValue.wireType, CryptoVerification.LibsignalProtoCodec.WireType.toNat]; omega)
  head_lt := hn
  head_len := paddedVarint_zero_len_le_10_kg hn
  wireType := hwt

private theorem trWireBytes_canonical_drop_one_kg (addr pq : HwBytes) (f : WireFields) :
    (DY.Libsignal.Refinement.trWireBytes addr DY.Libsignal.Refinement.canonicalVariation f pq).drop 1 =
      encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
      (encodeField 2 0 0 (.varint f.counter) ++
      (encodeField 3 0 0 (.varint f.previousCounter) ++
      (encodeField 4 0 0 (.bytes f.ciphertext) ++
      ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
       (if addr = [] then [] else encodeField 6 0 0 (.bytes addr)))))) := by
  rw [DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
  simp [DY.Libsignal.Refinement.encodeWith, DY.Libsignal.Refinement.canonicalVariation,
    DY.TrWire.FieldItem.encode, DY.Libsignal.Refinement.knownValue?, List.append_assoc]

private theorem le_length_encodeField_bytes_kg (tag : Nat) (b : HwBytes) :
    b.length ≤ (encodeField tag 0 0 (.bytes b)).length := by
  simp only [encodeField, List.length_append]; omega

private theorem tryFrom_ok_pqRatchet_kg {b : HwBytes} {m : SignalMessage}
    (htry : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    ∃ p : CryptoGames.LibsignalSession.ProtoSignalMessage,
      protoSignalCodec.decode ((b.take (b.length - 8)).drop 1) = some p ∧
      m.pqRatchet = p.pqRatchet.getD [] := by
  unfold SignalMessage.tryFrom at htry
  dsimp only at htry
  split at htry
  · cases htry
  · split at htry
    · cases htry
    · split at htry
      · cases htry
      · split at htry
        · rename_i p hp
          cases hrk : p.ratchetKey with
          | none => simp [hrk] at htry
          | some rk =>
            simp only [hrk] at htry
            cases hdes : PublicKey.deserialize rk with
            | error _ => simp [hdes, Bind.bind, Except.bind] at htry
            | ok srk =>
              simp only [hdes] at htry
              cases hctr : p.counter with
              | none => simp [hctr, Bind.bind, Except.bind, throw, MonadExcept.throw] at htry
              | some ctr =>
                simp only [hctr] at htry
                cases hct : p.ciphertext with
                | none => simp [hct, Bind.bind, Except.bind, throw, MonadExcept.throw] at htry
                | some ct =>
                  simp only [hct, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at htry
                  subst htry
                  exact ⟨p, hp, rfl⟩
        · cases htry

private theorem tryFrom_trWireBytes_canonical_pqRatchet_kg
    {addr pq mac : HwBytes} {f : WireFields} {m : SignalMessage}
    (hc_lt : f.counter < 2 ^ 64) (hpc_lt : f.previousCounter < 2 ^ 64) (hmac : mac.length = 8)
    (hlen : (DY.Libsignal.Refinement.trWireBytes addr
      DY.Libsignal.Refinement.canonicalVariation f pq ++ mac).length < 2 ^ 64)
    (htry : SignalMessage.tryFrom protoSignalCodec (DY.Libsignal.Refinement.trWireBytes addr
        DY.Libsignal.Refinement.canonicalVariation f pq ++ mac) = .ok m) :
    m.pqRatchet = pq := by
  obtain ⟨p, hp, hm_pq⟩ := tryFrom_ok_pqRatchet_kg htry
  have htake : (DY.Libsignal.Refinement.trWireBytes addr DY.Libsignal.Refinement.canonicalVariation f pq ++ mac).take
      ((DY.Libsignal.Refinement.trWireBytes addr DY.Libsignal.Refinement.canonicalVariation f pq ++ mac).length - 8) =
      DY.Libsignal.Refinement.trWireBytes addr DY.Libsignal.Refinement.canonicalVariation f pq := by
    rw [List.length_append, hmac, Nat.add_sub_cancel, List.take_left' rfl]
  rw [htake, trWireBytes_canonical_drop_one_kg] at hp
  have hdrop_len : ((DY.Libsignal.Refinement.trWireBytes addr
      DY.Libsignal.Refinement.canonicalVariation f pq).drop 1).length < 2 ^ 64 := by
    rw [List.length_drop]; simp only [List.length_append] at hlen; omega
  rw [trWireBytes_canonical_drop_one_kg] at hdrop_len
  simp only [List.length_append] at hdrop_len
  have h1_lt : (0x05#8 :: f.ratchetKey).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (le_length_encodeField_bytes_kg 1 _) (by omega)
  have h4_lt : f.ciphertext.length < 2 ^ 64 := Nat.lt_of_le_of_lt (le_length_encodeField_bytes_kg 4 _) (by omega)
  have hwf1 := fieldWF_bytes_zero_kg (tag := 1) (by omega) (by omega) h1_lt (by simp [WireTypeOk])
  have hwf2 := fieldWF_varint_zero_kg (tag := 2) (by omega) (by omega) hc_lt (by simp [WireTypeOk])
  have hwf3 := fieldWF_varint_zero_kg (tag := 3) (by omega) (by omega) hpc_lt (by simp [WireTypeOk])
  have hwf4 := fieldWF_bytes_zero_kg (tag := 4) (by omega) (by omega) h4_lt (by simp [WireTypeOk])
  let m0 := emptyProtoSignalMessage
  let m1 := setField m0 1 (.bytes (0x05#8 :: f.ratchetKey))
  let m2 := setField m1 2 (.varint f.counter)
  let m3 := setField m2 3 (.varint f.previousCounter)
  let m4 := setField m3 4 (.bytes f.ciphertext)
  have htail_loop : ∃ r : CryptoGames.LibsignalSession.ProtoSignalMessage,
      CryptoVerification.LibsignalProtoCodec.LoopsTo m4 ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
         (if addr = [] then [] else encodeField 6 0 0 (.bytes addr))) r ∧
      r.pqRatchet.getD [] = pq := by
    by_cases hpq : pq = [] <;> by_cases ha : addr = []
    · simp only [hpq, ha, ↓reduceIte, List.append_nil]
      exact ⟨m4, loopsTo_nil m4, by simp [m4, m3, m2, m1, m0, setField, emptyProtoSignalMessage]⟩
    · simp only [hpq, ha, ↓reduceIte, List.nil_append] at hdrop_len ⊢
      have h6_lt : addr.length < 2 ^ 64 := Nat.lt_of_le_of_lt (le_length_encodeField_bytes_kg 6 _) (by omega)
      have hwf6 := fieldWF_bytes_zero_kg (tag := 6) (by omega) (by omega) h6_lt (by simp [WireTypeOk])
      refine ⟨setField m4 6 (.bytes addr), ?_, ?_⟩
      · rw [← List.append_nil (encodeField 6 0 0 (.bytes addr))]
        exact loopsTo_encodeField m4 _ 6 0 0 (.bytes addr) [] hwf6 (loopsTo_nil _)
      · simp [m4, m3, m2, m1, m0, setField, emptyProtoSignalMessage]
    · simp only [hpq, ha, ↓reduceIte, List.append_nil] at hdrop_len ⊢
      have h5_lt : pq.length < 2 ^ 64 := Nat.lt_of_le_of_lt (le_length_encodeField_bytes_kg 5 _) (by omega)
      have hwf5 := fieldWF_bytes_zero_kg (tag := 5) (by omega) (by omega) h5_lt (by simp [WireTypeOk])
      refine ⟨setField m4 5 (.bytes pq), ?_, ?_⟩
      · rw [← List.append_nil (encodeField 5 0 0 (.bytes pq))]
        exact loopsTo_encodeField m4 _ 5 0 0 (.bytes pq) [] hwf5 (loopsTo_nil _)
      · simp [setField]
    · simp only [hpq, ha, ↓reduceIte] at hdrop_len ⊢
      have h5_lt : pq.length < 2 ^ 64 := Nat.lt_of_le_of_lt (le_length_encodeField_bytes_kg 5 _) (by omega)
      have h6_lt : addr.length < 2 ^ 64 := Nat.lt_of_le_of_lt (le_length_encodeField_bytes_kg 6 _) (by omega)
      have hwf5 := fieldWF_bytes_zero_kg (tag := 5) (by omega) (by omega) h5_lt (by simp [WireTypeOk])
      have hwf6 := fieldWF_bytes_zero_kg (tag := 6) (by omega) (by omega) h6_lt (by simp [WireTypeOk])
      let m5 := setField m4 5 (.bytes pq)
      refine ⟨setField m5 6 (.bytes addr), ?_, ?_⟩
      · refine loopsTo_encodeField m4 _ 5 0 0 (.bytes pq) _ hwf5 ?_
        rw [← List.append_nil (encodeField 6 0 0 (.bytes addr))]
        exact loopsTo_encodeField m5 _ 6 0 0 (.bytes addr) [] hwf6 (loopsTo_nil _)
      · simp [m5, setField]
  obtain ⟨r, hloop_tail, hr_pq⟩ := htail_loop
  have hloop : CryptoVerification.LibsignalProtoCodec.LoopsTo m0
      (encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
      (encodeField 2 0 0 (.varint f.counter) ++
      (encodeField 3 0 0 (.varint f.previousCounter) ++
      (encodeField 4 0 0 (.bytes f.ciphertext) ++
      ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
       (if addr = [] then [] else encodeField 6 0 0 (.bytes addr))))))) r :=
    loopsTo_encodeField m0 r 1 0 0 _ _ hwf1 (loopsTo_encodeField m1 r 2 0 0 _ _ hwf2
        (loopsTo_encodeField m2 r 3 0 0 _ _ hwf3 (loopsTo_encodeField m3 r 4 0 0 _ _ hwf4 hloop_tail)))
  have hdec_eq : protoSignalCodec.decode (encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
      (encodeField 2 0 0 (.varint f.counter) ++
      (encodeField 3 0 0 (.varint f.previousCounter) ++
      (encodeField 4 0 0 (.bytes f.ciphertext) ++
      ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
       (if addr = [] then [] else encodeField 6 0 0 (.bytes addr))))))) = some r :=
    hloop _ (Nat.le_refl _)
  rw [hdec_eq] at hp; injection hp with hpr; subst hpr
  exact hm_pq.trans hr_pq

private def encWireKg (st : TRState) (coinsLen ts : Nat) : DY.Bytes :=
  let m := randTerm ts 32
  let coinsTerm := randTerm (ts + 1) coinsLen
  let (_, key, pqMsg) := DY.Spqr.spqrSend st.spqr coinsTerm
  let (_, seed) := DY.Libsignal.TripleRatchet.kdfCk st.cks
  let keys := trMsgKeys key seed
  trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn (DY.SymEnc.symEnc keys.cipherKey keys.iv m) pqMsg

private def encMacKg (st : TRState) (coinsLen ts : Nat) : DY.Bytes :=
  let coinsTerm := randTerm (ts + 1) coinsLen
  let (_, key, _) := DY.Spqr.spqrSend st.spqr coinsTerm
  let (_, seed) := DY.Libsignal.TripleRatchet.kdfCk st.cks
  let keys := trMsgKeys key seed
  computeMac keys.macKey st.myIk st.peerIk (encWireKg st coinsLen ts)

private def encMsgKg (st : TRState) (coinsLen ts : Nat) : DY.Bytes :=
  DY.Concat.concat (encWireKg st coinsLen ts) (encMacKg st coinsLen ts)

private def encTrPreKg (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat) (st : TRState) :
    ExecTrace :=
  let m := randTerm tr.length 32
  let coinsTerm := randTerm (tr.length + 1) coinsLen
  let (spqr', key, _) := DY.Spqr.spqrSend st.spqr coinsTerm
  let (cks', seed) := DY.Libsignal.TripleRatchet.kdfCk st.cks
  let st' : TRState := { st with cks := cks', ns := st.ns + 1, spqr := spqr' }
  (((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
    (⟨key⟩ : DY.Network.ExecEntryT)).append
    (⟨DY.Libsignal.TripleRatchet.TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m⟩ :
      Symbolic.Swarm.COMPOSED.CompTrace.TREntry)).append
    (⟨MessageKey (st.sessionInfo me) .sender seed key st.ns
      st.rIdx stateIdx⟩ : Symbolic.Swarm.COMPOSED.CompTrace.TREntry)).append
    (⟨⟨me, st'⟩⟩ : TTRStEntryRw)

private def encTrKg (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat) (st : TRState) :
    ExecTrace :=
  (encTrPreKg tr me stateIdx coinsLen st).append (⟨encMsgKg st coinsLen tr.length⟩ : DY.Network.ExecEntryT)

private theorem encTrPreKg_length (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) : (encTrPreKg tr me stateIdx coinsLen st).length = tr.length + 6 := by
  simp only [encTrPreKg, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]

private theorem encTrKg_length (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) : (encTrKg tr me stateIdx coinsLen st).length = tr.length + 7 := by
  simp only [encTrKg, encTrPreKg_length, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]

private theorem lastSent_encTrKg (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat) (st : TRState) :
    lastSent tr (encTrKg tr me stateIdx coinsLen st) = some (encMsgKg st coinsLen tr.length) := by
  unfold lastSent
  rw [encTrKg_length]
  simp only [show tr.length < tr.length + 7 by omega, ↓reduceIte]
  rw [show tr.length + 7 - 1 = (encTrPreKg tr me stateIdx coinsLen st).length by
      rw [encTrPreKg_length]; omega]
  change ((encTrPreKg tr me stateIdx coinsLen st).append
    (⟨encMsgKg st coinsLen tr.length⟩ : DY.Network.ExecEntryT)).getMessageSentAt
    (encTrPreKg tr me stateIdx coinsLen st).length = some (encMsgKg st coinsLen tr.length)
  rw [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?_append]

private theorem encMsg_attackerKnows_encTrKg (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) :
    (encMsgKg st coinsLen tr.length).AttackerKnows (encTrKg tr me stateIdx coinsLen st) :=
  DY.Bytes.AttackerKnows.prove_from_base _ _ ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net
      (encTrPreKg tr me stateIdx coinsLen st) (encMsgKg st coinsLen tr.length) _).mpr (.inl rfl))

private theorem step_messageEncrypt_ok_kg {me : Participant} {stateIdx coinsLen pqIdx : Nat} {tr : ExecTrace}
    (hloc : (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk tr)
    (hok : (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr = true) :
    pqIdx = tr.length + 2 ∧
    ∃ st : TRState, TRStateStoredAt me st stateIdx tr ∧
      (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr =
        encTrKg tr me stateIdx coinsLen st := by
  have hok_act : ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).1.isSome = true := by
    have h1 := stepIn_ok_rw DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr
    exact h1.symm.trans hok
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_act
  rcases hget : ((getLocalState me stateIdx : DY.Traceful TRState).run tr).1 with _ | st
  · rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hget] at hok_act; simp at hok_act
  · have hget_snd : ((getLocalState me stateIdx : DY.Traceful TRState).run tr).2.val = tr :=
      getLocalState_snd me stateIdx tr
    rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hget, hget_snd] at hok_act
    dsimp only at hok_act
    by_cases hns : st.ns ≠ u32Max
    · have hguard_fst : ((guard (st.ns ≠ u32Max) : DY.Traceful Unit).run tr).1 = some () := by
        simp [guard, hns, DY.Traceful.run_pure]
      have hguard_snd : ((guard (st.ns ≠ u32Max) : DY.Traceful Unit).run tr).2.val = tr := by
        simp [guard, hns, DY.Traceful.run_pure]
      rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hguard_fst, hguard_snd] at hok_act
      dsimp only at hok_act
      let tr1 := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      let tr2 := tr1.append (⟨coinsLen⟩ : DY.Random.ExecEntryT)
      let spqrOut := DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)
      let tr3 := tr2.append (⟨spqrOut.2.1⟩ : DY.Network.ExecEntryT)
      have htr1_len : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have htr2_len : tr2.length = tr.length + 2 := by simp [tr2, htr1_len, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]
      have htr3_len : tr3.length = tr.length + 3 := by simp [tr3, htr2_len, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]
      have hgen1_fst : ((DY.Random.genRand 32).run tr).1 = some (randTerm tr.length 32) := by
        rw [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk]
        simp [DY.Traceful.run_pure, randTerm]
      have hgen1_snd : ((DY.Random.genRand 32).run tr).2.val = tr1 := by
        rw [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk]
        simp [DY.Traceful.run_pure, tr1]
      have hgen2_fst : ((DY.Random.genRand coinsLen).run tr1).1 = some (randTerm (tr.length + 1) coinsLen) := by
        rw [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk]
        simp [DY.Traceful.run_pure, htr1_len, randTerm]
      have hgen2_snd : ((DY.Random.genRand coinsLen).run tr1).2.val = tr2 := by
        rw [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk]
        simp [DY.Traceful.run_pure, tr2]
      have hsend_fst : ((DY.Network.sendMessage spqrOut.2.1).run tr2).1 = some tr2.length := by
        rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
      have hsend_snd : ((DY.Network.sendMessage spqrOut.2.1).run tr2).2.val = tr3 := by
        rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
      rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hgen1_fst, hgen1_snd] at hok_act; dsimp only at hok_act
      rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hgen2_fst, hgen2_snd] at hok_act; dsimp only at hok_act
      rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hsend_fst, hsend_snd] at hok_act; dsimp only at hok_act
      rcases hloc.2 with hpq | hpq
      · subst hpq
        refine ⟨rfl, st, at?_eq_some_of_getLocalState_some hget, ?_⟩
        change ((reachability.step (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen
          (encryptOwnSpqrKeyIdx tr)).toInput).2.run tr).2.val =
          encTrKg tr me stateIdx coinsLen st
        dsimp only [toInput]
        rw [stepIn_next_rw DY.Libsignal.TripleRatchet.messageEncrypt.reachability
          (me, stateIdx, coinsLen, encryptOwnSpqrKeyIdx tr) tr]
        change ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen
          (encryptOwnSpqrKeyIdx tr)).run tr).2.val = encTrKg tr me stateIdx coinsLen st
        unfold DY.Libsignal.TripleRatchet.messageEncrypt
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd, hget, hget_snd]; dsimp only
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd, hguard_fst, hguard_snd]; dsimp only
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd, hgen1_fst, hgen1_snd]; dsimp only
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd, hgen2_fst, hgen2_snd]; dsimp only
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd, hsend_fst, hsend_snd]; dsimp only
        have hrec_at : (tr3.at? (tr.length + 2) : Option DY.Network.ExecEntryT) = some ⟨spqrOut.2.1⟩ := by
          rw [← htr2_len]; exact DY.Trace.at?_append tr2 _
        have hrec_fst : ((DY.Network.receiveMessage (encryptOwnSpqrKeyIdx tr)).run tr3).1 = some spqrOut.2.1 :=
          (receiveMessage_run hrec_at).1
        have hrec_snd : ((DY.Network.receiveMessage (encryptOwnSpqrKeyIdx tr)).run tr3).2.val = tr3 :=
          (receiveMessage_run hrec_at).2
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_snd, hrec_fst, hrec_snd]; dsimp only
        rw [Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logEvent_bind_snd (Ev := TREvent),
            Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logMessageKeyAndStore_bind_snd,
            Symbolic.Swarm.COMPOSED.CompPresTRExp.run_sendMessage_snd]
        rfl
      · subst hpq
        have hrec_none : (tr3.at? (encryptAbortAfterSpqrIdx tr) : Option DY.Network.ExecEntryT) = none := by
          simp [DY.Trace.at?, htr3_len, encryptAbortAfterSpqrIdx]
        have hrec_fst : ((DY.Network.receiveMessage (encryptAbortAfterSpqrIdx tr)).run tr3).1 = none := by
          rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk, hrec_none]
        rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hrec_fst] at hok_act; simp at hok_act
    · have hguard_fst : ((guard (st.ns ≠ u32Max) : DY.Traceful Unit).run tr).1 = none := by
        simp [guard, hns, DY.Traceful.run_failure]
      rw [Symbolic.Swarm.CREF.TR.FreshSigma.run_bind_fst, hguard_fst] at hok_act; simp at hok_act

private theorem exposures_not_send_kg {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.exposures tr tr') (hk : v.kind = .send) : False := by
  rcases List.mem_append.mp hv with hv | hv <;> {
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv
    try unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
    try unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
    dsimp only at hj
    split at hj <;> (cases hj; try cases hk) }

private theorem encDraws_not_send_kg {rs : List (DY.Bytes × Nat)} {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.encDraws rs) (hk : v.kind = .send) : False := by
  cases rs with
  | nil => cases hv
  | cons r rest =>
    simp only [DY.Libsignal.Composed.Refinement.encDraws, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> cases hk

private theorem sent_mem_honest_kg {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr0 : ExecTrace} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {evs : List CliEventKg} {vis : List VisEntry} {b_sent : HwBytes} (hsw : StepsWF ss tr0)
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr0 ss evs vis) (hfit : SendsFitKg evs)
    (hb : b_sent ∈ sentBodiesKg evs) :
    ∃ (me : Participant) (stateIdx : Nat) (st : TRState) (coinsLen ts : Nat),
      let w := encMsgKg st coinsLen ts
      TRStateStoredAt me st stateIdx (runSteps ss tr0) ∧
      w.AttackerKnows (runSteps ss tr0) ∧
      gamma interp S g w = b_sent ∧
      b_sent.length < 2 ^ 64 := by
  induction hM with
  | nil _ => cases hb
  | clear _ ih =>
    exact ih hsw (fun ev hm => hfit ev (List.mem_cons_of_mem _ hm)) hb
  | env _ _ _ ih =>
    rw [stepsWF_append_iff] at hsw
    have hres := ih hsw.2.2.2 (fun ev hm => hfit ev (List.mem_cons_of_mem _ hm)) hb
    simpa only [runSteps, runSteps_append_rw] using hres
  | @run0 _ _ _ _ _ ev evs_rest _ _ hrej _ ih =>
    rw [stepsWF_append_iff] at hsw
    have hb_rest : b_sent ∈ sentBodiesKg evs_rest := by
      simp only [sentBodiesKg] at hb
      cases hex : ev.exit with
      | none => simp [hex] at hb; exact hb
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with
        | zero => exact False.elim (hrej out hex)
        | succ _ => simp [hex] at hb; exact hb
    have hres := ih hsw.2 (fun ev' hm => hfit ev' (List.mem_cons_of_mem _ hm)) hb_rest
    simpa only [runSteps_append_rw] using hres
  | @run1 _ _ tr_cur pre s ss_rest ev evs_rest _ _ _ hrm _ ih =>
    rw [stepsWF_append_iff] at hsw
    have hloc_s := hsw.2.2.1
    have hsw_rest := hsw.2.2.2
    simp only [sentBodiesKg, List.mem_append] at hb
    rcases hb with hb_head | hb_rest
    · cases hex : ev.exit with
      | none => rw [hex] at hb_head; cases hb_head
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with
        | succ _ => rw [hex] at hb_head; cases hb_head
        | zero =>
          cases hcmd : ev.cmd with
          | init _ _ | recv _ | keygen _ => rw [hex, hcmd] at hb_head; cases hb_head
          | send peer =>
            rw [hex, hcmd] at hb_head
            have hsb : DY.Libsignal.Composed.Refinement.Keygen.sentBodyKg out = some b_sent :=
              Option.mem_toList.mp hb_head
            have hout_len : out.length < 2 ^ 64 := hfit ev (List.mem_cons_self ..) peer out hcmd hex
            obtain ⟨_, _, hfits, _, hok_s, _, hvis_eq, inp, drs, outs, hvis_split, _, _, houts, _, _⟩ := hrm
            rw [hcmd] at hfits
            simp only [OutputsMatchKeygen, hex, hcmd] at houts
            obtain ⟨v_out, rfl, hbm_out⟩ := houts
            have hv_mem : v_out ∈ stepView s (runSteps pre tr_cur) (runWrappedKg ev) := by
              rw [← hvis_eq, hvis_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
            have hvk : v_out.kind = .send := hbm_out.1.symm
            let tr_pre := runSteps pre tr_cur
            cases s with
            | messageEncryptAbort _ _ =>
              simp only [stepView, hok_s, ↓reduceIte, List.mem_append] at hv_mem
              rcases hv_mem with h1 | h2
              · exact False.elim (encDraws_not_send_kg h1 hvk)
              · exact False.elim (exposures_not_send_kg h2 hvk)
            | messageEncrypt me stateIdx coinsLen pqIdx =>
              obtain ⟨_, st, hst_at, hnext_eq⟩ := step_messageEncrypt_ok_kg hloc_s hok_s
              have hlast : lastSent tr_pre
                  ((DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_pre) =
                  some (encMsgKg st coinsLen tr_pre.length) := by
                rw [hnext_eq]; exact lastSent_encTrKg tr_pre me stateIdx coinsLen st
              let w := encMsgKg st coinsLen tr_pre.length
              have hv_in_send : v_out ∈ DY.Libsignal.Composed.Refinement.encSendEntry tr_pre
                  ((DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_pre)
                  stateIdx (runWrappedKg ev) := by
                simp only [stepView, hok_s, ↓reduceIte, List.mem_append] at hv_mem
                rcases hv_mem with (h1 | h2) | h3
                · exact False.elim (encDraws_not_send_kg h1 hvk)
                · exact h2
                · exact False.elim (exposures_not_send_kg h3 hvk)
              have hle_end :
                  (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_pre ≤
                    runSteps
                      (pre ++ (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx) :: ss_rest) tr_cur := by
                rw [runSteps_append_rw]; exact runSteps_le_rw ss_rest _
              have hle_pre : tr_pre ≤ runSteps
                    (pre ++ (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx) :: ss_rest) tr_cur :=
                DY.Trace.le_trans _ _ _ (step_le_next_rw _ _) hle_end
              have hst_end : TRStateStoredAt me st stateIdx (runSteps
                    (pre ++ (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx) :: ss_rest) tr_cur) :=
                Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some hle_pre hst_at
              have hw_ak : w.AttackerKnows (runSteps
                    (pre ++ (DY.Libsignal.Composed.Refinement.Step.messageEncrypt me stateIdx coinsLen pqIdx) :: ss_rest) tr_cur) :=
                DY.Bytes.AttackerKnows_le w _ _ hle_end (hnext_eq ▸ encMsg_attackerKnows_encTrKg tr_pre me stateIdx coinsLen st)
              unfold DY.Libsignal.Composed.Refinement.encSendEntry at hv_in_send
              rw [hlast] at hv_in_send
              cases hwr : runWrappedKg ev <;>
                cases hppk : DY.Libsignal.Composed.Refinement.pendingPreKey tr_pre stateIdx <;>
                simp only [hwr, hppk] at hv_in_send
              · simp only [List.mem_singleton] at hv_in_send; subst hv_in_send
                obtain ⟨t, ht_eq, hout_eq⟩ := hbm_out.2
                have htw : w = t := List.singleton_injective ht_eq; subst htw
                rw [hout_eq] at hsb hout_len
                simp only [DY.Libsignal.Composed.Refinement.Keygen.sentBodyKg, ↓reduceIte, Option.some.injEq] at hsb
                refine ⟨me, stateIdx, st, coinsLen, tr_pre.length, hst_end, hw_ak, hsb, ?_⟩
                rw [← hsb]; simp only [List.length_cons] at hout_len; omega
              · cases hv_in_send
              · cases hv_in_send
              · rename_i ekct; rcases ekct with ⟨ek, ct⟩
                simp only [List.mem_singleton] at hv_in_send; subst hv_in_send
                obtain ⟨preKeyId, spkId, kpkId, _, hout_eq⟩ := hbm_out.2
                rw [hout_eq] at hsb hout_len
                have hsb' : DY.Libsignal.Composed.Refinement.sentBody
                    (DY.Libsignal.PQXDH.Refinement.preKeyWire preKeyId spkId kpkId
                      (DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsA)
                      (ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp
                          (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA)))
                      (gamma interp S g ek) (gamma interp S g ct) (gamma interp S g w)) = some b_sent := hsb
                have heq_b : b_sent = gamma interp S g w :=
                  Symbolic.Swarm.CREF.TR.SrHonestVer.preKeySend_sentBody_strip_srhv hout_len hsb'
                refine ⟨me, stateIdx, st, coinsLen, tr_pre.length, hst_end, hw_ak, heq_b.symm, ?_⟩
                rw [heq_b]
                simp only [DY.Libsignal.PQXDH.Refinement.preKeyWire, DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode,
                  CryptoVerification.LibsignalProtoCodec.encodeBytesField,
                  List.length_cons, List.length_append] at hout_len
                dsimp only [w] at hout_len ⊢; omega
            | _ => cases hfits
    · have hres := ih hsw_rest (fun ev' hm => hfit ev' (List.mem_cons_of_mem _ hm)) hb_rest
      simpa only [runSteps, runSteps_append_rw] using hres

private theorem exists_honest_sendMsg_of_pqFromHonest_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step} {evs : List CliEventKg}
    {vis : List VisEntry} {b : HwBytes} {parsed : SignalMessage} (hsw : StepsWF ss (setupTraceN ks))
    (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis) (hfit : SendsFitKg evs)
    (hHon : PqFromHonestKg (sentBodiesKg evs) b) (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) :
    ∃ (st_s coins_s : DY.Bytes),
      (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack).AttackerKnows (runTraceN ks ss) ∧
      gamma interp S g (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
        parsed.pqRatchet := by
  obtain ⟨b_sent, hb_sent, m_sent, hm_sent, hpq_eq⟩ := hHon parsed hTryFrom
  obtain ⟨_me, _stateIdx, st, coinsLen, ts, _hst_at, hw_knows, hw_gamma, hb_len⟩ :=
    sent_mem_honest_kg hsw hM hfit hb_sent
  let tr := runTraceN ks ss
  let st_s := st.spqr
  let coins_s := randTerm (ts + 1) coinsLen
  let pq_honest := (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
  let ct_s := DY.SymEnc.symEnc
    (trMsgKeys (DY.Spqr.spqrSend st.spqr coins_s).2.1 (DY.Libsignal.TripleRatchet.kdfCk st.cks).2).cipherKey
    (trMsgKeys (DY.Spqr.spqrSend st.spqr coins_s).2.1 (DY.Libsignal.TripleRatchet.kdfCk st.cks).2).iv
    (randTerm ts 32)
  let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ct_s pq_honest
  let mac_s := encMacKg st coinsLen ts
  have hw_eq : encMsgKg st coinsLen ts = DY.Concat.concat wire_s mac_s := rfl
  rw [hw_eq] at hw_knows hw_gamma
  have hpq_knows : pq_honest.AttackerKnows tr := by
    have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat wire_s mac_s) wire_s.length tr hw_knows
    rw [DY.Concat.split_concat] at hsp
    exact (DY.TrWire.attacker_knows_trWireMsg_args messageVersion
      (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ct_s pq_honest
      DY.Libsignal.Refinement.canonicalVariation tr hsp.1).2.2
  have hb_sent_eq : b_sent = DY.Libsignal.Refinement.trWireBytes (g.addr wire_s)
        DY.Libsignal.Refinement.canonicalVariation
        { version := 4, ratchetKey := gamma interp S g (DY.DiffieHellman.dhPk st.dhs),
          counter := st.ns.toNat, previousCounter := st.pn.toNat,
          ciphertext := gamma interp S g ct_s }
        (gamma interp S g pq_honest) ++ gamma interp S g mac_s := by
    rw [← hw_gamma, Symbolic.Swarm.CREF.TR.RecvRep.gamma_concat,
      show wire_s = DY.TrWire.trWireMsg messageVersion (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ct_s pq_honest
        DY.Libsignal.Refinement.canonicalVariation from rfl,
      DY.Libsignal.Composed.Refinement.gamma_trWireMsg]
    rfl
  have hmac_len : (gamma interp S g mac_s).length = 8 := by
    dsimp only [mac_s, encMacKg, computeMac, DY.Libsignal.TripleRatchet.hmac]
    rw [gamma_trunc8_tr, List.length_take, gamma_kdfExtract_tr, length_hmacWith]
    rfl
  rw [hb_sent_eq] at hm_sent hb_len
  have hpq_m : m_sent.pqRatchet = gamma interp S g pq_honest :=
    tryFrom_trWireBytes_canonical_pqRatchet_kg (by dsimp only; have := st.ns.toNat_lt; omega)
      (by dsimp only; have := st.pn.toNat_lt; omega) hmac_len hb_len hm_sent
  exact ⟨st_s, coins_s, hpq_knows, hpq_m.symm.trans hpq_eq⟩

private theorem exists_trWire_rep_with_pqTerm_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {b : HwBytes} {parsed : SignalMessage} (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (rk_term ct_term pq_term : DY.Bytes) (hrk_knows : rk_term.AttackerKnows tr) (hct_knows : ct_term.AttackerKnows tr)
    (hpq_knows : pq_term.AttackerKnows tr)
    (hrk_gamma : gamma interp S g rk_term = parsed.senderRatchetKey.bytes.toList)
    (hct_gamma : gamma interp S g ct_term = parsed.ciphertext) :
    ∃ (v : DY.TrWire.EncodingVariation),
      let wire' := DY.TrWire.trWireMsg (UInt8.ofNat parsed.messageVersion.toNat) rk_term
        (UInt32.ofNat parsed.counter.toNat) (UInt32.ofNat parsed.previousCounter.toNat)
        ct_term pq_term v
      wire'.AttackerKnows tr ∧
      gamma interp S g wire' = b.take (b.length - 8) ∧
      ∀ (mac_term : DY.Bytes), mac_term.AttackerKnows tr → mac_term.length = DY.Trunc.trunc8Length →
        gamma interp S g mac_term = b.drop (b.length - 8) →
        DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg mac_term = false →
        let t' := DY.Concat.concat wire' mac_term
        let msg' : TRSignalMsg :=
          { wire := wire'
            mac := mac_term
            version := UInt8.ofNat parsed.messageVersion.toNat % 16
            ratchetKey := rk_term
            counter := UInt32.ofNat parsed.counter.toNat
            ciphertext := ct_term
            pqRatchet := pq_term }
        t'.AttackerKnows tr ∧
        gamma interp S g t' = b ∧
        parseTrSignalMsg t' = some msg' ∧
        msg'.version.toNat = parsed.messageVersion.toNat ∧
        msg'.ratchetKey = rk_term ∧
        msg'.counter.toNat = parsed.counter.toNat ∧
        msg'.ciphertext = ct_term ∧
        msg'.pqRatchet = pq_term ∧
        (gamma interp S g pq_term = parsed.pqRatchet →
          t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr b) := by
  obtain ⟨v, f, mac, _, hb, hmac_len, hv3, hv4, _, hc_lt, hpc_lt, hver_m, hrk_m, hctr_m, hpc_m, hct_m⟩ :=
    DY.Libsignal.Composed.Refinement.trWireBytes_covered_uniform b parsed hTryFrom
  have hmac_len8 : mac.length = 8 := hmac_len
  refine ⟨v, ?_⟩
  intro wire'
  have hwire'_eq : wire' = DY.TrWire.trWireMsg (UInt8.ofNat f.version) rk_term
      (UInt32.ofNat f.counter) (UInt32.ofNat f.previousCounter) ct_term pq_term v := by
    dsimp only [wire']; rw [hver_m, hctr_m, hpc_m]
  have hwire_knows : wire'.AttackerKnows tr :=
    DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _ hrk_knows hct_knows hpq_knows
  have hrk_f : gamma interp S g rk_term = f.ratchetKey := hrk_gamma.trans hrk_m
  have hct_f : gamma interp S g ct_term = f.ciphertext := hct_gamma.trans hct_m
  have hwire_gamma : gamma interp S g wire' =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    rw [hwire'_eq, DY.Libsignal.Composed.Refinement.gamma_trWireMsg, hrk_f, hct_f]
    have hv_n : (UInt8.ofNat f.version).toNat = f.version := by
      simp [Nat.mod_eq_of_lt (by omega : f.version < 256)]
    have hc_n : (UInt32.ofNat f.counter).toNat = f.counter := Nat.mod_eq_of_lt hc_lt
    have hpc_n : (UInt32.ofNat f.previousCounter).toNat = f.previousCounter := Nat.mod_eq_of_lt hpc_lt
    rw [hv_n, hc_n, hpc_n]
  have hb_inst := hb (g.addr wire') (gamma interp S g pq_term)
  have htake : b.take (b.length - 8) =
      DY.Libsignal.Refinement.trWireBytes (g.addr wire') v f (gamma interp S g pq_term) := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]; exact List.take_left' rfl
  have hdrop : b.drop (b.length - 8) = mac := by
    rw [hb_inst, List.length_append, hmac_len8, Nat.add_sub_cancel]; exact List.drop_left' rfl
  have hwire_take : gamma interp S g wire' = b.take (b.length - 8) := hwire_gamma.trans htake.symm
  have hb_split : b = gamma interp S g wire' ++ b.drop (b.length - 8) := by
    rw [hwire_gamma, hdrop, ← hb_inst]
  refine ⟨hwire_knows, hwire_take, ?_⟩
  intro mac_term hmac_knows hmac_sym_len hmac_gamma hmac_ns t' msg'
  have ht'_knows : t'.AttackerKnows tr := DY.Concat.attacker_knows_concat _ _ _ hwire_knows hmac_knows
  have ht'_gamma : gamma interp S g t' = b := by
    dsimp only [t']; rw [Symbolic.Swarm.CREF.TR.RecvRep.gamma_concat, hmac_gamma, ← hb_split]
  have hparse : parseTrSignalMsg t' = some msg' :=
    Symbolic.Swarm.CREF.TR.RecvRep.parseTrSignalMsg_concat_trWireMsg parsed.messageVersion.toNat
      rk_term parsed.counter.toNat parsed.previousCounter.toNat ct_term pq_term v mac_term hmac_sym_len
  have hver_eq : msg'.version.toNat = parsed.messageVersion.toNat :=
    Symbolic.Swarm.CREF.TR.RecvRep.u8OfNat_mod16_toNat _ (by rw [hver_m]; omega)
  have hctr_eq : msg'.counter.toNat = parsed.counter.toNat := Nat.mod_eq_of_lt parsed.counter.isLt
  refine ⟨ht'_knows, ht'_gamma, hparse, hver_eq, rfl, hctr_eq, rfl, rfl, fun hpq_gamma => ?_⟩
  refine ⟨ht'_knows, ht'_gamma, by rw [hparse]; rfl, fun msg1 hmsg1 => ?_⟩
  have hmsg1 : msg1 = msg' := by rw [hparse] at hmsg1; exact (Option.some.inj hmsg1).symm
  subst hmsg1
  refine ⟨hwire_take, hmac_gamma, hmac_ns, fun m hm_try => ?_⟩
  have hm_eq : m = parsed := by rw [hTryFrom] at hm_try; exact (Except.ok.inj hm_try).symm
  subst hm_eq
  exact ⟨hct_gamma, hrk_gamma, hpq_gamma, hctr_eq, hver_eq⟩

private theorem forged_decrypt_rep_of_seedKnown_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step} {evs : List CliEventKg}
    {vis : List VisEntry} {b ptext : HwBytes} {parsed : SignalMessage}
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} {st₀ : TRState} {mkSeed k_own : DY.Bytes} (hEq : ExternCryptoLawsHold interp)
    (hsw : StepsWF ss (setupTraceN ks)) (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis)
    (hfit : SendsFitKg evs) (hHon : PqFromHonestKg (sentBodiesKg evs) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g (runTraceN ks ss) b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hPeerK : st₀.peerIk.AttackerKnows (runTraceN ks ss))
    (hMyK : st₀.myIk.AttackerKnows (runTraceN ks ss)) (hMacBytes : b.drop (b.length - 8) =
      gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interp aesCbcDecryptSymbol [parsed.ciphertext, gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (hSeedK : mkSeed.AttackerKnows (runTraceN ks ss)) :
    AuthenticDecryptRepKg interp S g (runTraceN ks ss) b ptext msg₀ st₀ mkSeed := by
  let tr := runTraceN ks ss
  let pqSalt := DY.Libsignal.Composed.Refinement.litOf (gamma interp S g k_own)
  have hpqSalt_kn : pqSalt.AttackerKnows tr := DY.Literal.attacker_knows_literalToBytes _ tr
  have hpqSalt_gam : gamma interp S g pqSalt = gamma interp S g k_own :=
    DY.Libsignal.Composed.Refinement.gamma_litOf interp S g _
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ :=
    Symbolic.Swarm.CREF.TR.G1.gamma_trMsgKeys_eq_of_gamma_eq interp S g hpqSalt_gam
      (rfl : gamma interp S g mkSeed = gamma interp S g mkSeed)
  have hprk_kn : (DY.Libsignal.TripleRatchet.hmac pqSalt mkSeed).AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hpqSalt_kn hSeedK
  have hinfo_kn : (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys").AttackerKnows tr :=
    DY.Literal.attacker_knows_literalToBytes _ _
  have hck_kn : (trMsgKeys pqSalt mkSeed).cipherKey.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn
      (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _))
  have hmk_kn : (trMsgKeys pqSalt mkSeed).macKey.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn (DY.Concat.attacker_knows_concat _ _ _ hck_kn
        (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _)))
  have hiv_kn : (trMsgKeys pqSalt mkSeed).iv.AttackerKnows tr :=
    DY.KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn (DY.Concat.attacker_knows_concat _ _ _ hmk_kn
        (DY.Concat.attacker_knows_concat _ _ _ hinfo_kn (DY.Literal.attacker_knows_literalToBytes _ _)))
  have hwire₀_kn : msg₀.wire.AttackerKnows tr := by
    have hsp := DY.Concat.attacker_knows_split t₀ (t₀.length - DY.Trunc.trunc8Length) tr ht₀.1
    unfold parseTrSignalMsg at hparse₀
    rcases hsplit : DY.Concat.split t₀ (t₀.length - DY.Trunc.trunc8Length) with _ | ⟨w₀, m₀⟩
    · rw [hsplit] at hparse₀; cases hparse₀
    · rw [hsplit] at hsp hparse₀; dsimp only [Bind.bind, Option.bind] at hparse₀
      rcases hwf : DY.TrWire.trWireMsgFields? w₀ with _ | x₀
      · rw [hwf] at hparse₀; cases hparse₀
      · rw [hwf] at hparse₀; injection hparse₀ with hmsg; subst hmsg; exact hsp.1
  obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := parseTrSignalMsg_eq_some_inv hparse₀
  have hrk_kn : msg₀.ratchetKey.AttackerKnows tr :=
    (DY.TrWire.attacker_knows_trWireMsg_args v₀ msg₀.ratchetKey msg₀.counter pc₀
      msg₀.ciphertext msg₀.pqRatchet ev₀ tr (hwire₀_eq ▸ hwire₀_kn)).1
  obtain ⟨hwire₀_take, _, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  obtain ⟨_, hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ parsed hTryFrom
  have hck_len : (gamma interp S g (trMsgKeys k_own mkSeed).cipherKey).length = 32 := by
    dsimp only [trMsgKeys, DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hmac]
    rw [gamma_kdfExtract_tr, length_hmacWith]
  have hiv_len : ((gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16).length = 16 := by
    have h32 : (gamma interp S g (trMsgKeys k_own mkSeed).iv).length = 32 := by
      dsimp only [trMsgKeys, DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac]
      rw [gamma_kdfExtract_tr, length_hmacWith]
    rw [List.length_take, h32]; omega
  let ptTerm := DY.Libsignal.Composed.Refinement.litOf ptext
  let ct' := DY.SymEnc.symEnc (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv ptTerm
  have hct'_kn : ct'.AttackerKnows tr :=
    DY.SymEnc.attacker_knows_symEnc _ _ _ tr hck_kn hiv_kn (DY.Literal.attacker_knows_literalToBytes _ tr)
  have hct'_gam : gamma interp S g ct' = parsed.ciphertext := by
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_symEnc_tr, DY.Libsignal.Composed.Refinement.gamma_litOf,
      hck_gam, hiv_gam, hEq.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hDecOk, Option.getD_some]
  obtain ⟨st_s, coins_s, hpq_kn, hpq_gam⟩ := exists_honest_sendMsg_of_pqFromHonest_kg hsw hM hfit hHon hTryFrom
  let pq_honest := (({ st := st_s, coins := coins_s } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
  obtain ⟨v, hwire_kn, hwire_take, hforged⟩ :=
    exists_trWire_rep_with_pqTerm_kg hTryFrom msg₀.ratchetKey ct' pq_honest hrk_kn hct'_kn hpq_kn hrk₀_gam hct'_gam
  let wire' := DY.TrWire.trWireMsg (UInt8.ofNat parsed.messageVersion.toNat) msg₀.ratchetKey
    (UInt32.ofNat parsed.counter.toNat) (UInt32.ofNat parsed.previousCounter.toNat) ct' pq_honest v
  let mac' := computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk wire'
  have hmac'_kn : mac'.AttackerKnows tr :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.attackerKnows_computeMac_tr tr _ _ _ _ hmk_kn hPeerK hMyK hwire_kn
  have hmac'_len : mac'.length = DY.Trunc.trunc8Length :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.length_computeMac_tr _ _ _ _
  have hmac'_gam : gamma interp S g mac' = b.drop (b.length - 8) := by
    rw [hMacBytes,
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.gamma_computeMac_congr_wire interp S g _ _ _ wire' msg₀.wire
        (hwire_take.trans hwire₀_take.symm)]
    unfold computeMac DY.Libsignal.TripleRatchet.hmac
    rw [gamma_trunc8_tr, gamma_trunc8_tr, gamma_kdfExtract_tr, gamma_kdfExtract_tr, hmk_gam]
  have hmac'_ns : DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg mac' = false := spqrHeadedKg_trunc8 _
  obtain ⟨ht'_kn, ht'_gam, hparse', hver', hrk', hctr', hct', hpq', hmem_fn⟩ :=
    hforged mac' hmac'_kn hmac'_len hmac'_gam hmac'_ns
  have hnot_empty : DY.Spqr.spqrEmptyMsg pq_honest = false := by
    have hlit := DY.Literal.literalToBytes_bytesToLiteral pq_honest
    unfold DY.Spqr.spqrEmptyMsg
    rcases hbl : DY.Literal.bytesToLiteral pq_honest with _ | b_lit
    · rfl
    · rw [hbl] at hlit
      exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hlit)
  exact ⟨_, _, ptTerm, pqSalt, hmem_fn hpq_gam, ht'_kn, hpqSalt_kn, ht'_gam, hparse',
    UInt8.toNat_inj.mp (hver'.trans hver₀_nat.symm), hrk',
    UInt32.toNat_inj.mp (hctr'.trans hctr₀_nat.symm),
    by rw [hpq', hpq_gam, hpq₀_gam], by rw [hpq']; exact hnot_empty, rfl,
    by rw [hct']; exact DY.SymEnc.symDec_symEnc _ _ _,
    DY.Libsignal.Composed.Refinement.gamma_litOf interp S g ptext⟩

/-- Unified G1 decrypt witness on `runTraceN ks ss` (shared across `.skipped`, `.existing`, and
`.ratchet` branches): given a concrete successful SPQR + HMAC + AES-CBC decryption and non-collision
on representation `t₀`, returns a symbolic representation `t'`, `pqSalt`, plaintext term `ptTerm`,
and symbolic `spqrRecv` step matching all concrete outputs under `realOpaqueSem interp`. -/
private theorem decryptWitness_of_g1_kg {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step} {evs : List CliEventKg}
    {vis : List VisEntry} {salts : List DY.Bytes} {p : Participant} {stateIdx : Nat}
    {b ptext pqSt newPqrState : HwBytes} {pqrKey : Salt} {parsed : SignalMessage}
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} {st₀ : TRState} {mkSeed k_own : DY.Bytes} {ctx : TrialCtxKg} {b_p : Bool}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) (hEq : ExternCryptoLawsHold interp)
    (hgwf : GhostWFKeygen ks g vis) (hsw : StepsWF ss (setupTraceN ks)) (hM : MatchesEventsKeygen interp kemKeyGen ks
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (setupTraceN ks) ss evs vis)
    (hfit : SendsFitKg evs) (hreach : (runTraceN ks ss).Reachable DY.Libsignal.Composed.reachability)
    (hHon : PqFromHonestKg (sentBodiesKg evs) b) (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss) b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollisionOnKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss) vis salts t₀)
    (hst₀_get : ((getLocalState p stateIdx : DY.Traceful TRState).run (runTraceN ks ss)).1 = some st₀)
    (hctx : ctx ∈ whisperTrialsKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss) msg₀)
    (hpeer : ctx.peerIk = st₀.peerIk) (hmy : ctx.myIk = st₀.myIk)
    (hseed_ctx : ctx.seed? = some mkSeed) (hk_own : k_own ∈ ctx.ownSalts)
    (hseed_kdf : ∃ ck₁ : DY.Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01)) (hspine : SpineRkK
      (·.AttackerKnows (runTraceN ks ss))
      (LoggedIkmRk (runTraceN ks ss))
      b_p mkSeed)
    (hgood : Good (runTraceN ks ss) mkSeed) (hMacBytes : b.drop (b.length - 8) =
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interp aesCbcDecryptSymbol [parsed.ciphertext,
       gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
         (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
         (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (hspqr_pre : pqSt = gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀.spqr)
    (hrecv_spqr : (spqrV1 realCrypto.F realPqxdhPrims.K).recv pqSt parsed.pqRatchet = .ok (newPqrState, pqrKey)) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
        (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
        (runTraceN ks ss) b ∧
      t'.AttackerKnows (runTraceN ks ss) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g t' = b ∧
      parseTrSignalMsg t' = some msg' ∧
      msg'.version = msg₀.version ∧
      msg'.ratchetKey = msg₀.ratchetKey ∧
      msg'.counter = msg₀.counter ∧
      DY.Spqr.spqrRecv st₀.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ptTerm = ptext := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr := runTraceN ks ss
  have hst₀_at : TRStateStoredAt p st₀ stateIdx tr := at?_eq_some_of_getLocalState_some hst₀_get
  have hst₀_avail : st₀ ∈ availableStatesKeygen ks tr := mem_availableStatesKeygen_of_trStateStoredAt ks ss hst₀_at
  have hik_ok := serIkRand32Ok_of_mem_availableStatesKeygen
    hreach (noCorruptReg_of_matchesEventsAtKeygen hM) hst₀_avail
  have hMyK : st₀.myIk.AttackerKnows tr := hik_ok.2.2.1
  have hPeerK : st₀.peerIk.AttackerKnows tr := hik_ok.2.2.2
  have hAuth : AuthenticDecryptRepKg interp S g tr b ptext msg₀ st₀ mkSeed := by
    rcases recv_mac_authentic_or_seed_known_kg hEq hgwf hM hreach hTryFrom ht₀ hparse₀ hver₀
        hNotCol hst₀_avail hctx hpeer hmy hseed_ctx hk_own hseed_kdf hspine hgood hMacBytes hDecOk with
      hSeedK | hAuth
    · exact forged_decrypt_rep_of_seedKnown_kg hEq hsw hM hfit hHon hTryFrom ht₀ hparse₀
        hPeerK hMyK hMacBytes hDecOk hSeedK
    · exact hAuth
  obtain ⟨t', msg', ptTerm, pqSalt, ht'_mem, ht'_kn, hpqSalt_kn, ht'_gam, hparse',
    hver', hrk', hctr', _, hempty', hmac', hdec', hpt_gam⟩ := hAuth
  have hinit_ok := spqrInitDirOK_of_getLocalState_runTraceN hst₀_get
  obtain ⟨spqr', key, hstep⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.spqrRecv_zero_isSome_of_not_empty_of_initDir hempty' hinit_ok
  have hpq_msg' : gamma interp S g msg'.pqRatchet = parsed.pqRatchet :=
    ((ht'_mem.2.2.2 msg' hparse').2.2.2 parsed hTryFrom).2.2.1
  have hspqr'_st := DY.Spqr.spqrRecv_state st₀.spqr msg'.pqRatchet 0 (spqr', key) hstep
  dsimp only at hspqr'_st
  have hspqr'_gam : gamma interp S g spqr' = newPqrState := by
    rw [hspqr'_st]
    exact (gamma_spqrRecv_realOpaqueSem hmatch g st₀.spqr msg'.pqRatchet pqSt parsed.pqRatchet
      newPqrState pqrKey hspqr_pre.symm hpq_msg' hrecv_spqr).1
  exact ⟨t', msg', ptTerm, pqSalt, spqr', key, 0, ht'_mem, ht'_kn, hpqSalt_kn, ht'_gam,
    hparse', hver', hrk', hctr', hstep, hspqr'_gam, hmac', hdec', hpt_gam⟩

/-! ## 3. Symbolic Decrypt Execution, Fresh-Ghost Invariance, and Collision Split -/

/-! ### 3A. Stored Ratchet-Key Knowledge, Decrypt Step Algebra, and Snapshot Linearity -/

private theorem sendMessage_run_kg (msg : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage msg).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage msg).run tr).2.val = tr.append (⟨msg⟩ : DY.Network.ExecEntryT) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, and_self]

private theorem logEvent_tr_run_kg (ev : TREvent) (tr : ExecTrace) : ((logEvent ev).run tr).1 = some () ∧
    ((logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry) := by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure, and_self]

private theorem logMessageKeyAndStore_run_snd_kg (me : Participant)
    (s : SessionInfo) (dir : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx prevStateIdx : Nat) (st' : TRState) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx prevStateIdx st').run tr).2.val =
      (tr.append (⟨MessageKey s dir seed pqSalt n rIdx prevStateIdx⟩ :
        Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).append (⟨⟨me, st'⟩⟩ : TrStE) := by
  unfold logMessageKeyAndStore
  simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]

private theorem step_decryptSkipped_ok_and_next_kg
    {me : Participant} {stateIdx msgIdx skIdx pqIdx rIdx srcIdx : Nat} {spqrMsgIdx : UInt32}
    {tr : ExecTrace} {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hsk : (tr.at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
      some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st.sessionInfo me)
        msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB tr skIdx = false)
    (hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    (DY.Libsignal.Composed.Refinement.Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr = true ∧
    (DY.Libsignal.Composed.Refinement.Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr =
      decSkippedTr tr me stateIdx skIdx rIdx srcIdx st msg.ratchetKey seed key pqSalt ptTerm spqr' msg.counter := by
  have hnext : (DY.Libsignal.Composed.Refinement.Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr =
      decSkippedTr tr me stateIdx skIdx rIdx srcIdx st msg.ratchetKey seed key pqSalt ptTerm spqr' msg.counter := by
    unfold DY.Libsignal.Composed.Refinement.Step.next toInput
    rw [stepIn_next_rw DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr]
    have hmove := Symbolic.Swarm.CREF.TR.RecvDec.decryptSkipped_next_eq (wrapped := false)
      hst hmsg hparse hver hsk hunused hspqr hpqSalt hmac_eq hdec hfind
    simpa [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act, run_bind_pure_val,
      DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, make] using hmove
  refine ⟨?_, hnext⟩
  unfold DY.Libsignal.Composed.Refinement.Step.ok toInput
  rw [stepIn_ok_rw DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
    (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, make]
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  have hge1 : ((DY.getEntry skIdx : Traceful Symbolic.Swarm.CREF.TR.RecvDec.TREntry).run tr).1 =
      some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st.sessionInfo me)
        msg.ratchetKey msg.counter seed rIdx srcIdx⟩ := by
    simp only [DY.getEntry_eq_1, DY.Traceful.run_mk, hsk]
  have hge2 : ((DY.getEntry skIdx : Traceful Symbolic.Swarm.CREF.TR.RecvDec.TREntry).run tr).2.val = tr := by
    simp only [DY.getEntry_eq_1, DY.Traceful.run_mk]
  have hgt1 : ((DY.Libsignal.TripleRatchet.guardTrace fun t =>
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB t skIdx).run tr).1 = some () := by
    unfold DY.Libsignal.TripleRatchet.guardTrace
    simp only [DY.Traceful.run_mk, hunused, Bool.not_false, ↓reduceIte]
  have hgt2 : ((DY.Libsignal.TripleRatchet.guardTrace fun t =>
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB t skIdx).run tr).2.val = tr := by
    unfold DY.Libsignal.TripleRatchet.guardTrace; simp only [DY.Traceful.run_mk]
  let tr_k := tr.append (⟨key⟩ : DY.Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run_kg key tr
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hpqSalt
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run tr_k hmac_eq hdec
  obtain ⟨hu1, hu2⟩ := logEvent_tr_run_kg (SkippedKeyUsed (st.sessionInfo me) skIdx) tr_k
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run_kg (Received me st.peer msg.ratchetKey msg.counter ptTerm)
    (tr_k.append (⟨SkippedKeyUsed (st.sessionInfo me) skIdx⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry))
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hst, getLocalState_snd]
  dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrcv1, hrcv2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hge1, hge2]; dsimp only
  simp only [_root_.guard, hfind, true_and, ↓reduceIte]
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.Traceful.run_pure]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hgt1, hgt2]; dsimp only
  rw [hspqr]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hsm1, hsm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrm1, hrm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hv1, hv2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hu1, hu2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hr1, hr2]; dsimp only
  unfold logMessageKeyAndStore
  simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure, Option.isSome_some]

private theorem step_decrypt_noRatchet_ok_and_next_kg
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {tr : ExecTrace} {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {c c' : RecvChain}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true ∧
    (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (tr.append (⟨key⟩ : DY.Network.ExecEntryT))
        me stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
  have hnext : (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (tr.append (⟨key⟩ : DY.Network.ExecEntryT))
        me stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
    unfold DY.Libsignal.Composed.Refinement.Step.next toInput
    rw [stepIn_next_rw DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr]
    have hmove := Symbolic.Swarm.CREF.TR.RecvDec.decrypt_next_noRatchet_eq (wrapped := false)
      hst hmsg hparse hver hfind hcons hspqr hpqSalt hmac_eq hdec
    simpa [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act, run_bind_pure_val,
      DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make] using hmove
  refine ⟨?_, hnext⟩
  unfold DY.Libsignal.Composed.Refinement.Step.ok toInput
  rw [stepIn_ok_rw DY.Libsignal.TripleRatchet.messageDecrypt.reachability
    (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make]
  rw [messageDecrypt_eq_inline]
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  obtain ⟨hen1, hen2⟩ := Symbolic.Swarm.CREF.TR.RecvDec.ensureReceiverChain_run_noRatchet tr hfind
  let tr_k := tr.append (⟨key⟩ : DY.Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run_kg key tr
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hpqSalt
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run tr_k hmac_eq hdec
  obtain ⟨hl1, hl2⟩ := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run (st.sessionInfo me)
    msg.ratchetKey c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat) tr_k
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run_kg (Received me st.peer msg.ratchetKey msg.counter ptTerm)
    (Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr (st.sessionInfo me) msg.ratchetKey c.rIdx
      stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat) tr_k)
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hst, getLocalState_snd]
  dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrcv1, hrcv2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hen1, hen2]; dsimp only
  rw [hcons]; dsimp only
  rw [hspqr]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hsm1, hsm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrm1, hrm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hv1, hv2]; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hl1, hl2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hr1, hr2]; dsimp only
  unfold logMessageKeyAndStore
  simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure, Option.isSome_some]

private theorem step_decrypt_ratchet_ok_and_next_kg
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {tr : ExecTrace} {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {c' : RecvChain}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false) (hcons : consumeMessageKey
      (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter =
      some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
      msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT)) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
      (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
    let c := (trDhRatchetState st msg.ratchetKey tr.length).2
    (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true ∧
    (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (decRatchetPreTr tr me st1 msg.ratchetKey key)
        me stateIdx st1 c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
  let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
  let c := (trDhRatchetState st msg.ratchetKey tr.length).2
  have hnext : (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (decRatchetPreTr tr me st1 msg.ratchetKey key)
        me stateIdx st1 c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
    unfold DY.Libsignal.Composed.Refinement.Step.next toInput
    rw [stepIn_next_rw DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr]
    have hmove := Symbolic.Swarm.CREF.TR.RecvDec.decrypt_next_ratchet_eq (wrapped := false)
      hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
    simpa [DY.Libsignal.Composed.Refinement.Move.next, DY.Libsignal.Composed.Refinement.Move.act, run_bind_pure_val,
      DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make] using hmove
  refine ⟨?_, hnext⟩
  unfold DY.Libsignal.Composed.Refinement.Step.ok toInput
  rw [stepIn_ok_rw DY.Libsignal.TripleRatchet.messageDecrypt.reachability
    (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make]
  rw [messageDecrypt_eq_inline]
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  obtain ⟨hen1, hen2⟩ := Symbolic.Swarm.CREF.TR.RecvDec.ensureReceiverChain_run_ratchet tr hfind hlow
  let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
  let tr_k := tr_r.append (⟨key⟩ : DY.Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run_kg key tr_r
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hpqSalt
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run tr_k hmac_eq hdec
  obtain ⟨hdh1, hdh2⟩ := logEvent_tr_run_kg (DY.Libsignal.TripleRatchet.TREvent.DHRatchet me st1.peer msg.ratchetKey
      (DY.DiffieHellman.dhPk st1.dhs)) tr_k
  obtain ⟨hhd1, hhd2⟩ := logEvent_tr_run_kg
    (DY.Libsignal.TripleRatchet.TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2))
    (tr_k.append (⟨DY.Libsignal.TripleRatchet.TREvent.DHRatchet me st1.peer msg.ratchetKey
      (DY.DiffieHellman.dhPk st1.dhs)⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry))
  let tr_pre := decRatchetPreTr tr me st1 msg.ratchetKey key
  obtain ⟨hl1, hl2⟩ := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run (st1.sessionInfo me)
    msg.ratchetKey c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat) tr_pre
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run_kg (Received me st1.peer msg.ratchetKey msg.counter ptTerm)
    (Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr (st1.sessionInfo me) msg.ratchetKey c.rIdx
      stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat) tr_pre)
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hst, getLocalState_snd]
  dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrcv1, hrcv2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hen1, hen2]; dsimp only
  rw [hcons]; dsimp only
  rw [hspqr]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hsm1, hsm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrm1, hrm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hv1, hv2]; dsimp only
  simp only [↓reduceIte]
  dsimp only [st1, c, tr_pre, decRatchetPreTr, tr_k, tr_r] at hdh1 hdh2 hhd1 hhd2 hl1 hl2 hr1 hr2 ⊢
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hdh1, hdh2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hhd1, hhd2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hl1, hl2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hr1, hr2]; dsimp only
  unfold logMessageKeyAndStore
  simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure, Option.isSome_some]

private theorem stepView_decryptSkipped_kg
    {me : Participant} {stateIdx msgIdx skIdx pqIdx rIdx srcIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace} {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hsk : (tr.at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
      some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st.sessionInfo me)
        msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB tr skIdx = false)
    (hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    stepView (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx) tr wrapped = [⟨.recv, [t],
        if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx)
        else .whisper, none⟩,
       ⟨.accept, [ptTerm], .single, none⟩] := by
  obtain ⟨hok, hnext⟩ := step_decryptSkipped_ok_and_next_kg hst hmsg hparse hver hsk hunused
    hspqr hpqSalt hmac_eq hdec hfind
  unfold stepView decVis
  dsimp only
  simp only [hok, ↓reduceIte]
  rw [hnext, hmsg, Symbolic.Swarm.CREF.TR.RecvDec.newRandoms_decSkippedTr,
    Symbolic.Swarm.CREF.TR.RecvDec.receivedPlaintext_decSkippedTr,
    Symbolic.Swarm.CREF.TR.RecvDec.exposures_decSkippedTr]
  rfl

private theorem stepView_decrypt_noRatchet_kg {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace} {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg}
    {c c' : RecvChain} (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    stepView (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) tr wrapped = [⟨.recv, [t],
        if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx)
        else .whisper, none⟩,
       ⟨.accept, [ptTerm], .single, none⟩] := by
  obtain ⟨hok, hnext⟩ := step_decrypt_noRatchet_ok_and_next_kg hst hmsg hparse hver hfind hcons
    hspqr hpqSalt hmac_eq hdec
  unfold stepView decVis
  dsimp only
  simp only [hok, ↓reduceIte]
  have hpre_pt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
      (tr.append (⟨key⟩ : DY.Network.ExecEntryT)) = none := by
    unfold DY.Libsignal.Composed.Refinement.receivedPlaintext DY.Libsignal.Composed.Refinement.newIndices
    have hsub : (tr.append (⟨key⟩ : DY.Network.ExecEntryT)).length - tr.length = 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hsub]
    simp only [List.range'_succ, List.range'_zero, List.findSome?_cons, List.findSome?_nil]
    rw [DY.Trace.getEventAt_eq_1, at?_append_non_entry tr _ rfl, at?_eq_none_of_le tr (Nat.le_refl _)]
  rw [hnext, hmsg, Symbolic.Swarm.CREF.TR.RecvDec.newRandoms_decNoRatchet,
    Symbolic.Swarm.CREF.TR.RecvDec.receivedPlaintext_decTailTr
      (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) hpre_pt,
    Symbolic.Swarm.CREF.TR.RecvDec.exposures_decNoRatchet]
  rfl

private theorem stepView_decrypt_ratchet_kg {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace} {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg}
    {c' : RecvChain} (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false) (hcons : consumeMessageKey
      (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter =
      some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
      msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT)) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
      (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    stepView (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) tr wrapped = [⟨.recv, [t],
        if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx)
        else .whisper, none⟩,
       rngEntry (randTerm tr.length 32),
       ⟨.accept, [ptTerm], .single, none⟩] := by
  obtain ⟨hok, hnext⟩ := step_decrypt_ratchet_ok_and_next_kg hst hmsg hparse hver hfind hlow hcons
    hspqr hpqSalt hmac_eq hdec
  unfold stepView decVis
  dsimp only
  simp only [hok, ↓reduceIte]
  rw [hnext, hmsg, Symbolic.Swarm.CREF.TR.RecvDec.newRandoms_decRatchet,
    Symbolic.Swarm.CREF.TR.RecvDec.receivedPlaintext_decTailTr
      (by simp [Symbolic.Swarm.CREF.TR.RecvDec.decRatchetPreTr_length])
      (Symbolic.Swarm.CREF.TR.RecvDec.receivedPlaintext_decRatchetPreTr _ _ _ _ _),
    Symbolic.Swarm.CREF.TR.RecvDec.exposures_decRatchet]
  rfl

private theorem not_isCurrentSnapshot_of_stateLoad_true_ok_kg
    {ks : KeygenSetup} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {i : Nat} {si : DY.Libsignal.Composed.Refinement.Step} {p : Participant} {k : Nat}
    (hi : ss[i]? = some si) (hload : si.stateLoad? = some (p, k, true))
    (hok : si.ok (runTraceN ks (ss.take i)) = true) :
    isCurrentSnapshot (runTraceN ks ss) k = false := by
  have hilt : i < ss.length := (List.getElem?_eq_some_iff.mp hi).1
  have hsplit : ss = ss.take i ++ si :: ss.drop (i + 1) := by
    have hd : ss.drop i = si :: ss.drop (i + 1) :=
      (List.getElem?_eq_some_iff.mp hi).2 ▸ (List.cons_getElem_drop_succ (h := hilt)).symm
    rw [← hd, List.take_append_drop]
  have htr_ss : runTraceN ks ss = runSteps (ss.drop (i + 1)) (si.next (runTraceN ks (ss.take i))) := by
    unfold runTraceN
    conv_lhs => rw [hsplit]
    rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]; rfl
  exact Symbolic.Proofs.DyWP.StepWP.not_isCurrentSnapshot_of_step_stateLoad_true hload hok
    (htr_ss ▸ Symbolic.Proofs.Keygen.SlotEnv.runSteps_le _ _)

private theorem modelRunWFN_snoc_stateLoad_of_current_kg
    {ks : KeygenSetup} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {s : DY.Libsignal.Composed.Refinement.Step} {p : Participant} {k : Nat} {b : Bool} {st : TRState}
    (hm : ModelRunWFN ks ss) (hpre : s.PreCond (runTraceN ks ss)) (hloc : s.LocalOk (runTraceN ks ss))
    (hload : s.stateLoad? = some (p, k, b)) (_hst : ((getLocalState p k : Traceful TRState).run
      (runTraceN ks ss)).1 = some st)
    (hcurr : isCurrentSnapshot (runTraceN ks ss) k = true) :
    ModelRunWFN ks (ss ++ [s]) := by
  refine ⟨hm.1, hm.2.1, (stepsWF_append_iff ss [s] _).mpr ⟨hm.2.2.1, hpre, hloc, trivial⟩, ?_⟩
  intro i j si sj p' k' b' hij hi hj hload_i hok_i hload_j
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok_i
    exact hm.2.2.2 i j si sj p' k' b' hij hi hj hload_i hok_i hload_j
  · have hj_eq : j = ss.length := by
      have hj_len := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_append, List.length_singleton] at hj_len; omega
    subst hj_eq
    have hilt : i < ss.length := hij
    rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    injection hj with hsj_eq; subst hsj_eq
    rw [hload] at hload_j
    injection hload_j with hpk; injection hpk with hp' hk'
    subst hp'; injection hk' with hk' _; subst hk'
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok_i
    have hfalse := not_isCurrentSnapshot_of_stateLoad_true_ok_kg hi hload_i hok_i
    rw [hcurr] at hfalse; cases hfalse

private theorem cryptoOf'_interpOfParams_kg (interp : ExternInterpretation) (P : PEParams)
    (E D : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b) :
    cryptoOf' (interpOfParams interp P) E D = cryptoOf' interp E D := by
  have hX : ∀ sec pub : List.Vector (BitVec 8) 32,
      interpOfParams interp P x25519AgreementSymbol [sec.toList, pub.toList] =
        interp x25519AgreementSymbol [sec.toList, pub.toList] :=
    fun _ _ => interpOfParams_other interp P x25519AgreementSymbol _ (by decide)
  have hPub : ∀ sec : List.Vector (BitVec 8) 32, interpOfParams interp P x25519PublicKeySymbol [sec.toList] =
        interp x25519PublicKeySymbol [sec.toList] :=
    fun _ => interpOfParams_other interp P x25519PublicKeySymbol _ (by decide)
  unfold cryptoOf'
  simp only [sha256CompressFunction_interpOfParams, hX, hPub]

private theorem interpW_interpOfParams_kg (interp : ExternInterpretation) (P : PEParams) :
    interpW (interpOfParams interp P) = interpW interp := by
  have hEnc : (fun k iv pt =>
      (interpOfParams interp P aesCbcEncryptSymbol [pt, keyToBytes32 k, blockToBytesLE iv]).getD []) =
      (fun k iv pt =>
      (interp aesCbcEncryptSymbol [pt, keyToBytes32 k, blockToBytesLE iv]).getD []) := by
    funext k iv pt
    rw [interpOfParams_other interp P aesCbcEncryptSymbol _ (by decide)]
  have hDec : (fun k iv ct =>
      interpOfParams interp P aesCbcDecryptSymbol [ct, keyToBytes32 k, blockToBytesLE iv]) =
      (fun k iv ct =>
      interp aesCbcDecryptSymbol [ct, keyToBytes32 k, blockToBytesLE iv]) := by
    funext k iv ct
    rw [interpOfParams_other interp P aesCbcDecryptSymbol _ (by decide)]
  unfold interpW
  rw [hEnc, hDec]

private abbrev filterMap_range_eq_of_suffix_none_kg :=
  @Symbolic.Proofs.DyWP.GhostFrame.filterMap_range_eq_of_suffix_none

private abbrev at?_non_net_runSteps_map_network_kg :=
  @Symbolic.Proofs.DyWP.GhostFrame.at?_non_net_runSteps_map_network

private def RecvRkKnownKg (tr : ExecTrace) : Prop :=
  ∀ i (e : TrStE), (tr.at? i : Option TrStE) = some e → ∀ c ∈ e.st.state.recv, c.ratchetKey.AttackerKnows tr

private theorem recvRkKnownKg_append_nonTrSt {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hne : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TrStE) = none)
    (h : RecvRkKnownKg tr) : RecvRkKnownKg (tr.append e) := fun i e' he' c hc => by
  have hle := DY.Trace.append_le tr e
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by
    have hlt := at?_eq_some_lt_length_kg he'; rw [append_length_kg] at hlt; exact hlt)) with hlt | rfl
  · rw [Symbolic.Proofs.DyWP.TraceWP.at?_append_of_lt _ _ hlt] at he'
    exact DY.Bytes.AttackerKnows_le _ _ _ hle (h i e' he' c hc)
  · have hlt : tr.length < (tr.append e).length := by rw [append_length_kg]; omega
    simp only [DY.Trace.at?, hlt, ↓reduceDIte] at he'
    simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2, ↓reduceDIte, hne] at he'
    cases he'

private theorem recvRkKnownKg_append_trSt {tr : ExecTrace} (p : Participant) (st : TRState)
    (hst : ∀ c ∈ st.recv, c.ratchetKey.AttackerKnows tr) (h : RecvRkKnownKg tr) :
    RecvRkKnownKg (tr.append (⟨⟨p, st⟩⟩ : TrStE)) := fun i e' he' c hc => by
  have hle := DY.Trace.append_le tr (⟨⟨p, st⟩⟩ : TrStE)
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by
    have hlt := at?_eq_some_lt_length_kg he'; rw [append_length_kg] at hlt; exact hlt)) with hlt | rfl
  · rw [Symbolic.Proofs.DyWP.TraceWP.at?_append_of_lt _ _ hlt] at he'
    exact DY.Bytes.AttackerKnows_le _ _ _ hle (h i e' he' c hc)
  · rw [at?_append_length_kg] at he'
    injection he' with he''; subst he''
    exact DY.Bytes.AttackerKnows_le _ _ _ hle (hst c hc)

private theorem rrk_preserves_send (m : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (DY.Network.sendMessage m) := fun tr h => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact recvRkKnownKg_append_nonTrSt rfl h

private theorem rrk_preserves_genRand (n : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (DY.Random.genRand n) := fun tr h => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact recvRkKnownKg_append_nonTrSt rfl h

private theorem rrk_preserves_logEv {Ev : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (hne : ∀ ev : Ev, (proj (DY.TraceEntryHas.inj (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev) :
      ExecTrace.Entry) : Option TrStE) = none) (ev : Ev) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (logEvent ev) := fun tr h => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  exact recvRkKnownKg_append_nonTrSt (hne ev) h

private theorem rrk_preserves_storePq (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (storeLocalState p st) := fun tr h => by
  simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact recvRkKnownKg_append_nonTrSt rfl h

private theorem rrk_preserves_logSkipped (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat), Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg
        (logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()
  | _, _, k + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ =>
      rrk_preserves_logSkipped s pk rIdx src _ _ k

private theorem rrk_preserves_getKey (p : Participant) (i : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (DY.Libsignal.PQXDH.getKey p i k) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p i)
    fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _)
      fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem rrk_preserves_lookupId (p : Participant) (i : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (lookupIdentity p i) := by
  unfold lookupIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry i) fun ⟨ev⟩ => ?_
  cases ev with
  | IdentityRegistered _ _ _ _ =>
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _)
      fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure

private theorem rrk_preserves_bobHandshake (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regA ekIdx ctIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves RecvRkKnownKg (bobHandshake b a kh regA ekIdx ctIdx) := by
  unfold bobHandshake
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  refine Preserves.bind (rrk_preserves_getKey _ _ _) fun ikB =>
    Preserves.bind (rrk_preserves_getKey _ _ _) fun spkSk =>
    Preserves.bind (rrk_preserves_getKey _ _ _) fun pqSk => ?_
  have hjp : ∀ opkSk : Option DY.Bytes, Preserves RecvRkKnownKg (do
      let x ← lookupIdentity a regA
      match x with
      | (ikA, _) => do
        let ek ← DY.Network.receiveMessage ekIdx
        let ct ← DY.Network.receiveMessage ctIdx
        guard (DY.X25519.isCanonicalKey ek = true)
        match DY.Libsignal.PQXDH.bobAgreement ikB spkSk pqSk opkSk ikA ek ct with
        | some keys => pure ({
            ikB := DY.DiffieHellman.dhPk ikB, ikA := ikA, spk := DY.DiffieHellman.dhPk spkSk,
            pqpk := DY.PQKem.kemPk pqSk, opk := Option.map DY.DiffieHellman.dhPk opkSk,
            ek := ek, ct := ct, spkSk := spkSk, keys := keys } : DY.Libsignal.PQXDH.BobHandshakeOut)
        | none => failure) := fun _ =>
    Preserves.bind (rrk_preserves_lookupId _ _) fun ⟨_, _⟩ =>
    Preserves.bind (Preserves.receiveMessage _) fun _ =>
    Preserves.bind (Preserves.receiveMessage _) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => by
      cases DY.Libsignal.PQXDH.bobAgreement _ _ _ _ _ _ _ with
      | none => exact Preserves.failure
      | some _ => exact Preserves.pure _
  cases kh.opk with
  | none => exact Preserves.bind (Preserves.pure none) hjp
  | some i => exact Preserves.bind (rrk_preserves_getKey _ i _) fun _ => Preserves.bind (Preserves.pure _) hjp

private theorem rrk_setRecvChain {tr : ExecTrace} {recv : List RecvChain} {c' : RecvChain}
    (hr : ∀ c ∈ recv, c.ratchetKey.AttackerKnows tr) (hc' : c'.ratchetKey.AttackerKnows tr) :
    ∀ c ∈ setRecvChain recv c', c.ratchetKey.AttackerKnows tr := by
  intro c hc; unfold setRecvChain at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  split_ifs
  · exact hc'
  · exact hr x hx

private theorem rrk_append_le_trans {E : Type} [DY.ExecTraceTypes.Has E] {t₀ t : ExecTrace} {e : E}
    (h : t₀ ≤ t) : t₀ ≤ t.append e :=
  DY.Trace.le_trans _ _ _ h (DY.Trace.append_le t e)

private theorem rrk_bind_traceLength {α : Type} {f : Nat → Traceful α} {tr : ExecTrace}
    (hf : RecvRkKnownKg ((f tr.length).run tr).2.val) :
    RecvRkKnownKg (((traceLength >>= f).run tr).2.val) := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  have htl : (traceLength.run tr).1 = some tr.length ∧ (traceLength.run tr).2.val = tr := by
    unfold traceLength; rw [DY.Traceful.run_mk]; exact ⟨rfl, rfl⟩
  rw [htl.1, htl.2]; exact hf

private theorem rrk_bind_logEv {Ev α : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {ev : Ev} {f : Unit → Traceful α} {tr : ExecTrace}
    (hf : RecvRkKnownKg ((f ()).run (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev))).2.val) :
    RecvRkKnownKg (((logEvent ev >>= f).run tr).2.val) := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  have h : ((logEvent ev).run tr).1 = some () ∧
      ((logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev) := by
    simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
      DY.Traceful.run_mk, DY.Traceful.run_pure, and_self]
  rw [h.1, h.2]; exact hf

private theorem rrk_bind_send {α : Type} {m : DY.Bytes} {f : Nat → Traceful α} {tr : ExecTrace}
    (hf : RecvRkKnownKg ((f tr.length).run (tr.append (⟨m⟩ : DY.Network.ExecEntryT))).2.val) :
    RecvRkKnownKg (((DY.Network.sendMessage m >>= f).run tr).2.val) := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  have h : ((DY.Network.sendMessage m).run tr).1 = some tr.length ∧
      ((DY.Network.sendMessage m).run tr).2.val = tr.append (⟨m⟩ : DY.Network.ExecEntryT) := by
    simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, and_self]
  rw [h.1, h.2]; exact hf

private theorem rrk_bind_storeTrSt {α : Type} {p : Participant} {st : TRState} {f : Nat → Traceful α} {tr : ExecTrace}
    (hf : RecvRkKnownKg ((f tr.length).run (tr.append (⟨⟨p, st⟩⟩ : TrStE))).2.val) :
    RecvRkKnownKg (((storeLocalState p st >>= f).run tr).2.val) := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  have h : ((storeLocalState p st).run tr).1 = some tr.length ∧ ((storeLocalState p st).run tr).2.val =
        tr.append (⟨⟨p, st⟩⟩ : TrStE) := by
    simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, and_self]
  rw [h.1, h.2]; exact hf

private theorem rrk_bind_failure {α β : Type} {f : α → Traceful β} {tr : ExecTrace} (h : RecvRkKnownKg tr) :
    RecvRkKnownKg (((failure >>= f).run tr).2.val) := by
  simp only [DY.Traceful.run_bind, DY.Traceful.run_failure]; exact h

private theorem rrk_bind_decInMem {tr₀ : ExecTrace} {st₀ : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrIdx : UInt32} {α : Type} {f : PendingDecrypt → Traceful α}
    (h₀ : RecvRkKnownKg tr₀) (hst₀ : ∀ c ∈ st₀.recv, c.ratchetKey.AttackerKnows tr₀)
    (hpk : msg.ratchetKey.AttackerKnows tr₀) (hf : ∀ (pd : PendingDecrypt) (tr : ExecTrace),
      tr₀ ≤ tr → RecvRkKnownKg tr →
      (∀ c ∈ setRecvChain pd.st.recv pd.c', c.ratchetKey.AttackerKnows tr) →
      RecvRkKnownKg ((f pd).run tr).2.val) :
    RecvRkKnownKg (((DY.Libsignal.TripleRatchet.decryptInMemory st₀ msg pqIdx spqrIdx >>= f).run tr₀).2.val) := by
  have htail : ∀ (st : TRState) (c : RecvChain) (ratcheted : Bool) (tr : ExecTrace)
      (seed : DY.Bytes) (c' : RecvChain) (spqr' key : DY.Bytes),
      tr₀ ≤ tr → RecvRkKnownKg tr →
      (∀ x ∈ st.recv, x.ratchetKey.AttackerKnows tr) → c.ratchetKey = msg.ratchetKey →
      consumeMessageKey c msg.counter = some (seed, c') →
      RecvRkKnownKg (((do
        let _ ← DY.Network.sendMessage key
        let pqSalt ← DY.Network.receiveMessage pqIdx
        let plaintext ← DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed
        pure (DY.Libsignal.TripleRatchet.PendingDecrypt.mk st msg c c' ratcheted spqr' pqSalt seed plaintext)) >>= f).run tr).2.val :=
    fun st c ratcheted tr seed c' spqr' key hle htr hst hc_rk hcons => by
      have hc'_rk : c'.ratchetKey = c.ratchetKey := by
        unfold consumeMessageKey at hcons; split at hcons
        · cases hcons
        · split at hcons
          · cases hcons
          · split at hcons
            · cases hcons
            · injection hcons with hcons'; exact (congrArg (fun q => q.2.ratchetKey) hcons').symm
      rw [run_bind_assoc_snd]
      refine rrk_bind_send ?_
      have h1 : RecvRkKnownKg (tr.append (⟨key⟩ : DY.Network.ExecEntryT)) := recvRkKnownKg_append_nonTrSt rfl htr
      have hle1 : tr ≤ tr.append (⟨key⟩ : DY.Network.ExecEntryT) := DY.Trace.append_le tr _
      rw [run_bind_assoc_snd]
      refine bind_receiveMessage_at pqIdx _ h1 fun pqSalt _ _ => ?_
      rw [run_bind_assoc_snd, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have h3 := Symbolic.Swarm.COMPOSED.CompTrace.verifyMacAndDecrypt_trace st msg pqSalt seed (tr.append (⟨key⟩ : DY.Network.ExecEntryT))
      rw [h3]; cases ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed).run _).1 with
      | none => exact h1
      | some pt =>
        dsimp only; rw [run_pure_bind_snd]
        exact hf _ _ (DY.Trace.le_trans _ _ _ hle hle1) h1 (rrk_setRecvChain
          (fun x hx => DY.Bytes.AttackerKnows_le _ _ _ hle1 (hst x hx))
          (DY.Bytes.AttackerKnows_le _ _ _ (DY.Trace.le_trans _ _ _ hle hle1) (by rw [hc'_rk, hc_rk]; exact hpk)))
  unfold DY.Libsignal.TripleRatchet.decryptInMemory DY.Libsignal.TripleRatchet.ensureReceiverChain
  rw [run_bind_assoc_snd]
  cases hfind : findRecvChain st₀.recv msg.ratchetKey with
  | some c =>
    have hc_rk : c.ratchetKey = msg.ratchetKey := by
      unfold findRecvChain at hfind
      exact beq_iff_eq.mp (List.find?_some (p := fun (x : RecvChain) => x.ratchetKey == msg.ratchetKey) hfind)
    rw [run_pure_bind_snd]; dsimp only
    cases hcons : consumeMessageKey c msg.counter with
    | none => exact rrk_bind_failure h₀
    | some sc =>
      rcases sc with ⟨seed, c'⟩
      cases hspqr : DY.Spqr.spqrRecv st₀.spqr msg.pqRatchet spqrIdx with
      | none => exact rrk_bind_failure h₀
      | some sk => rcases sk with ⟨spqr', key⟩; exact htail st₀ c false tr₀ seed c' spqr' key (DY.Trace.le_refl _) h₀ hst₀ hc_rk hcons
  | none =>
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases hhs : recvHalfStep st₀.toDRState msg.ratchetKey with
    | none => rw [run_bind_assoc_snd]; exact rrk_bind_failure h₀
    | some p =>
      rcases p with ⟨rk1, c1⟩
      have hc1_rk : c1.ratchetKey = msg.ratchetKey := by
        unfold recvHalfStep at hhs; split at hhs
        · cases hhs
        · injection hhs with hhs'; exact (congrArg (fun q => q.2.ratchetKey) hhs').symm
      dsimp only
      rw [run_bind_assoc_snd, run_bind_assoc_snd, run_genRand_bind_snd, run_pure_bind_snd, run_pure_bind_snd]
      dsimp only
      have h₁ : RecvRkKnownKg (tr₀.append (DY.Random.ExecEntryT.mk 32)) := recvRkKnownKg_append_nonTrSt rfl h₀
      have hle01 : tr₀ ≤ tr₀.append (DY.Random.ExecEntryT.mk 32) := DY.Trace.append_le tr₀ _
      cases hcons : consumeMessageKey c1 msg.counter with
      | none => exact rrk_bind_failure h₁
      | some sc =>
        rcases sc with ⟨seed, c'⟩
        cases hspqr : DY.Spqr.spqrRecv st₀.spqr msg.pqRatchet spqrIdx with
        | none => exact rrk_bind_failure h₁
        | some sk =>
          rcases sk with ⟨spqr', key⟩
          refine htail _ c1 true _ seed c' spqr' key hle01 h₁ (fun c hc => ?_) hc1_rk hcons
          unfold DY.Libsignal.TripleRatchet.pushRecvChain at hc
          have hm := List.mem_of_mem_drop hc
          rcases List.mem_append.mp hm with hm0 | hm1
          · exact DY.Bytes.AttackerKnows_le _ _ _ hle01 (hst₀ c hm0)
          · rw [List.mem_singleton.mp hm1, hc1_rk]; exact DY.Bytes.AttackerKnows_le _ _ _ hle01 hpk

private theorem rrk_logMkAndStore {tr₀ : ExecTrace} {me : Participant}
    {s : SessionInfo} {dir : DY.Libsignal.TripleRatchet.KeyDir}
    {seed pqSalt : DY.Bytes} {ctr : UInt32} {rIdx stIdx : Nat} {st : TRState}
    (h₀ : RecvRkKnownKg tr₀) (hrecv : ∀ c ∈ st.recv, c.ratchetKey.AttackerKnows tr₀) :
    RecvRkKnownKg ((logMessageKeyAndStore me s dir seed pqSalt ctr rIdx stIdx st).run tr₀).2.val := by
  unfold logMessageKeyAndStore
  refine rrk_bind_logEv ?_
  have h1 : RecvRkKnownKg (tr₀.append (⟨MessageKey s dir seed pqSalt ctr rIdx stIdx⟩ : DY.ProtocolEvent.ExecEntryT TREvent)) :=
    recvRkKnownKg_append_nonTrSt rfl h₀
  have hle1 := DY.Trace.append_le tr₀ (⟨MessageKey s dir seed pqSalt ctr rIdx stIdx⟩ : DY.ProtocolEvent.ExecEntryT TREvent)
  simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact recvRkKnownKg_append_trSt me st (fun c hc => DY.Bytes.AttackerKnows_le _ _ _ hle1 (hrecv c hc)) h1

private theorem rrk_pendingCommit {tr₀ : ExecTrace} {pd : PendingDecrypt}
    {me : Participant} {pIdx : Option Nat} (h₀ : RecvRkKnownKg tr₀)
    (hrecv : ∀ c ∈ setRecvChain pd.st.recv pd.c', c.ratchetKey.AttackerKnows tr₀) :
    RecvRkKnownKg ((pd.commit me pIdx).run tr₀).2.val := by
  have htail : ∀ idx tr, tr₀ ≤ tr → RecvRkKnownKg tr → RecvRkKnownKg (((do
        logSkippedKeys (pd.st.sessionInfo me) pd.msg.ratchetKey pd.c.rIdx idx pd.c.chainKey pd.c.index (pd.msg.counter.toNat - pd.c.index.toNat)
        logEvent (Received me pd.st.peer pd.msg.ratchetKey pd.msg.counter pd.plaintext)
        logMessageKeyAndStore me (pd.st.sessionInfo me) .receiver pd.seed pd.pqSalt pd.msg.counter pd.c.rIdx idx
          { pd.st with recv := setRecvChain pd.st.recv pd.c', spqr := pd.spqr' }).run tr).2.val) := fun idx tr hle htr => by
    let act := logSkippedKeys (pd.st.sessionInfo me) pd.msg.ratchetKey pd.c.rIdx idx pd.c.chainKey pd.c.index (pd.msg.counter.toNat - pd.c.index.toNat)
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
    have h1 : RecvRkKnownKg (act.run tr).2.val := rrk_preserves_logSkipped (pd.st.sessionInfo me) pd.msg.ratchetKey pd.c.rIdx idx pd.c.chainKey pd.c.index (pd.msg.counter.toNat - pd.c.index.toNat) tr htr
    have hle1 : tr₀ ≤ (act.run tr).2.val := DY.Trace.le_trans _ _ _ hle (act.run tr).2.property
    cases (act.run tr).1 with
    | none => exact h1
    | some _ =>
      dsimp only
      refine rrk_bind_logEv ?_
      let evR : DY.ProtocolEvent.ExecEntryT TREvent :=
        ⟨Received me pd.st.peer pd.msg.ratchetKey pd.msg.counter pd.plaintext⟩
      have h2 := recvRkKnownKg_append_nonTrSt (e := evR) rfl h1
      have hle2 := DY.Trace.le_trans _ _ _ hle1 (DY.Trace.append_le (act.run tr).2.val evR)
      exact rrk_logMkAndStore h2 (fun c hc => DY.Bytes.AttackerKnows_le _ _ _ hle2 (hrecv c hc))
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit
  cases pIdx with
  | some idx => exact htail idx tr₀ (DY.Trace.le_refl _) h₀
  | none =>
    exact rrk_bind_traceLength (htail _ tr₀ (DY.Trace.le_refl _) h₀)

private theorem rrk_bind_receiveSignalMsg {tr₀ : ExecTrace} {msgH : Nat} {α : Type}
    {f : TRSignalMsg → Traceful α} (h₀ : RecvRkKnownKg tr₀)
    (hf : ∀ msg, msg.ratchetKey.AttackerKnows tr₀ → RecvRkKnownKg ((f msg).run tr₀).2.val) :
    RecvRkKnownKg (((DY.Libsignal.TripleRatchet.receiveSignalMsg msgH >>= f).run tr₀).2.val) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  rw [run_bind_assoc_snd]
  refine bind_receiveMessage_at msgH tr₀ h₀ fun raw _ hraw_ak => ?_
  cases hparse : parseTrSignalMsg raw with
  | none => exact rrk_bind_failure h₀
  | some msg =>
    rw [run_bind_assoc_snd]
    refine bind_guardP_at _ tr₀ h₀ fun _ => ?_
    rw [run_pure_bind_snd]
    exact hf msg (Symbolic.Swarm.CREF.TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hraw_ak hparse).1

private theorem recvRk_attackerKnows_of_reachable
    {tr : ExecTrace} (hreach : tr.Reachable reachability) : RecvRkKnownKg tr := by
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  refine Symbolic.Swarm.COMPOSED.CompTrace.composed_reachable_induction
    (fun i e he => by have hlt := at?_eq_some_lt_length_kg he; rw [DY.Trace.length_eq_1] at hlt; omega)
    (fun m _ _ h => recvRkKnownKg_append_nonTrSt rfl h) (fun p => by
      unfold DY.Libsignal.PQXDH.registerIdentity
      exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
        Preserves.bind (rrk_preserves_genRand _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ => rrk_preserves_storePq _ _)
    (fun p skIdx => by
      unfold DY.Libsignal.PQXDH.registerCorruptIdentity
      exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
        Preserves.bind (Preserves.receiveMessage skIdx) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ =>
        rrk_preserves_logEv (fun _ => rfl) _)
    (fun b idH => by
      unfold DY.Libsignal.PQXDH.genSignedPrekey
      exact Preserves.bind (rrk_preserves_getKey _ _ _) fun _ =>
        Preserves.bind (rrk_preserves_genRand _) fun _ =>
        Preserves.bind (rrk_preserves_genRand _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ =>
        Preserves.bind (rrk_preserves_storePq _ _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ => Preserves.pure _)
    (fun b idH => by
      unfold DY.Libsignal.PQXDH.genPQPrekey
      exact Preserves.bind (rrk_preserves_getKey _ _ _) fun _ =>
        Preserves.bind (rrk_preserves_genRand _) fun _ =>
        Preserves.bind (rrk_preserves_genRand _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ =>
        Preserves.bind (rrk_preserves_storePq _ _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ => Preserves.pure _)
    (fun b => by
      unfold DY.Libsignal.PQXDH.genOneTimePrekey
      exact Preserves.bind (rrk_preserves_genRand _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ =>
        Preserves.bind (rrk_preserves_storePq _ _) fun _ =>
        Preserves.bind (rrk_preserves_send _) fun _ => Preserves.pure _)
    (fun a b idH regB bh tr₀ h₀ => by
      unfold DY.Libsignal.Composed.aliceStart DY.Libsignal.PQXDH.aliceHandshake
      rw [run_bind_assoc_snd]
      refine Symbolic.Swarm.COMPOSED.CompTrace.bind_getKey_at a idH .identity tr₀ h₀ fun ikA _ => ?_
      rw [run_bind_assoc_snd]
      refine Symbolic.Swarm.COMPOSED.CompTrace.bind_lookupIdentity_at b regB tr₀ h₀ fun ikB vkB _ _ => ?_
      rw [run_bind_assoc_snd]
      refine bind_receiveMessage_at bh.spk tr₀ h₀ fun spk _ hspk_ak => ?_
      rw [run_bind_assoc_snd]
      refine bind_receiveMessage_at bh.spkSig tr₀ h₀ fun spkSig _ _ => ?_
      rw [run_bind_assoc_snd]
      refine bind_receiveMessage_at bh.pqpk tr₀ h₀ fun pqpk _ _ => ?_
      rw [run_bind_assoc_snd]
      refine bind_receiveMessage_at bh.pqpkSig tr₀ h₀ fun pqpkSig _ _ => ?_
      rw [run_bind_assoc_snd]
      refine bind_guardP_at _ tr₀ h₀ fun _ => ?_
      rw [run_bind_assoc_snd]
      refine bind_guardP_at _ tr₀ h₀ fun _ => ?_
      have hcont : ∀ opk, RecvRkKnownKg (((Symbolic.Swarm.COMPOSED.CompTrace.aliceHandshakeJp ikA ikB spk pqpk opk >>= fun o => do
          let dhsA ← DY.Random.genRand 32
          have stA : TRState := DY.Libsignal.TripleRatchet.initAliceState b (serializedIk o.ikA) (serializedIk o.ikB)
            dhsA o.spk o.keys.rk o.keys.ck o.keys.pqr
          let _ ← DY.Network.sendMessage o.ek
          let _ ← DY.Network.sendMessage o.ct
          let doneIdx ← traceLength
          logEvent (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)
          logEvent (DY.Libsignal.TripleRatchet.TREvent.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk)
          logEvent (DY.Libsignal.Composed.ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx)
          storeLocalState a stA).run tr₀).2.val) := fun opk => by
        refine Symbolic.Swarm.COMPOSED.CompTrace.bind_aliceHandshakeJp_at ikA ikB spk pqpk opk tr₀
          (recvRkKnownKg_append_nonTrSt rfl h₀) fun _ _ => ?_
        have h1 : RecvRkKnownKg ((tr₀.append (DY.Random.ExecEntryT.mk 32)).append (DY.Random.ExecEntryT.mk 32)) :=
          recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl h₀)
        have hle01 : tr₀ ≤ (tr₀.append (DY.Random.ExecEntryT.mk 32)).append (DY.Random.ExecEntryT.mk 32) :=
          rrk_append_le_trans (DY.Trace.append_le tr₀ (DY.Random.ExecEntryT.mk 32))
        dsimp only [Symbolic.Swarm.COMPOSED.CompTrace.aliceOut]
        rw [run_genRand_bind_snd]
        refine rrk_bind_send (rrk_bind_send (rrk_bind_traceLength (rrk_bind_logEv (rrk_bind_logEv (rrk_bind_logEv ?_)))))
        simp only [storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
        refine recvRkKnownKg_append_trSt a _ (fun c hc => ?_)
          (recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl
            (recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl
              (recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl h1))))))
        unfold DY.Libsignal.TripleRatchet.initAliceState at hc
        rw [List.mem_singleton.mp hc]
        exact DY.Bytes.AttackerKnows_le _ _ _ (rrk_append_le_trans (rrk_append_le_trans (rrk_append_le_trans
            (rrk_append_le_trans (rrk_append_le_trans (rrk_append_le_trans hle01)))))) hspk_ak
      dsimp only
      cases bh.opk with
      | none =>
        rw [run_bind_assoc_snd, run_pure_bind_snd]
        exact hcont none
      | some i =>
        rw [run_bind_assoc_snd]
        refine bind_receiveMessage_at i tr₀ h₀ fun opk _ _ => ?_
        rw [run_bind_assoc_snd, run_pure_bind_snd]
        exact hcont (some opk))
    (fun b a kh regA mh pqIdx spqrIdx tr₀ h₀ => by
      unfold DY.Libsignal.Composed.bobStart
      rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have h1 := rrk_preserves_bobHandshake b a kh regA mh.ek mh.ct tr₀ h₀
      cases ((bobHandshake b a kh regA mh.ek mh.ct).run tr₀).1 with
      | none => exact h1
      | some o =>
        dsimp only
        refine rrk_bind_receiveSignalMsg h1 fun msg hpk => ?_
        refine rrk_bind_decInMem h1 (fun _ hc => nomatch hc) hpk fun pd tr2 _ h2 hrecv => ?_
        have htail : ∀ opkOpt tr3, tr2 ≤ tr3 → RecvRkKnownKg tr3 → RecvRkKnownKg (((do
              let doneIdx ← traceLength
              logEvent (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk opkOpt o.ek o.ct o.keys)
              pd.logRatchet b
              logEvent (DY.Libsignal.Composed.ComposedEvent.HandshakeSession (pd.st.sessionInfo b) doneIdx)
              pd.commit b).run tr3).2.val) := fun opkOpt tr3 hle23 h3 => by
          refine rrk_bind_traceLength (rrk_bind_logEv ?_)
          let evB : DY.ProtocolEvent.ExecEntryT PQXDHEvent :=
            ⟨DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk opkOpt o.ek o.ct o.keys⟩
          have h4 : RecvRkKnownKg (tr3.append evB) := recvRkKnownKg_append_nonTrSt rfl h3
          have hle24 : tr2 ≤ tr3.append evB := rrk_append_le_trans hle23
          unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
          cases pd.ratcheted with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [run_pure_bind_snd]
            refine rrk_bind_logEv ?_
            exact rrk_pendingCommit (recvRkKnownKg_append_nonTrSt rfl h4) fun c hc =>
              DY.Bytes.AttackerKnows_le _ _ _ (rrk_append_le_trans hle24) (hrecv c hc)
          | true =>
            simp only [↓reduceIte]
            rw [run_bind_assoc_snd]
            refine rrk_bind_logEv (rrk_bind_logEv (rrk_bind_logEv ?_))
            exact rrk_pendingCommit
              (recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl h4)))
              fun c hc => DY.Bytes.AttackerKnows_le _ _ _
                (rrk_append_le_trans (rrk_append_le_trans (rrk_append_le_trans hle24))) (hrecv c hc)
        cases o.opk with
        | none => exact htail none tr2 (DY.Trace.le_refl _) h2
        | some opk =>
          rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
          have hg : ((DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk).run tr2).2.val = tr2 := by
            unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
          rw [hg]; cases ((DY.Libsignal.TripleRatchet.guardTrace _).run tr2).1 with
          | none => exact h2
          | some _ =>
            dsimp only; refine rrk_bind_logEv ?_
            exact htail (some opk) _ (DY.Trace.append_le tr2 _) (recvRkKnownKg_append_nonTrSt rfl h2))
    (fun me stH cLen pqIdx tr₀ h₀ => by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      refine bind_getLocalState_tr_at me stH tr₀ h₀ fun st hst => ?_
      have hst_r : ∀ c ∈ st.recv, c.ratchetKey.AttackerKnows tr₀ := h₀ stH ⟨⟨me, st⟩⟩ hst
      refine bind_guardP_at _ tr₀ h₀ fun _ => ?_
      rw [run_genRand_bind_snd, run_genRand_bind_snd]
      let tr₁ := (tr₀.append (DY.Random.ExecEntryT.mk 32)).append (DY.Random.ExecEntryT.mk cLen)
      have h1 : RecvRkKnownKg tr₁ := recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl h₀)
      have hle01 : tr₀ ≤ tr₁ := rrk_append_le_trans (DY.Trace.append_le tr₀ (DY.Random.ExecEntryT.mk 32))
      dsimp only
      generalize DY.Spqr.spqrSend st.spqr (Symbolic.Swarm.COMPOSED.CompTrace.mkRand (tr₀.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).length cLen) = spqrOut
      rcases spqrOut with ⟨spqr', key, pqMsg⟩
      refine rrk_bind_send ?_
      have h2 : RecvRkKnownKg (tr₁.append (⟨key⟩ : DY.Network.ExecEntryT)) := recvRkKnownKg_append_nonTrSt rfl h1
      have hle02 : tr₀ ≤ tr₁.append (⟨key⟩ : DY.Network.ExecEntryT) := rrk_append_le_trans hle01
      generalize DY.Libsignal.TripleRatchet.kdfCk st.cks = kdfOut
      rcases kdfOut with ⟨ck', seed⟩
      refine bind_receiveMessage_at pqIdx _ h2 fun pqSalt _ _ => ?_
      refine rrk_bind_logEv ?_
      let evS : DY.ProtocolEvent.ExecEntryT TREvent :=
        ⟨DY.Libsignal.TripleRatchet.TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
          (Symbolic.Swarm.COMPOSED.CompTrace.mkRand tr₀.length 32)⟩
      have h3 : RecvRkKnownKg ((tr₁.append (⟨key⟩ : DY.Network.ExecEntryT)).append evS) := recvRkKnownKg_append_nonTrSt rfl h2
      have hle03 : tr₀ ≤ (tr₁.append (⟨key⟩ : DY.Network.ExecEntryT)).append evS := rrk_append_le_trans hle02
      unfold logMessageKeyAndStore
      rw [run_bind_assoc_snd]
      refine rrk_bind_logEv (rrk_bind_storeTrSt ?_)
      exact rrk_preserves_send _ _ (recvRkKnownKg_append_trSt me _
        (fun c hc => DY.Bytes.AttackerKnows_le _ _ _ (rrk_append_le_trans hle03) (hst_r c hc))
        (recvRkKnownKg_append_nonTrSt rfl h3)))
    (fun me stH => by
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
      exact Preserves.bind (Preserves.getLocalState_tr _ _) fun _ =>
        Preserves.bind (rrk_preserves_genRand _) fun _ => Preserves.failure)
    (fun me stH msgH pqIdx spqrIdx tr₀ h₀ => by
      unfold DY.Libsignal.TripleRatchet.messageDecrypt
      refine bind_getLocalState_tr_at me stH tr₀ h₀ fun st hst => ?_
      refine rrk_bind_receiveSignalMsg h₀ fun msg hpk => ?_
      refine rrk_bind_decInMem h₀ (h₀ stH ⟨⟨me, st⟩⟩ hst) hpk fun pd tr2 _ h2 hrecv => ?_
      rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have h3 : RecvRkKnownKg ((pd.logRatchet me).run tr2).2.val := by
        unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
        cases pd.ratcheted with
        | false => exact Preserves.pure () tr2 h2
        | true => exact (Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_logEv (fun _ => rfl) _) tr2 h2
      have hle23 := ((pd.logRatchet me).run tr2).2.property
      cases ((pd.logRatchet me).run tr2).1 with
      | none => exact h3
      | some _ =>
        dsimp only
        exact rrk_pendingCommit h3 fun c hc => DY.Bytes.AttackerKnows_le _ _ _ hle23 (hrecv c hc))
    (fun me stH msgH skH pqIdx spqrIdx tr₀ h₀ => by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      refine bind_getLocalState_tr_at me stH tr₀ h₀ fun st hst => ?_
      have hst_r : ∀ c ∈ st.recv, c.ratchetKey.AttackerKnows tr₀ := h₀ stH ⟨⟨me, st⟩⟩ hst
      refine rrk_bind_receiveSignalMsg h₀ fun msg _ => ?_
      rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have hge : ((DY.getEntry skH : Traceful Symbolic.Swarm.CREF.TR.RecvDec.TREntry).run tr₀).2.val = tr₀ := by
        simp only [DY.getEntry_eq_1, DY.Traceful.run_mk]
      rw [hge]; cases ((DY.getEntry skH : Traceful Symbolic.Swarm.CREF.TR.RecvDec.TREntry).run tr₀).1 with
      | none => exact h₀
      | some e =>
        rcases e with ⟨ev⟩; cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          dsimp only
          refine bind_guardP_at _ tr₀ h₀ fun _ => ?_
          rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
          have hg : ((DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.TripleRatchet.skippedKeyUsedB tr skH).run tr₀).2.val = tr₀ := by
            unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
          rw [hg]; cases ((DY.Libsignal.TripleRatchet.guardTrace _).run tr₀).1 with
          | none => exact h₀
          | some _ =>
            dsimp only; cases DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrIdx with
            | none => simp [DY.Traceful.run_failure]; exact h₀
            | some sk =>
              rcases sk with ⟨spqr', key⟩; dsimp only
              refine rrk_bind_send ?_
              have h1 : RecvRkKnownKg (tr₀.append (⟨key⟩ : DY.Network.ExecEntryT)) := recvRkKnownKg_append_nonTrSt rfl h₀
              have hle01 : tr₀ ≤ tr₀.append (⟨key⟩ : DY.Network.ExecEntryT) := DY.Trace.append_le tr₀ _
              refine bind_receiveMessage_at pqIdx _ h1 fun pqSalt _ _ => ?_
              rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
              have h2 := Symbolic.Swarm.COMPOSED.CompTrace.verifyMacAndDecrypt_trace st msg pqSalt seed (tr₀.append (⟨key⟩ : DY.Network.ExecEntryT))
              rw [h2]; cases ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed).run _).1 with
              | none => exact h1
              | some pt =>
                dsimp only
                refine rrk_bind_logEv (rrk_bind_logEv ?_)
                exact rrk_logMkAndStore (recvRkKnownKg_append_nonTrSt rfl (recvRkKnownKg_append_nonTrSt rfl h1))
                  fun c hc => DY.Bytes.AttackerKnows_le _ _ _
                    (rrk_append_le_trans (rrk_append_le_trans hle01)) (hst_r c hc)
        | _ => simp [DY.Traceful.run_failure]; exact h₀)
    (fun me stH k => by
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine Preserves.bind (Preserves.getLocalState_tr _ _) fun st => ?_
      cases k with
      | rk | dhs | cks => exact Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _
      | ckr pk => dsimp only; cases findRecvChain st.recv pk with
        | none => exact Preserves.failure
        | some _ => exact Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _)
    (fun me stH => by
      unfold DY.Libsignal.TripleRatchet.exposeSpqr
      exact Preserves.bind (Preserves.getLocalState_tr _ _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _)
    (fun skIdx => by
      unfold DY.Libsignal.TripleRatchet.exposeSkipped
      refine Preserves.bind (Preserves.getEntry skIdx) fun ⟨ev⟩ => ?_
      cases ev with
      | SkippedKeyStored _ _ _ _ _ _ =>
        exact Preserves.bind (Preserves.guardTrace _) fun _ =>
          Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _
      | _ => exact Preserves.failure)
    (fun p stH => by
      unfold DY.Libsignal.PQXDH.compromiseIK
      exact Preserves.bind (rrk_preserves_getKey _ _ _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _)
    (fun b stH => by
      unfold DY.Libsignal.PQXDH.compromiseSPK
      exact Preserves.bind (rrk_preserves_getKey _ _ _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _)
    (fun b stH => by
      unfold DY.Libsignal.PQXDH.compromisePQSPK
      exact Preserves.bind (rrk_preserves_getKey _ _ _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _)
    (fun b stH => by
      unfold DY.Libsignal.PQXDH.compromiseOPK
      exact Preserves.bind (rrk_preserves_getKey _ _ _) fun _ =>
        Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
        Preserves.bind (rrk_preserves_logEv (fun _ => rfl) _) fun _ => rrk_preserves_send _)
    (by unfold DY.Libsignal.PQXDH.breakDH; exact rrk_preserves_logEv (fun _ => rfl) _)
    (by unfold DY.Libsignal.PQXDH.breakKEM; exact rrk_preserves_logEv (fun _ => rfl) _) (fun i tr₀ h₀ => by
      rcases Symbolic.Proofs.DyWP.TraceWP.invertDH_next_eq_self_or_sendMessage i tr₀ with h1 | ⟨sk, h1⟩
      · rw [h1]; exact h₀
      · rw [h1]; exact rrk_preserves_send sk tr₀ h₀)
    (fun i tr₀ h₀ => by
      rcases Symbolic.Proofs.DyWP.TraceWP.invertKEM_next_eq_self_or_sendMessage i tr₀ with h1 | ⟨sk, h1⟩
      · rw [h1]; exact h₀
      · rw [h1]; exact rrk_preserves_send sk tr₀ h₀)
    hreach

/-! ### 3C. Concrete-to-Symbolic Witness Construction and Collision Split -/

private theorem tryFrom_serialized_kg {body : HwBytes} {m : SignalMessage}
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) : m.serialized = body := by
  simp only [SignalMessage.tryFrom, bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at htry
  split at htry; · cases htry
  split at htry; · cases htry
  split at htry; · cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  rfl

private theorem parsePreKeyWire_whisper_none_kg (body : HwBytes) : parsePreKeyWire
      (wireWhisperTag :: body) = none := by
  unfold parsePreKeyWire
  simp [wireWhisperTag, wirePrekeyTag]

private theorem gamma_mac_and_dec_of_branch_kg {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) {g : Ghost} {tr : ExecTrace}
    {st₀ : TRState} {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {remIk : IdentityKey} {expected : Option HwBytes} {b pt newPqrState : HwBytes}
    {pqrKey : Salt} {parsed : SignalMessage} {mkGen : MessageKeyGenerator} {t₀ mkSeed : DY.Bytes} {msg₀ : TRSignalMsg}
    (hrel : StateRel interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀
      (sessionToRecordRec s_old))
    (hks₀ : TRKeyShape interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀)
    (hRem : s_old.state.remoteIdentity = some remIk)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g tr b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hseed_eq : mkGen.seed =
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g mkSeed)
    (hspqr_recv : (spqrV1 realCrypto.F realPqxdhPrims.K).recv s_old.state.pqRatchetState parsed.pqRatchet =
      .ok (newPqrState, pqrKey))
    (hMac : parsed.verifyMacWithAddresses (cryptoOf' (interpOfParams interp realPEParams)).F expected
      remIk s_old.state.localIdentity
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).macKey = true)
    (hDec : (Proofs.libsignal.SR.interpW (interpOfParams interp realPEParams)).dec
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).iv
      parsed.ciphertext = some pt) :
    let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
    let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
    s_old.state.pqRatchetState = gamma interp S g st₀.spqr ∧
    b.drop (b.length - 8) = gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey
          st₀.peerIk st₀.myIk msg₀.wire) ∧
    interp aesCbcDecryptSymbol [parsed.ciphertext, gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some pt := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  obtain ⟨_, _, hspqr_pre, hloc_ser, ⟨rem0, hrem0, hrem_ser⟩, _⟩ :=
    stateRel_sessionToRecordRec_extract_TR interp S g st₀ s_old hrel
  rw [hRem] at hrem0; injection hrem0 with hrem_eq; subst hrem_eq
  have hpeer_ser : remIk.serialize = gamma interp S g st₀.peerIk := hrem_ser.trans hks₀.peerIk_ser
  have hmy_ser : s_old.state.localIdentity.serialize = gamma interp S g st₀.myIk := hloc_ser.trans hks₀.myIk_ser
  have hfm := ht₀.2.2.2 msg₀ hparse₀
  have hwire_take : gamma interp S g msg₀.wire = b.take (b.length - 8) := hfm.1
  have hpq_gam : gamma interp S g msg₀.pqRatchet = parsed.pqRatchet := (hfm.2.2.2 parsed hTryFrom).2.2.1
  have hk_own_gam : gamma interp S g k_own = spqrKeyBytes (saltToBytes pqrKey) :=
    (gamma_spqrRecv_realOpaqueSem hmatch g st₀.spqr msg₀.pqRatchet s_old.state.pqRatchetState
      parsed.pqRatchet newPqrState pqrKey hspqr_pre.symm hpq_gam hspqr_recv).2
  have hmkGen_eq : mkGen = ⟨gamma interp S g mkSeed, mkGen.counter⟩ := by
    cases mkGen; dsimp only at hseed_eq ⊢; rw [hseed_eq]
  obtain ⟨hck_eq, hmk_eq, hiv_eq, _⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins.gamma_trMsgKeys_eq_generateKeys
      interp S g k_own mkSeed mkGen.counter pqrKey hk_own_gam
  have hF : (cryptoOf' (interpOfParams interp realPEParams)).F = sha256CompressFunction interp := by
    rw [cryptoOf'_interpOfParams_kg interp realPEParams]; rfl
  have hMacBytes : b.drop (b.length - 8) = gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey
          st₀.peerIk st₀.myIk msg₀.wire) := by
    have hmac_ver := verifyMac_of_verifyMacWithAddresses hMac
    rw [hF] at hmac_ver
    unfold SignalMessage.verifyMac CryptoGames.LibsignalSession.macLength at hmac_ver
    dsimp only at hmac_ver
    have hmac_eq := (beq_iff_eq.mp hmac_ver).symm
    rw [tryFrom_serialized_kg hTryFrom] at hmac_eq
    rw [hmac_eq]
    have hkey_mk : keyToBytes32 ((mkGen.generateKeys (sha256CompressFunction interp) pqrKey).macKey) =
        gamma interp S g (trMsgKeys k_own mkSeed).macKey := by
      rw [hmkGen_eq]; exact hmk_eq
    exact Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins.gamma_computeMac_tr interp S g
      (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire remIk s_old.state.localIdentity
      (mkGen.generateKeys (sha256CompressFunction interp) pqrKey).macKey
      hkey_mk hpeer_ser hmy_ser (b.take (b.length - 8)) hwire_take.symm
  have hDecOk : interp aesCbcDecryptSymbol [parsed.ciphertext, gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some pt := by
    rw [hF, interpW_interpOfParams_kg interp realPEParams] at hDec
    dsimp only [Proofs.libsignal.SR.interpW] at hDec
    rw [hmkGen_eq] at hDec
    rw [← hck_eq, ← hiv_eq]
    exact hDec
  exact ⟨hspqr_pre, hMacBytes, hDecOk⟩

private theorem reselect_noCol_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry} {salts : List DY.Bytes}
    {body : HwBytes} {parsed : SignalMessage} {t₀ rk : DY.Bytes} {msg₀ : TRSignalMsg}
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hNotCol : ¬ RecvCollisionOnKeygen interp ks S g tr vis salts t₀)
    (hNotResel : ¬ ReselectCollisionOnKeygen interp ks S g tr vis salts t₀)
    (hrk_mem : rk ∈ storedRatchetKeysKeygen ks tr msg₀)
    (hrk_gam : gamma interp S g rk = gamma interp S g msg₀.ratchetKey) (hrk_ak : rk.AttackerKnows tr) :
    ∃ (t₁ : DY.Bytes) (msg₁ : TRSignalMsg),
      t₁ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr body ∧
      parseTrSignalMsg t₁ = some msg₁ ∧
      DY.Libsignal.Composed.Refinement.Keygen.ReselectsToKg msg₀ msg₁ rk ∧
      ¬ RecvCollisionOnKeygen interp ks S g tr vis salts t₁ := by
  by_cases heq : rk = msg₀.ratchetKey
  · exact ⟨t₀, msg₀, ht₀, hparse₀, ⟨heq.symm, rfl, rfl, rfl, rfl⟩, hNotCol⟩
  · have hcat_len : t₀ = DY.Concat.concat msg₀.wire msg₀.mac ∧ msg₀.mac.length = DY.Trunc.trunc8Length := by
      obtain ⟨v₀, pc₀, ev₀, hwire₀, _⟩ := parseTrSignalMsg_eq_some_inv hparse₀
      have hp := hparse₀
      unfold parseTrSignalMsg at hp
      simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hp
      obtain ⟨⟨wire, mac⟩, hsp, f, _hwf, hmsg⟩ := hp
      subst hmsg
      dsimp only at hwire₀ ⊢
      obtain ⟨hcat, hlen⟩ := Symbolic.Swarm.CREF.TR.G1.split_eq_some_concat_and_length_tr32 hsp
      have hcat_l : t₀.length = wire.length + mac.length := by rw [hcat, DY.Concat.length_concat]
      have hw_pos : wire.length > 0 := by rw [hwire₀, length_trWireMsg_rw]; omega
      have htr8 : DY.Trunc.trunc8Length = 8 := rfl
      exact ⟨hcat, by rw [htr8] at hlen ⊢; omega⟩
    have hmac_ak : msg₀.mac.AttackerKnows tr := by
      have hsp := DY.Concat.attacker_knows_split t₀ msg₀.wire.length tr ht₀.1
      rw [hcat_len.1, DY.Concat.split_concat] at hsp
      exact hsp.2
    have hns : DY.Libsignal.Composed.Refinement.Keygen.spqrHeadedKg msg₀.mac = false := (ht₀.2.2.2 msg₀ hparse₀).2.2.1
    have hγ_pk : gamma interp S g rk = parsed.senderRatchetKey.bytes.toList :=
      hrk_gam.trans ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1
    obtain ⟨t', msg', _, _, _, hver', hrk', hctr', hct', hpq', _, ht'_rep, hparse'⟩ :=
      reselect_exists_of_macFn_kg hTryFrom ht₀ hparse₀ hγ_pk hrk_ak (fun _ => msg₀.mac)
        (fun _ _ => hmac_ak) (fun _ _ => rfl) (fun _ => hcat_len.2) (fun _ => hns)
    have hγ_t₀ : gamma interp S g t₀ = body := ht₀.2.1
    by_contra hAll
    apply hNotResel
    refine ⟨msg₀, hparse₀, rk, hrk_mem, hrk_gam, heq,
      ⟨t', hγ_t₀.symm ▸ ht'_rep, msg', hparse', hrk', hver', hctr', hct', hpq'⟩, ?_⟩
    intro t₁ ht₁ msg₁ hparse₁ hres₁
    by_contra hnc₁
    exact hAll ⟨t₁, msg₁, hγ_t₀ ▸ ht₁, hparse₁, hres₁, hnc₁⟩

private theorem runSteps_map_network_length_kg (tr : ExecTrace) (ext : List DY.Bytes) :
    (runSteps (ext.map .network) tr).length = tr.length + ext.length := by
  induction ext generalizing tr with
  | nil => simp [runSteps]
  | cons m ms ih =>
    simp only [List.map_cons, runSteps, List.length_cons]
    rw [ih, step_network_next_kg, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega

private theorem sessionBaseKeys_append_networks_kg (tr : ExecTrace) (ext : List DY.Bytes) (stateIdx : Nat) :
    sessionBaseKeys (runSteps (ext.map .network) tr) stateIdx =
    sessionBaseKeys tr stateIdx := by
  have hst_eq : (runSteps (ext.map .network) tr).getLocalStateAt TRState stateIdx =
      tr.getLocalStateAt TRState stateIdx := by
    unfold DY.ExecTrace.getLocalStateAt
    rw [at?_non_net_runSteps_map_network_kg (E := TrStE) (fun _ => rfl) ext tr stateIdx]
  unfold sessionBaseKeys
  rw [hst_eq]
  cases tr.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    dsimp only
    congr 1
    unfold sessionHandshakeEvents
    rw [runSteps_map_network_length_kg]
    have hcomp : ∀ i, (runSteps (ext.map .network) tr).getEventAt ComposedEvent i =
        tr.getEventAt ComposedEvent i := fun i => by
      simp only [DY.Trace.getEventAt_eq_1]
      rw [at?_non_net_runSteps_map_network_kg
        (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) (fun _ => rfl) ext tr i]
    have hpq : ∀ i, (runSteps (ext.map .network) tr).getEventAt PQXDHEvent i =
        tr.getEventAt PQXDHEvent i := fun i => by
      simp only [DY.Trace.getEventAt_eq_1]
      rw [at?_non_net_runSteps_map_network_kg (E := DY.ProtocolEvent.ExecEntryT PQXDHEvent) (fun _ => rfl) ext tr i]
    simp only [hcomp, hpq]
    exact filterMap_range_eq_of_suffix_none_kg (Nat.le_add_right tr.length ext.length)
      (fun _ _ => rfl) (fun j hj _ => by
        have hnone : (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none := at?_eq_none_of_le tr hj
        simp [DY.Trace.getEventAt_eq_1, hnone])

private theorem bobDoneBaseKeysKg_append_networks_kg (tr : ExecTrace) (ext : List DY.Bytes) : bobDoneBaseKeysKg
      (runSteps (ext.map .network) tr) =
    bobDoneBaseKeysKg tr := by
  unfold bobDoneBaseKeysKg
  rw [runSteps_map_network_length_kg]
  have hpq : ∀ i, (runSteps (ext.map .network) tr).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := fun i => by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [at?_non_net_runSteps_map_network_kg (E := DY.ProtocolEvent.ExecEntryT PQXDHEvent) (fun _ => rfl) ext tr i]
  simp only [hpq]
  exact filterMap_range_eq_of_suffix_none_kg (Nat.le_add_right tr.length ext.length)
    (fun _ _ => rfl) (fun j hj _ => by
      have hnone : (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := at?_eq_none_of_le tr hj
      simp [DY.Trace.getEventAt_eq_1, hnone])

private abbrev mem_bobDoneBaseKeysKg_of_sessionBaseKeys_kg :=
  @Symbolic.Proofs.Keygen.SlotEnv.mem_bobDoneBaseKeysKg_of_sessionBaseKeys

private theorem stateRel_of_agree_stampsLt_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost}
    {N : Nat} {st : TRState} {rr : DY.Libsignal.Rust.RecordRec}
    (haddr : g₁.addr = g₂.addr) (hσ : ∀ ts n, ts < N → g₁.σ ts n = g₂.σ ts n) (hst : StateStampsLt interp S g₁ N st)
    (hrel : StateRel interp S g₁ st rr) :
    StateRel interp S g₂ st rr :=
  Symbolic.Proofs.DyWP.GhostFrame.stateRel_congr_of_gammaAgree (gammaAgreeLt_of_addr_sigma interp S haddr.symm
      (fun ts hlt => funext fun n => (hσ ts n hlt).symm)) hst hrel

private theorem trKeyShape_of_agree_stampsLt_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {N : Nat} {st : TRState}
    (haddr : g₁.addr = g₂.addr) (hσ : ∀ ts n, ts < N → g₁.σ ts n = g₂.σ ts n) (hst : StateStampsLt interp S g₁ N st)
    (hks : TRKeyShape interp S g₁ st) :
    TRKeyShape interp S g₂ st :=
  Symbolic.Proofs.DyWP.GhostFrame.trKeyShape_congr_of_gammaAgree (gammaAgreeLt_of_addr_sigma interp S haddr.symm
      (fun ts hlt => funext fun n => (hσ ts n hlt).symm)) hst hks

private theorem getLocalState_append_networks_kg (tr : ExecTrace) (ext : List DY.Bytes)
    (p : Participant) (idx : Nat) :
    ((getLocalState p idx : Traceful TRState).run (runSteps (ext.map .network) tr)).1 =
    ((getLocalState p idx : Traceful TRState).run tr).1 := by
  simp only [getLocalState_tr_fst]
  rw [at?_non_net_runSteps_map_network_kg (E := TrStE) (fun _ => rfl) ext tr idx]

private theorem isCurrentSnapshot_append_networks_kg (tr : ExecTrace) (ext : List DY.Bytes)
    (idx : Nat) (hcurr : isCurrentSnapshot tr idx = true) :
    isCurrentSnapshot (runSteps (ext.map .network) tr) idx = true := by
  induction ext generalizing tr with
  | nil => exact hcurr
  | cons m ms ih =>
    simp only [List.map_cons, runSteps]
    refine ih _ ?_
    rw [step_network_next_kg]
    rw [Symbolic.Swarm.CREF.TR.RecvDec.isCurrentSnapshot_append_non_st tr (⟨m⟩ : DY.Network.ExecEntryT) rfl idx]
    exact hcurr

private theorem skippedKeyUsedB_append_networks_kg (tr : ExecTrace) (ext : List DY.Bytes) (skIdx : Nat) :
    skippedKeyUsedB (runSteps (ext.map .network) tr) skIdx =
    skippedKeyUsedB tr skIdx := by
  induction ext generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, runSteps]
    rw [ih, step_network_next_kg]
    exact skippedKeyUsedB_append_non_tr_a2 tr (⟨m⟩ : DY.Network.ExecEntryT) rfl skIdx

private theorem getMessageSentAt_two_networks_kg (tr : ExecTrace) (t' pqSalt : DY.Bytes) :
    (runSteps ([t', pqSalt].map .network) tr).getMessageSentAt tr.length = some t' ∧
    (runSteps ([t', pqSalt].map .network) tr).getMessageSentAt (tr.length + 1) = some pqSalt := by
  simp only [List.map_cons, List.map_nil, runSteps, step_network_next_kg]
  have h1 : ((tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).append (⟨pqSalt⟩ : DY.Network.ExecEntryT)).getMessageSentAt tr.length = some t' := by
    rw [DY.Trace.getMessageSentAt_eq_1, Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _
        (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
      at?_append_self_kg]
  have h2 : ((tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).append (⟨pqSalt⟩ : DY.Network.ExecEntryT)).getMessageSentAt (tr.length + 1) = some pqSalt := by
    have hlen : (tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).length = tr.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [DY.Trace.getMessageSentAt_eq_1, ← hlen, at?_append_self_kg]
  exact ⟨h1, h2⟩

private theorem at?_append_key_of_two_networks_kg (tr : ExecTrace) (t' pqSalt key : DY.Bytes) :
    (((runSteps ([t', pqSalt].map .network) tr).append
      (⟨key⟩ : DY.Network.ExecEntryT)).at? (tr.length + 1) : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ := by
  simp only [List.map_cons, List.map_nil, runSteps, step_network_next_kg]
  have hlt : tr.length + 1 < ((tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).append (⟨pqSalt⟩ : DY.Network.ExecEntryT)).length := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ hlt]
  have hlen : (tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [← hlen, at?_append_self_kg]

private theorem at?_append_rand_key_of_two_networks_kg (tr : ExecTrace) (t' pqSalt key : DY.Bytes) :
    (((((runSteps ([t', pqSalt].map .network) tr).append
      (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : DY.Network.ExecEntryT)).at?
      (tr.length + 1) : Option DY.Network.ExecEntryT)) = some ⟨pqSalt⟩ := by
  simp only [List.map_cons, List.map_nil, runSteps, step_network_next_kg]
  have hlt1 : tr.length + 1 < (((tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).append (⟨pqSalt⟩ : DY.Network.ExecEntryT)).append (⟨32⟩ : DY.Random.ExecEntryT)).length := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlt2 : tr.length + 1 < ((tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).append (⟨pqSalt⟩ : DY.Network.ExecEntryT)).length := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ hlt1,
    Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ hlt2]
  have hlen : (tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [← hlen, at?_append_self_kg]

@[expose] def SignalMsgWrapSpecKg (interp : ExternInterpretation) (ks : KeygenSetup) (evs₁ : List CliEventKg)
    (ev : RunEvent) (body : HwBytes) (wrapped : Bool) : Prop :=
  (wrapped = false ∧ ev.input = wireWhisperTag :: body) ∨
  (wrapped = true ∧ ev.party = ks.bob ∧ ∃ p : DY.Libsignal.Composed.Refinement.PreKeyFields,
      parsePreKeyWire ev.input = some p ∧
      p.message = body ∧
      DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p ∧
      p.identityKey.take 33 = ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp
          (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA)))

private theorem signalMsgWrapSpecKg_runWrapped {interp : ExternInterpretation} {ks : KeygenSetup}
    {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {body : HwBytes} {wrapped : Bool} (hcmd : ev.cmd = .recv peer)
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) :
    runWrappedKg ev = wrapped := by
  unfold runWrappedKg
  rw [hcmd]
  rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, _, p, hp, _, _, _⟩
  · simp [hin]
  · cases hin : ev.input with
    | nil => rw [hin] at hp; unfold parsePreKeyWire at hp; cases hp
    | cons tag rest =>
      rw [hin] at hp; unfold parsePreKeyWire at hp
      by_cases ht : tag = wirePrekeyTag
      · subst ht
        simp [wirePrekeyTag, wireWhisperTag]
      · simp [ht] at hp

private theorem signalMsgWrapSpecKg_recvBody {interp : ExternInterpretation} {ks : KeygenSetup}
    {evs₁ : List CliEventKg} {ev : RunEvent} {body : HwBytes} {wrapped : Bool}
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) :
    DY.Libsignal.Composed.Refinement.Keygen.RecvBodyKg ev.input body := by
  rcases hwrap with ⟨_, hin⟩ | ⟨_, _, p, hp, hmsg, _, _⟩
  · rw [hin]; exact Or.inl ⟨rfl, rfl⟩
  · cases hin : ev.input with
    | nil => rw [hin] at hp; unfold parsePreKeyWire at hp; cases hp
    | cons tag rest =>
      rw [hin] at hp
      exact Or.inr ⟨p, hp, hmsg.symm⟩

private theorem ghostWFKeygen_append_decVis_kg {ks : KeygenSetup} {g : Ghost} {vis : List VisEntry}
    {t' ptTerm : DY.Bytes} {layout : DY.Libsignal.Composed.Refinement.VisByteLayout} {rng? : Option Nat}
    (hgwf : GhostWFKeygen ks g vis) (hrng : ∀ rngIdx, rng? = some rngIdx → (g.σ rngIdx 32).length = 32) :
    GhostWFKeygen ks g (vis ++ match rng? with
        | none => [⟨.recv, [t'], layout, none⟩, ⟨.accept, [ptTerm], .single, none⟩]
        | some rngIdx =>
          [⟨.recv, [t'], layout, none⟩, rngEntry (randTerm rngIdx 32), ⟨.accept, [ptTerm], .single, none⟩]) := by
  cases rng? with
  | none =>
    refine ⟨fun e he hkind ts n hne hmem => ?_, hgwf.2.1, fun e he hkind => ?_⟩
    · rcases List.mem_append.mp he with h1 | h2
      · exact hgwf.1 e h1 hkind ts n hne hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> cases hkind
    · rcases List.mem_append.mp he with h1 | h2
      · exact hgwf.2.2 e h1 hkind
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> cases hkind
  | some rngIdx =>
    refine ⟨fun e he hkind ts n hne hmem => ?_, hgwf.2.1, fun e he hkind => ?_⟩
    · rcases List.mem_append.mp he with h1 | h2
      · exact hgwf.1 e h1 hkind ts n hne hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · cases hkind
        · simp only [rngEntry, List.mem_singleton] at hmem
          have hview := congrArg (DY.Bytes.view? (SubF := DY.Random.Random)) hmem
          simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq, DY.Random.Random.mk.injEq] at hview
          rcases hview with ⟨rfl, rfl⟩
          exact hrng ts rfl
        · cases hkind
    · rcases List.mem_append.mp he with h1 | h2
      · exact hgwf.2.2 e h1 hkind
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl <;> cases hkind

private theorem rk_and_recvCk_len_of_stateRel_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {s : CryptoGames.LibsignalSessionApi.Session HwBytes} (hrel : StateRel interp S g st
      (sessionToRecordRec s)) :
    (gamma interp S g st.rk).length = 32 ∧
    (∀ c ∈ st.recv, (gamma interp S g c.chainKey).length = 32) := by
  have hklen : ∀ k : BitVec 256, (keyToBytes32 k).length = 32 := fun k => by
    simp [keyToBytes32]
  have hrk : (gamma interp S g st.rk).length = 32 := by
    have h1 := congrArg DY.Libsignal.Rust.SessionRec.rootKey hrel.2
    simp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
      Symbolic.Swarm.CREF.TR.sessionOf, sessionToRecordRec,
      sessionToSessionRec] at h1
    rw [← h1]
    exact hklen _
  have hck : ∀ c ∈ st.recv, (gamma interp S g c.chainKey).length = 32 := by
    intro c hc
    have h1 := congrArg DY.Libsignal.Rust.SessionRec.receiverChains hrel.2
    simp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
      Symbolic.Swarm.CREF.TR.sessionOf, sessionToRecordRec,
      sessionToSessionRec, List.map_map] at h1
    have hmem : ({
        senderRatchetKey := serializedKey (gamma interp S g c.ratchetKey),
        senderRatchetKeyPrivate := [],
        chainKey := some (c.index.toBitVec, gamma interp S g c.chainKey),
        messageKeys := [] } : DY.Libsignal.Rust.ChainRec) ∈
      st.recv.map (fun c => ({
        senderRatchetKey := serializedKey (gamma interp S g c.ratchetKey),
        senderRatchetKeyPrivate := [],
        chainKey := some (c.index.toBitVec, gamma interp S g c.chainKey),
        messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [← h1] at hmem
    obtain ⟨ch, _, hch⟩ := List.mem_map.mp hmem
    have hck_eq := congrArg DY.Libsignal.Rust.ChainRec.chainKey hch
    dsimp only [Function.comp, receiverChainToChainRec] at hck_eq
    cases hchk : ch.chainKey with
    | none => rw [hchk] at hck_eq; cases hck_eq
    | some ck =>
      rw [hchk] at hck_eq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hck_eq
      rw [← hck_eq.2]
      exact hklen _
  exact ⟨hrk, hck⟩

private theorem modelAccepts_of_decryptOkBranch_kg {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp)
    (hEq : ExternCryptoLawsHold interp) {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {t : CliTurnKg}
    {evs₁ : List CliEventKg} {accepted : List HwBytes} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {vis : List VisEntry} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {body out : HwBytes} {wrapped : Bool}
    {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {s' : SessionState HwBytes} {parsed : SignalMessage} {msgType : MessageType}
    {expected : Option HwBytes} {t₀ : DY.Bytes} (hE : ExplainsKeygen interp kyber1024KeyPair ks kb
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss vis evs₁)
    (hi : StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss t evs₁ accepted)
    (hfit : SendsFitKg evs₁) (hsent : t.sent = sentBodiesKg evs₁) (hbobBk : (t.records ks ks.bob = none →
        activeBobBaseKeyKg ks evs₁ = none) ∧
      (∀ rr : DY.Libsignal.Rust.RecordRec, t.records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks evs₁ = some rr.current.aliceBaseKey))
    (hcmd : ev.cmd = .recv peer) (hex : ev.exit = some (0, out)) (hcoins : ev.coins.length = 32)
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) (hHon : PqFromHonestKg t.sent body)
    (hrec_old : t.records ks ev.party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType (bytesToKey32 ev.coins) s_old.state = (.ok out, s'))
    (ht₀ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss) body)
    (hNotCol : ¬ RecvCollisionOnKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss) vis
      (honestSaltsOfKeygen ks ss) t₀)
    (hNotResel : ¬ ReselectCollisionOnKeygen interp ks
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss) vis
      (honestSaltsOfKeygen ks ss) t₀) :
    ∃ t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
        (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
        (runTraceN ks ss) body,
      DY.Libsignal.Composed.Refinement.Keygen.ModelAcceptsTermAfterAttackerSendsKg interp
        kyber1024KeyPair ks kb (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp)
        g ss evs₁ ev t' := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr := runTraceN ks ss
  let salts := honestSaltsOfKeygen ks ss
  have hreach : tr.Reachable reachability := runSteps_reachable_kg ss hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1
  have hnc := noCorruptReg_of_matchesEventsAtKeygen hE.2.2.2.2
  have hHon_evs : PqFromHonestKg (sentBodiesKg evs₁) body := hsent ▸ hHon
  obtain ⟨hp_ab, rr, st₀, stateIdx, hrr_or, hst₀_get, hcurr₀, hrel_rr, hsk_inv₀, hks₀, hnodup₀⟩ :=
    hi.recInv ev.party _ hrec_old
  obtain ⟨hrel₀, hrc_eq_rr⟩ := Symbolic.Proofs.DyWP.StepWP.recInv_extract_stateRel
    (hrr_or.imp Eq.symm fun ⟨r, h, hr⟩ => ⟨r, h.symm, hr⟩) hrel_rr
  obtain ⟨hrk_len₀, hck_len₀⟩ := rk_and_recvCk_len_of_stateRel_kg hrel₀
  have hst₀_at : TRStateStoredAt ev.party st₀ stateIdx tr := at?_eq_some_of_getLocalState_some hst₀_get
  have hst₀_avail : st₀ ∈ availableStatesKeygen ks tr := mem_availableStatesKeygen_of_trStateStoredAt ks ss hst₀_at
  have hrk_recv_len₀ : ∀ c ∈ st₀.recv, (gamma interp S g c.ratchetKey).length = 32 := hi.chist.1 st₀ hst₀_avail
  have hnodup_st₀ : (st₀.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup :=
    List.Nodup.of_map (fun c => gamma interp S g c) (by dsimp only [S]; rw [List.map_map]; exact hi.chist.2.2.2 st₀ hst₀_avail)
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht₀.2.2.1
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr, hDec, _, hBranch⟩ :=
    tryDecryptFromRecord_realPEParams_branch hmatch hdec
  have hver_s : s_old.state.sessionVersion = 4#32 :=
    (stateRel_sessionToRecordRec_extract_TR interp S g st₀ s_old hrel₀).1
  have hver₀ : msg₀.version = messageVersion := by
    have h1 := ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.2.2.2
    have h2 : s_old.state.version.toNat = 4 := by
      simp [CryptoGames.LibsignalSession.SessionState.version, hver_s]
    have h3 : msg₀.version.toNat = 4 := by omega
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [messageVersion] using h3))
  have hctr₀ : msg₀.counter = UInt32.ofBitVec parsed.counter := by
    have h1 := ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.2.2.1
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h1))
  have hassemble : ∀ (g₁ : Ghost) (t' ptTerm pqSalt : DY.Bytes)
      (m : DY.Libsignal.Composed.Refinement.Step) (msgIdx : Nat) (rng? : Option Nat),
      g₁.addr = g.addr →
      (∀ ts n, ts < tr.length → g₁.σ ts n = g.σ ts n) →
      t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g₁ tr body →
      t'.AttackerKnows tr →
      pqSalt.AttackerKnows tr →
      gamma interp S g₁ t' = body →
      gamma interp S g₁ ptTerm = out →
      m.cls = .party →
      m.party? = some ev.party →
      FitsCmdKg m ev.cmd →
      DY.Libsignal.Composed.Refinement.Keygen.MatchesSetupPeerKg ks m →
      m.decryptMsgIdx? = some msgIdx →
      m.PreCond (runSteps ([t', pqSalt].map .network) tr) →
      m.LocalOk (runSteps ([t', pqSalt].map .network) tr) →
      m.stateLoad? = some (ev.party, stateIdx, true) →
      m.ok (runSteps ([t', pqSalt].map .network) tr) = true →
      (runSteps ([t', pqSalt].map .network) tr).getMessageSentAt msgIdx = some t' →
      (∀ rngIdx, rng? = some rngIdx → g₁.σ rngIdx 32 = ev.coins) →
      stepView m (runSteps ([t', pqSalt].map .network) tr) wrapped = (match rng? with
         | none =>
           [⟨.recv, [t'], if wrapped then .preKeyInner (sessionBaseKeys
              (runSteps ([t', pqSalt].map .network) tr) stateIdx) else .whisper, none⟩,
            ⟨.accept, [ptTerm], .single, none⟩]
         | some rngIdx =>
           [⟨.recv, [t'], if wrapped then .preKeyInner (sessionBaseKeys
              (runSteps ([t', pqSalt].map .network) tr) stateIdx) else .whisper, none⟩,
            rngEntry (randTerm rngIdx 32),
            ⟨.accept, [ptTerm], .single, none⟩]) →
      ∃ t_ret ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr body,
        DY.Libsignal.Composed.Refinement.Keygen.ModelAcceptsTermAfterAttackerSendsKg interp
          kyber1024KeyPair ks kb S g ss evs₁ ev t_ret := by
    intro g₁ t' ptTerm pqSalt m msgIdx rng? haddr₁ hσ₁ ht'_rep₁ ht'_kn hpqSalt_kn ht'_gam₁ hpt_gam₁
      hcls hpty hfits hmpeer hdmsg hpre hloc hload hok hmsg_at hrng_eq hview
    have hσ₁'' : ∀ ts, ts < tr.length → g₁.σ ts = g.σ ts := fun ts hlt => funext fun n => hσ₁ ts n hlt
    have htr_lt_g : TraceEntriesLt interp S g tr.length tr :=
      traceEntriesLt_of_reachable interp S g tr.length hreach (Nat.le_refl _)
    have ht'_rep_g : t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr body :=
      (recvRepresentationsOnKg_of_agree_stampsLt_kg haddr₁ hσ₁'' (DY.Trace.le_refl _) htr_lt_g).mp ht'_rep₁
    have hE₁ := explainsKeygen_of_agree_stampsLt_kg hE (Nat.le_refl _) haddr₁ hσ₁''
    let ext : List DY.Bytes := [t', pqSalt]
    let pre : List DY.Libsignal.Composed.Refinement.Step := ext.map .network
    let tr_ext := runSteps pre tr
    have hpre_inv : ∀ x ∈ pre, x.cls = .invisible := fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl
    have hpre_wf : StepsWF pre tr :=
      stepsWF_map_network_kg ext tr (fun x hx => by
        simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    have hmwf_ext : ModelRunWFN ks (ss ++ pre) :=
      Symbolic.Proofs.Keygen.SlotEnv.modelRunWFN_append_noLoad hE₁.2.2.2.1 hpre_wf
        (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl)
    have hmwf' : ModelRunWFN ks (ss ++ pre ++ [m]) := by
      refine modelRunWFN_snoc_stateLoad_of_current_kg (st := st₀) hmwf_ext ?_ ?_ hload ?_ ?_
      · dsimp only [runTraceN, pre, ext]
        rw [runSteps_append_rw]; exact hpre
      · dsimp only [runTraceN, pre, ext]
        rw [runSteps_append_rw]; exact hloc
      · dsimp only [runTraceN, pre, ext]
        rw [runSteps_append_rw, getLocalState_append_networks_kg]; exact hst₀_get
      · dsimp only [runTraceN, pre, ext]
        rw [runSteps_append_rw]; exact isCurrentSnapshot_append_networks_kg tr ext stateIdx hcurr₀
    let inp : VisEntry :=
      ⟨.recv, [t'], if wrapped then .preKeyInner (sessionBaseKeys tr_ext stateIdx) else .whisper, none⟩
    let drs : List VisEntry := match rng? with
      | none => []
      | some rngIdx => [rngEntry (randTerm rngIdx 32)]
    let outs : List VisEntry := [⟨.accept, [ptTerm], .single, none⟩]
    let v : List VisEntry := inp :: (drs ++ outs)
    have hv_eq : stepView m tr_ext (runWrappedKg ev) = v := by
      rw [signalMsgWrapSpecKg_runWrapped hcmd hwrap, hview]
      cases rng? <;> rfl
    have hgwf' : GhostWFKeygen ks g₁ (vis ++ v) := by
      dsimp only [v, inp, drs, outs]
      cases rng? with
      | none =>
        exact ghostWFKeygen_append_decVis_kg (t' := t') (ptTerm := ptTerm)
          (layout := if wrapped then .preKeyInner (sessionBaseKeys tr_ext stateIdx) else .whisper)
          (rng? := none) hE₁.2.2.1 (fun _ h => by cases h)
      | some rngIdx =>
        exact ghostWFKeygen_append_decVis_kg (t' := t') (ptTerm := ptTerm)
          (layout := if wrapped then .preKeyInner (sessionBaseKeys tr_ext stateIdx) else .whisper)
          (rng? := some rngIdx) hE₁.2.2.1 (fun r hr => by injection hr with hr'; subst hr'; rw [hrng_eq rngIdx rfl]; exact hcoins)
    have hinp_bm : BytesMatchEntryKeygen interp kyber1024KeyPair ks S g₁
        (DY.Libsignal.Composed.Refinement.Keygen.inputKindKg ev) ev.input inp := by
      unfold BytesMatchEntryKeygen DY.Libsignal.Composed.Refinement.Keygen.inputKindKg
      rw [hcmd]
      rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, hbob, p, hp, hmsg, hact, hik⟩
      · exact ⟨rfl, ⟨t', rfl, by rw [hin, ht'_gam₁]⟩⟩
      · refine ⟨rfl, ⟨t', p, rfl, hp, hact.2, hik, ?_, hmsg.trans ht'_gam₁.symm⟩⟩
        rw [sessionBaseKeys_append_networks_kg]
        have hrecB : t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending s_old)) := hbob ▸ hrec_old
        obtain ⟨ek, hek_mem, hek_eq⟩ := hi.bobBaseKey _ hrecB stateIdx st₀ (hbob ▸ hst₀_get) hcurr₀
        have habk := hbobBk.2 _ hrecB
        rw [habk] at hact
        injection hact.1 with habk_eq
        have hek_st : StampsLt interp S g tr.length ek :=
          bobDoneBaseKeysKg_stampsLt_kg (DY.Trace.le_refl _) htr_lt_g
            (mem_bobDoneBaseKeysKg_of_sessionBaseKeys_kg hek_mem)
        refine ⟨ek, hek_mem, ?_⟩
        rw [gamma_eq_of_stampsLt_agree_kg interp S g g₁ tr.length haddr₁ hσ₁'' ek hek_st, ← hek_eq, habk_eq]
    have hdraws : DrawsMatchKeygen interp kyber1024KeyPair ks S g₁ drs ev.coins := by
      cases rng? with
      | none =>
        change DrawsMatchKeygen interp kyber1024KeyPair ks S g₁ [] ev.coins
        exact ⟨[], (fun _ h => by cases h), List.nil_prefix, List.Forall₂.nil⟩
      | some rngIdx =>
        change DrawsMatchKeygen interp kyber1024KeyPair ks S g₁ [rngEntry (randTerm rngIdx 32)] ev.coins
        refine ⟨[ev.coins], fun x hx => ?_, by simp, List.Forall₂.cons ?_ List.Forall₂.nil⟩
        · rcases List.mem_singleton.mp hx with rfl
          intro hnil; rw [hnil] at hcoins; cases hcoins
        · refine ⟨rfl, ?_⟩
          simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos interp S g₁ rngIdx 32 (by omega), hrng_eq rngIdx rfl]
    have houts : OutputsMatchKeygen interp kyber1024KeyPair ks S g₁ ev outs (finalInitIdsKg evs₁) := by
      unfold OutputsMatchKeygen
      rw [hex, hcmd]
      exact ⟨⟨.accept, [ptTerm], .single, none⟩, rfl, ⟨rfl, by simp [hpt_gam₁]⟩⟩
    have hreads : ReadsFaithfullyKeygen interp ks S g₁ tr_ext inp ev.input := by
      have ht'_ext : t' ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g₁ tr_ext body :=
        ⟨DY.Bytes.AttackerKnows_le _ _ _ (runSteps_map_network_le_kg tr ext) ht'_rep₁.1, ht'_rep₁.2⟩
      unfold ReadsFaithfullyKeygen
      rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, _, p, hp, hmsg, _, _⟩
      · simpa only [inp, hin, Bool.false_eq_true, ↓reduceIte] using ht'_ext
      · dsimp only [inp, ↓reduceIte]
        intro p' hp'
        rw [hp] at hp'; injection hp' with hp''; subst hp''; rw [hmsg]; exact ht'_ext
    have hpath : DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg interp ks S g₁ tr_ext
        (activeBobBaseKeyKg ks evs₁) m ev.input := by
      intro p' hp'
      rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, hbob, p, hp, _, hact, _⟩
      · rw [hin, parsePreKeyWire_whisper_none_kg] at hp'; cases hp'
      · rw [hp] at hp'; injection hp' with hp''; subst hp''
        have hknown : ∃ ek ∈ bobDoneBaseKeysKg tr_ext, ecKey (gamma interp S g₁ ek) = p.baseKey.take 33 := by
          rw [bobDoneBaseKeysKg_append_networks_kg]
          have hrecB : t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending s_old)) := hbob ▸ hrec_old
          obtain ⟨ek, hek_mem, hek_eq⟩ := hi.bobBaseKey _ hrecB stateIdx st₀ (hbob ▸ hst₀_get) hcurr₀
          have habk := hbobBk.2 _ hrecB
          rw [habk] at hact; injection hact.1 with habk_eq
          have hek_bd := mem_bobDoneBaseKeysKg_of_sessionBaseKeys_kg hek_mem
          have hek_st := bobDoneBaseKeysKg_stampsLt_kg (DY.Trace.le_refl _) htr_lt_g hek_bd
          exact ⟨ek, hek_bd, by rw [gamma_eq_of_stampsLt_agree_kg interp S g g₁ tr.length haddr₁ hσ₁'' ek hek_st, ← hek_eq, habk_eq]⟩
        cases m <;> first | exact ⟨hact, hknown⟩ | trivial
    have hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kyber1024KeyPair ks S g₁ tr_ext m ev v
        (finalInitIdsKg evs₁)
        (activeBobBaseKeyKg ks evs₁) :=
      ⟨hcls, hpty, hfits, hmpeer, hok, ⟨out, hex⟩, hv_eq.symm, inp, drs, outs, rfl,
        hinp_bm, hdraws, houts, hreads, hpath⟩
    have hM' : MatchesEventsKeygen interp kyber1024KeyPair ks S g₁
        (setupTraceN ks) (ss ++ pre ++ [m]) (evs₁ ++ [.run ev]) (vis ++ v) := by
      have h := Symbolic.Proofs.Keygen.SlotEnv.matchesEventsAtKeygen_snoc_run1 hpre_inv hE₁.2.2.2.2
        (by simpa only [finalInitIdsKg, activeBobBaseKeyKg, tr_ext, tr, runTraceN] using hrm)
      simpa only [List.append_assoc] using h
    have hE' : ExplainsKeygen interp kyber1024KeyPair ks kb S g₁ (ss ++ pre ++ [m]) (vis ++ v) (evs₁ ++ [.run ev]) :=
      ⟨hE₁.1, hE₁.2.1, hgwf', hmwf', hM'⟩
    refine ⟨t', ht'_rep_g, ext, m, msgIdx, g₁, vis ++ v, ?_, hdmsg, haddr₁, fun i hi => ?_, ?_, hE'⟩
    · intro x hx
      simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · funext n; exact hσ₁ i n hi
    · rw [runTraceN, runSteps_append_rw]
      exact hmsg_at
  cases hBranch with
  | skipped ck hFind hLt hTake hMac =>
    obtain ⟨ci, ch, idx_mk, _, hch, hsrk, _, _, hmk_ctr, hmk_mem, _, _⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
    let c_k := receiverChainToChainRec ch
    have hc_k_mem : c_k ∈ rr.current.receiverChains := by
      rw [hrc_eq_rr]; exact List.mem_map_of_mem (List.mem_of_getElem? hch)
    have hmk_pair : (parsed.counter, mkGen.seed) ∈ c_k.messageKeys := by
      have h : (mkGen.counter, mkGen.seed) ∈ c_k.messageKeys :=
        List.mem_map_of_mem (f := fun mk : MessageKeyGenerator => (mk.counter, mk.seed)) hmk_mem
      rwa [hmk_ctr] at h
    obtain ⟨pk, rIdx, srcIdx, skIdx, mkSeed, hlog, hsu_b, _, hseed_eq, hpk_ser, hfind_pk⟩ :=
      hsk_inv₀ c_k hc_k_mem (parsed.counter, mkGen.seed) hmk_pair
    have hunused : skippedKeyUsedB tr skIdx = false := by simpa using hsu_b
    have hlog_at : (tr.at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
        some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo ev.party)
          pk (UInt32.ofBitVec parsed.counter) mkSeed rIdx srcIdx⟩ := by
      simpa only [DY.Trace.EventLoggedAt_eq_1] using hlog
    have hγ_pk : gamma interp S g pk = gamma interp S g msg₀.ratchetKey := by
      have hsrk_k : c_k.senderRatchetKey = parsed.senderRatchetKey.serialize :=
        congrArg PublicKey.serialize hsrk
      have hser_eq : ecKey (gamma interp S g pk) = parsed.senderRatchetKey.serialize := hpk_ser.symm.trans hsrk_k
      have h1 : gamma interp S g pk = parsed.senderRatchetKey.bytes.toList := by
        unfold ecKey PublicKey.serialize at hser_eq
        injection hser_eq
      exact h1.trans ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1.symm
    have hpk_stored : pk ∈ storedRatchetKeysKeygen ks tr msg₀ := by
      unfold storedRatchetKeysKeygen
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨skIdx, List.mem_range.mpr ?_, ?_⟩)
      · exact Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hlog_at
      · have hget : tr.getEventAt TREvent skIdx =
            some (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo ev.party)
              pk msg₀.counter mkSeed rIdx srcIdx) := by
          rw [DY.Trace.getEventAt_eq_1, hctr₀, hlog_at]
        rw [hget]
        have hany : ((availableStatesKeygen ks tr).any fun st =>
            (findRecvChain st.toDRState.recv pk).isSome) = true :=
          List.any_eq_true.mpr ⟨st₀, hst₀_avail, hfind_pk⟩
        simp [hany]
    have hpk_ak : pk.AttackerKnows tr :=
      Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.pk_attackerKnows_of_skippedKeyStored hreach hlog
    obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hres₁, hNotCol₁⟩ :=
      reselect_noCol_kg hTryFrom ht₀ hparse₀ hNotCol hNotResel hpk_stored hγ_pk hpk_ak
    have hver₁ : msg₁.version = messageVersion := hres₁.2.1.trans hver₀
    have hctr₁ : msg₁.counter = UInt32.ofBitVec parsed.counter := hres₁.2.2.1.trans hctr₀
    have hrk₁ : msg₁.ratchetKey = pk := hres₁.1
    obtain ⟨ctx, hctx_mem, hctx_peer, hctx_my, hctx_own, hctx_seed⟩ :=
      whisperTrialsKeygen_mem_of_skippedKeyStored interp ks S g tr hver₁ hst₀_avail hfind_pk
        (hctr₁ ▸ hlog) (by rw [hrk₁])
    let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg₁.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
    have hk_own_mem : k_own ∈ ctx.ownSalts := by
      rw [hctx_own]
      exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
    obtain ⟨hspqr_pre, hMacBytes, hDecOk⟩ :=
      gamma_mac_and_dec_of_branch_kg hmatch hrel₀ hks₀ hRem hTryFrom ht₁_rep hparse₁ hseed_eq.symm hSpqr hMac hDec
    have hseed_kdf := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.exists_kdfCk_of_skippedKeyStored hreach hlog
    have hspine := spineRkK_of_skippedKeyStored_runTraceN hnc hreach hlog
    have hgood := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.good_of_skippedKeyStored hreach hlog
    obtain ⟨t', msg', ptTerm, pqSalt, spqr', key, spqrMsgIdx,
        ht'_rep, ht'_kn, hpqSalt_kn, ht'_gam, hparse', hver', hrk', hctr',
        hspqr_step, _, hmac', hdec', hpt_gam⟩ :=
      decryptWitness_of_g1_kg hmatch hEq hE.2.2.1 hE.2.2.2.1.2.2.1 hE.2.2.2.2 hfit hreach hHon_evs
        hTryFrom ht₁_rep hparse₁ hver₁ hNotCol₁ hst₀_get hctx_mem hctx_peer hctx_my hctx_seed
        hk_own_mem hseed_kdf hspine hgood hMacBytes hDecOk hspqr_pre hSpqr
    let m : DY.Libsignal.Composed.Refinement.Step :=
      .messageDecryptSkipped ev.party stateIdx tr.length skIdx (tr.length + 1) spqrMsgIdx
    let tr_ext := runSteps ([t', pqSalt].map .network) tr
    have hst_ext : ((getLocalState ev.party stateIdx : Traceful TRState).run tr_ext).1 = some st₀ := by
      rw [getLocalState_append_networks_kg]; exact hst₀_get
    have hmsg_ext := (getMessageSentAt_two_networks_kg tr t' pqSalt).1
    have hsk_ext : (tr_ext.at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
        some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo ev.party)
          msg'.ratchetKey msg'.counter mkSeed rIdx srcIdx⟩ := by
      rw [at?_non_net_runSteps_map_network_kg (E := Symbolic.Swarm.CREF.TR.RecvDec.TREntry) (fun _ => rfl) _ tr skIdx,
        hrk', hrk₁, hctr', hctr₁]; exact hlog_at
    have hunused_ext : skippedKeyUsedB tr_ext skIdx = false := by
      rw [skippedKeyUsedB_append_networks_kg]; exact hunused
    have hpq_ext := at?_append_key_of_two_networks_kg tr t' pqSalt key
    have hfind_ext : (findRecvChain st₀.toDRState.recv msg'.ratchetKey).isSome = true := by
      rw [hrk', hrk₁]; exact hfind_pk
    have hok := (step_decryptSkipped_ok_and_next_kg hst_ext hmsg_ext hparse' (hver'.trans hver₁)
      hsk_ext hunused_ext hspqr_step hpq_ext hmac' hdec' hfind_ext).1
    have hview := stepView_decryptSkipped_kg (wrapped := wrapped) hst_ext hmsg_ext hparse'
      (hver'.trans hver₁) hsk_ext hunused_ext hspqr_step hpq_ext hmac' hdec' hfind_ext
    have hm_pre : m.PreCond tr_ext :=
      stepIn_preCond_of DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        (ev.party, stateIdx, tr.length, skIdx, tr.length + 1, spqrMsgIdx) tr_ext
        (isCurrentSnapshot_append_networks_kg tr [t', pqSalt] stateIdx hcurr₀)
    exact hassemble g t' ptTerm pqSalt m tr.length none rfl (fun _ _ _ => rfl) ht'_rep ht'_kn hpqSalt_kn
      ht'_gam hpt_gam rfl rfl (by simp [m, hcmd, FitsCmdKg])
      trivial rfl hm_pre trivial rfl hok hmsg_ext (fun _ h => by cases h) hview
  | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    have hF : (cryptoOf' (interpOfParams interp realPEParams)).F = sha256CompressFunction interp := by
      rw [cryptoOf'_interpOfParams_kg interp realPEParams]; rfl
    rw [hF] at hAdv hNext hMkGen
    obtain ⟨ci, ch, c, mks', mkSeed, c', _, hc_at, hfind_c, _, htheir_c, _, _, hcons_c, hseed_eq, _, _, _, _, _, _⟩ :=
      stateRel_and_consumeMessageKey_of_existing_tr
        interp S g hrel₀ hnodup_st₀ hck_len₀ (spqr' := st₀.spqr) rfl hFind hNotLt hJump hAdv hNext hSet
    have hc_mem : c ∈ st₀.recv := List.mem_of_getElem? hc_at
    have hγ_rk : gamma interp S g c.ratchetKey = gamma interp S g msg₀.ratchetKey := by
      have h1 : parsed.senderRatchetKey.bytes.toList = gamma interp S g c.ratchetKey := by
        rw [htheir_c]
        exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ (hrk_recv_len₀ c hc_mem)
      exact h1.symm.trans ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1.symm
    have hrk_stored : c.ratchetKey ∈ storedRatchetKeysKeygen ks tr msg₀ := by
      unfold storedRatchetKeysKeygen
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨st₀, hst₀_avail, List.mem_map_of_mem hc_mem⟩)
    have hrk_ak : c.ratchetKey.AttackerKnows tr :=
      recvRk_attackerKnows_of_reachable hreach stateIdx ⟨⟨ev.party, st₀⟩⟩ hst₀_at c hc_mem
    obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hres₁, hNotCol₁⟩ :=
      reselect_noCol_kg hTryFrom ht₀ hparse₀ hNotCol hNotResel hrk_stored hγ_rk hrk_ak
    have hver₁ : msg₁.version = messageVersion := hres₁.2.1.trans hver₀
    have hctr₁ : msg₁.counter = UInt32.ofBitVec parsed.counter := hres₁.2.2.1.trans hctr₀
    have hrk₁ : msg₁.ratchetKey = c.ratchetKey := hres₁.1
    have hrecvSeed : recvSeed st₀ msg₁ = some mkSeed := by
      unfold recvSeed
      simp only [hver₁, ↓reduceIte]
      unfold recvChainFor
      rw [hrk₁, hfind_c]; dsimp only
      rw [hctr₁, hcons_c]; rfl
    obtain ⟨ctx, hctx_mem, hctx_peer, hctx_my, hctx_own, hctx_seed⟩ :=
      whisperTrialsKeygen_mem_of_recvSeed interp ks S g tr hst₀_avail hrecvSeed
    let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg₁.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
    have hk_own_mem : k_own ∈ ctx.ownSalts := by
      rw [hctx_own]
      exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
    have hseed_mk : mkGen.seed = gamma interp S g mkSeed := by rw [hMkGen]; exact hseed_eq
    obtain ⟨hspqr_pre, hMacBytes, hDecOk⟩ :=
      gamma_mac_and_dec_of_branch_kg hmatch hrel₀ hks₀ hRem hTryFrom ht₁_rep hparse₁ hseed_mk hSpqr hMac hDec
    have hseed_kdf : ∃ ck₁ : DY.Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01) :=
      ⟨_, (Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcons_c).1⟩
    have hmsg₁_rk_ak : msg₁.ratchetKey.AttackerKnows tr := hrk₁.symm ▸ hrk_ak
    have hspine := spineRkK_recvSeed_runTraceN hnc hst₀_avail hmsg₁_rk_ak hrecvSeed
    have hgood := Symbolic.Swarm.CREF.TR.G1.Spine.good_of_recvSeed
      (Symbolic.Swarm.CREF.TR.G1.Spine.recvLinkStored_of_reachable hreach) hst₀_at hrecvSeed
    obtain ⟨t', msg', ptTerm, pqSalt, spqr', key, spqrMsgIdx,
        ht'_rep, ht'_kn, hpqSalt_kn, ht'_gam, hparse', hver', hrk', hctr',
        hspqr_step, _, hmac', hdec', hpt_gam⟩ :=
      decryptWitness_of_g1_kg hmatch hEq hE.2.2.1 hE.2.2.2.1.2.2.1 hE.2.2.2.2 hfit hreach hHon_evs
        hTryFrom ht₁_rep hparse₁ hver₁ hNotCol₁ hst₀_get hctx_mem hctx_peer hctx_my hctx_seed
        hk_own_mem hseed_kdf hspine hgood hMacBytes hDecOk hspqr_pre hSpqr
    let m : DY.Libsignal.Composed.Refinement.Step :=
      .messageDecrypt ev.party stateIdx tr.length (tr.length + 1) spqrMsgIdx
    let tr_ext := runSteps ([t', pqSalt].map .network) tr
    have hst_ext : ((getLocalState ev.party stateIdx : Traceful TRState).run tr_ext).1 = some st₀ := by
      rw [getLocalState_append_networks_kg]; exact hst₀_get
    have hmsg_ext := (getMessageSentAt_two_networks_kg tr t' pqSalt).1
    have hfind_ext : findRecvChain st₀.recv msg'.ratchetKey = some c := by
      rw [hrk', hrk₁]; exact hfind_c
    have hcons_ext : consumeMessageKey c msg'.counter = some (mkSeed, c') := by
      rw [hctr', hctr₁]; exact hcons_c
    have hpq_ext := at?_append_key_of_two_networks_kg tr t' pqSalt key
    have hok := (step_decrypt_noRatchet_ok_and_next_kg hst_ext hmsg_ext hparse' (hver'.trans hver₁)
      hfind_ext hcons_ext hspqr_step hpq_ext hmac' hdec').1
    have hview := stepView_decrypt_noRatchet_kg (wrapped := wrapped) hst_ext hmsg_ext hparse'
      (hver'.trans hver₁) hfind_ext hcons_ext hspqr_step hpq_ext hmac' hdec'
    have hm_pre : m.PreCond tr_ext :=
      stepIn_preCond_of DY.Libsignal.TripleRatchet.messageDecrypt.reachability
        (ev.party, stateIdx, tr.length, tr.length + 1, spqrMsgIdx) tr_ext
        (isCurrentSnapshot_append_networks_kg tr [t', pqSalt] stateIdx hcurr₀)
    exact hassemble g t' ptTerm pqSalt m tr.length none rfl (fun _ _ _ => rfl) ht'_rep ht'_kn hpqSalt_kn
      ht'_gam hpt_gam rfl rfl (by simp [m, hcmd, FitsCmdKg])
      trivial rfl hm_pre trivial rfl hok hmsg_ext (fun _ h => by cases h) hview
  | ratchet ck_r ck_adv ck_next r1 r_adv hFindNone hStep hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    let rngIdx : Nat := tr.length + 2
    let g₁ : Ghost := { g with σ := fun ts n => if ts = rngIdx ∧ n = 32 then ev.coins else g.σ ts n }
    have haddr₁ : g₁.addr = g.addr := rfl
    have hσ₁ : ∀ ts n, ts < tr.length → g₁.σ ts n = g.σ ts n := fun ts n hlt => by
      dsimp only [g₁]; rw [ite_eq_right]; intro h; omega
    have hσ₁'' : ∀ ts, ts < tr.length → g₁.σ ts = g.σ ts := fun ts hlt => funext fun n => hσ₁ ts n hlt
    have hrng₁ : g₁.σ rngIdx 32 = ev.coins := by simp [g₁]
    have hE₁ := explainsKeygen_of_agree_stampsLt_kg hE (Nat.le_refl _) haddr₁ hσ₁''
    have htr_lt : TraceEntriesLt interp S g tr.length tr :=
      traceEntriesLt_of_reachable interp S g tr.length hreach (Nat.le_refl _)
    have hst₀_sl : StateStampsLt interp S g tr.length st₀ := stateStampsLt_availableStatesKeygen_kg htr_lt hst₀_avail
    have hrel₁ : StateRel interp S g₁ st₀ (sessionToRecordRec s_old) :=
      stateRel_of_agree_stampsLt_kg haddr₁.symm (fun ts n hlt => (hσ₁ ts n hlt).symm) hst₀_sl hrel₀
    have hks₁ : TRKeyShape interp S g₁ st₀ :=
      trKeyShape_of_agree_stampsLt_kg haddr₁.symm (fun ts n hlt => (hσ₁ ts n hlt).symm) hst₀_sl hks₀
    obtain ⟨hrk_len₁, hck_len₁⟩ := rk_and_recvCk_len_of_stateRel_kg hrel₁
    have ht₀_rep₁ : t₀ ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g₁ tr body :=
      (recvRepresentationsOnKg_of_agree_stampsLt_kg haddr₁ hσ₁'' (DY.Trace.le_refl _) htr_lt).mpr ht₀
    have hvis_lt := matchesEventsAtKeygen_visStampsLt_kg hE.2.2.2.2 hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1
      (Nat.le_refl _) htr_lt
    have hsalts_lt := stampsLt_honestSaltsOfKeygen_kg (DY.Trace.le_refl _) htr_lt
    have ht₀_lt := Symbolic.Swarm.CREF.TR.FreshSigma.attackerKnows_stampsLt htr_lt.1 ht₀.1
    have hNotCol₁ : ¬ RecvCollisionOnKeygen interp ks S g₁ tr vis salts t₀ := by
      rwa [recvCollisionOnKeygen_of_agree_stampsLt_iff_kg haddr₁ hσ₁'' hreach (Nat.le_refl _)
        hvis_lt hsalts_lt ht₀_lt]
    have hpk_gam₁ : gamma interp S g₁ msg₀.ratchetKey = parsed.senderRatchetKey.bytes.toList :=
      ((ht₀_rep₁.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1
    have hpk_len₁ : (gamma interp S g₁ msg₀.ratchetKey).length = 32 := by
      rw [hpk_gam₁]; exact parsed.senderRatchetKey.bytes.2
    have hTheir₁ : parsed.senderRatchetKey = ⟨DY.Libsignal.Composed.Refinement.vec32 (gamma interp S g₁ msg₀.ratchetKey)⟩ :=
      (Proofs.libsignal.RngG.CliPure.R3.publicKey_eq_vec32_of_toList_eq hpk_gam₁.symm).1
    have hCeq := cryptoOf'_interpOfParams_kg interp realPEParams
    have hF : (cryptoOf' (interpOfParams interp realPEParams)).F = sha256CompressFunction interp := by
      rw [hCeq]; rfl
    have hpin : pinCoins (some ev.coins) = bytesToKey32 ev.coins := by
      unfold pinCoins Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf
      dsimp only
      rw [List.take_append_of_le_length (Nat.le_of_eq hcoins.symm), List.take_of_length_le (Nat.le_of_eq hcoins)]
    have hStep' : exec (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep
          (Proofs.libsignal.Hooks2.cryptoOf' interp) parsed.senderRatchetKey
          (pinCoins (some ev.coins)))
        (Proofs.libsignal.RngG.R3.ratchetStateOf s_old.state) = (.ok ck_r, r1) := by
      rw [hpin, ← hCeq]; exact hStep
    have hJump' : (parsed.counter - ck_r.index).toNat ≤ maxForwardJumps := by
      obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hStep
      simpa [hr1_eq, Proofs.libsignal.RngG.R3.ratchetStateOf] using hJump
    rw [hF] at hAdv hNext hMkGen
    obtain ⟨hfind_none, mks', mkSeed, c', hcons_r, hseed_eq, _, _, _, _, _, _, _, _⟩ :=
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.stateRel_and_consumeMessageKey_of_dhRatchetStep_tr
        interp S g₁ hEq (fun _ b => b) (fun _ b => b) hrel₁ hrk_len₁ hks₁.dhs_len hck_len₁
        hTheir₁ hpk_len₁ hrng₁ hcoins (spqr' := st₀.spqr) rfl hFindNone hStep' hNotLt hJump' hAdv hNext hSet
    have hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg₀.ratchetKey = false :=
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.x25519LowOrder_false_of_dhRatchetStep_ok_tr
        interp S g₁ hEq (fun _ b => b) (fun _ b => b) hpk_gam₁.symm hStep'
    have hrecvSeed : recvSeed st₀ msg₀ = some mkSeed := by
      unfold recvSeed
      simp only [hver₀, ↓reduceIte]
      unfold recvChainFor
      rw [hfind_none]; simp only [hlow, Bool.false_eq_true, ↓reduceIte]
      rw [hctr₀]
      exact congrArg (Option.map Prod.fst) hcons_r
    obtain ⟨ctx, hctx_mem, hctx_peer, hctx_my, hctx_own, hctx_seed⟩ :=
      whisperTrialsKeygen_mem_of_recvSeed interp ks S g₁ tr hst₀_avail hrecvSeed
    let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
    have hk_own_mem : k_own ∈ ctx.ownSalts := by
      rw [hctx_own]
      exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
    have hseed_mk : mkGen.seed = gamma interp S g₁ mkSeed := by rw [hMkGen]; exact hseed_eq
    obtain ⟨hspqr_pre, hMacBytes, hDecOk⟩ :=
      gamma_mac_and_dec_of_branch_kg hmatch hrel₁ hks₁ hRem hTryFrom ht₀_rep₁ hparse₀ hseed_mk hSpqr hMac hDec
    have hseed_kdf : ∃ ck₁ : DY.Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01) :=
      ⟨_, (Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcons_r).1⟩
    have hmsg₀_rk_ak : msg₀.ratchetKey.AttackerKnows tr := by
      have hsp := DY.Concat.attacker_knows_split t₀ (t₀.length - DY.Trunc.trunc8Length) tr ht₀.1
      unfold parseTrSignalMsg at hparse₀
      rcases hsplit : DY.Concat.split t₀ (t₀.length - DY.Trunc.trunc8Length) with _ | ⟨w, mac⟩
      · rw [hsplit] at hparse₀; cases hparse₀
      · rw [hsplit] at hsp hparse₀; dsimp only [Bind.bind, Option.bind] at hparse₀
        rcases hwf : DY.TrWire.trWireMsgFields? w with _ | x
        · rw [hwf] at hparse₀; cases hparse₀
        · rw [hwf] at hparse₀; injection hparse₀ with hmsg; subst hmsg
          rw [DY.TrWire.trWireMsg_of_fields? hwf] at hsp
          exact (DY.TrWire.attacker_knows_trWireMsg_args x.version x.senderRatchetKey x.counter
            x.previousCounter x.ciphertext x.pqRatchet x.encodingVariation tr hsp.1).1
    have hspine := spineRkK_recvSeed_runTraceN hnc hst₀_avail hmsg₀_rk_ak hrecvSeed
    have hgood := Symbolic.Swarm.CREF.TR.G1.Spine.good_of_recvSeed
      (Symbolic.Swarm.CREF.TR.G1.Spine.recvLinkStored_of_reachable hreach) hst₀_at hrecvSeed
    obtain ⟨t', msg', ptTerm, pqSalt, spqr', key, spqrMsgIdx,
        ht'_rep₁, ht'_kn, hpqSalt_kn, ht'_gam₁, hparse', hver', hrk', hctr',
        hspqr_step, _, hmac', hdec', hpt_gam₁⟩ :=
      decryptWitness_of_g1_kg hmatch hEq hE₁.2.2.1 hE₁.2.2.2.1.2.2.1 hE₁.2.2.2.2 hfit hreach hHon_evs
        hTryFrom ht₀_rep₁ hparse₀ hver₀ hNotCol₁ hst₀_get hctx_mem hctx_peer hctx_my hctx_seed
        hk_own_mem hseed_kdf hspine hgood hMacBytes hDecOk hspqr_pre hSpqr
    let m : DY.Libsignal.Composed.Refinement.Step :=
      .messageDecrypt ev.party stateIdx tr.length (tr.length + 1) spqrMsgIdx
    let tr_ext := runSteps ([t', pqSalt].map .network) tr
    have htr_ext_len : tr_ext.length = rngIdx := by
      simpa [tr_ext, rngIdx] using runSteps_map_network_length_kg tr [t', pqSalt]
    have hst_ext : ((getLocalState ev.party stateIdx : Traceful TRState).run tr_ext).1 = some st₀ := by
      rw [getLocalState_append_networks_kg]; exact hst₀_get
    have hmsg_ext := (getMessageSentAt_two_networks_kg tr t' pqSalt).1
    have hfind_ext : findRecvChain st₀.recv msg'.ratchetKey = none := by
      rw [hrk']; exact hfind_none
    have hlow_ext : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false := by
      rw [hrk']; exact hlow
    have hcons_ext : consumeMessageKey (trDhRatchetState st₀ msg'.ratchetKey tr_ext.length).2 msg'.counter =
        some (mkSeed, c') := by
      rw [htr_ext_len, hrk', hctr', hctr₀]; exact hcons_r
    have hspqr_ext : DY.Spqr.spqrRecv (trDhRatchetState st₀ msg'.ratchetKey tr_ext.length).1.spqr
        msg'.pqRatchet spqrMsgIdx = some (spqr', key) := hspqr_step
    have hpq_ext := at?_append_rand_key_of_two_networks_kg tr t' pqSalt key
    have hmac_ext : msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey
        (trDhRatchetState st₀ msg'.ratchetKey tr_ext.length).1.peerIk
        (trDhRatchetState st₀ msg'.ratchetKey tr_ext.length).1.myIk msg'.wire := hmac'
    have hok := (step_decrypt_ratchet_ok_and_next_kg hst_ext hmsg_ext hparse' (hver'.trans hver₀)
      hfind_ext hlow_ext hcons_ext hspqr_ext hpq_ext hmac_ext hdec').1
    have hview := stepView_decrypt_ratchet_kg (wrapped := wrapped) hst_ext hmsg_ext hparse'
      (hver'.trans hver₀) hfind_ext hlow_ext hcons_ext hspqr_ext hpq_ext hmac_ext hdec'
    rw [htr_ext_len] at hview
    have hm_pre : m.PreCond tr_ext :=
      stepIn_preCond_of DY.Libsignal.TripleRatchet.messageDecrypt.reachability
        (ev.party, stateIdx, tr.length, tr.length + 1, spqrMsgIdx) tr_ext
        (isCurrentSnapshot_append_networks_kg tr [t', pqSalt] stateIdx hcurr₀)
    exact hassemble g₁ t' ptTerm pqSalt m tr.length (some rngIdx) haddr₁ hσ₁ ht'_rep₁ ht'_kn hpqSalt_kn
      ht'_gam₁ hpt_gam₁ rfl rfl (by simp [m, hcmd, FitsCmdKg])
      trivial rfl hm_pre trivial rfl hok hmsg_ext
      (fun r hr => by injection hr with hr'; subst hr'; exact hrng₁) hview

theorem try_extend_signalMsg_witness_kg {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) (hEq : ExternCryptoLawsHold interp)
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes}
    {ev : RunEvent} {peer : CryptoVerification.SignalSession.Address} {body out : HwBytes} {wrapped : Bool}
    {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {s' : SessionState HwBytes} {parsed : SignalMessage} {msgType : MessageType} {expected : Option HwBytes}
    (hinv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs₁ accepted) (hcmd : ev.cmd = .recv peer)
    (hex : ev.exit = some (0, out)) (hcoins : ev.coins.length = 32)
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) (hHon : PqFromHonestKg t.sent body)
    (hrec_old : t.records ks ev.party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType (bytesToKey32 ev.coins) s_old.state = (.ok out, s')) :
    (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb
        (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss vis (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks
        (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss (evs₁ ++ [.run ev])) ∨
    (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb
        (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss vis evs₁ ∧
      DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp kyber1024KeyPair ks kb
        (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss vis evs₁ ev) := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  by_cases hExt : ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb S g ss vis (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g ss (evs₁ ++ [.run ev])
  · exact Or.inl hExt
  · right
    obtain ⟨g0, ss0, vis0, hE0, hnrc0⟩ := hinv.witness
    refine ⟨g0, ss0, vis0, hE0, ?_⟩
    have hSigOnly : DY.Libsignal.Composed.Refinement.Keygen.SignalMsgAcceptedOnlyViaCollisionKg
        interp kyber1024KeyPair ks kb S g0 ss0 evs₁ ev body := by
      refine ⟨?_, fun g' ss' vis' hE' hnrc' => ?_⟩
      · obtain ⟨t0, _, ht0, _⟩ :=
          recvRepresentationsOnKg_nonempty_of_tryFrom interp S g0 (runTraceN ks ss0) body parsed hTryFrom
        exact ⟨t0, ht0⟩
      · by_cases hAllCol : ∀ t0 ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg
            interp S g' (runTraceN ks ss') body,
            RecvCollisionOnKeygen interp ks S g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') t0 ∨
            ReselectCollisionOnKeygen interp ks S g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') t0
        · exact Or.inl hAllCol
        · right
          have hex_clean : ∃ t0 ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg
              interp S g' (runTraceN ks ss') body,
              ¬ RecvCollisionOnKeygen interp ks S g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') t0 ∧
              ¬ ReselectCollisionOnKeygen interp ks S g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') t0 := by
            by_contra hnone
            apply hAllCol
            intro t0 ht0
            by_contra hnot
            exact hnone ⟨t0, ht0, fun h1 => hnot (Or.inl h1), fun h2 => hnot (Or.inr h2)⟩
          obtain ⟨t0, ht0_rep, hnc0, hnrs0⟩ := hex_clean
          have hi' := hinv.clean g' ss' vis' hE' hnrc'
          refine ⟨modelAccepts_of_decryptOkBranch_kg hmatch hEq hE' hi' hinv.sendsFit hinv.sentMatch
            hinv.bobActiveBk hcmd hex hcoins hwrap hHon hrec_old hTryFrom hdec ht0_rep hnc0 hnrs0, ?_⟩
          intro t_acc ht_acc hacc
          obtain ⟨ext, m, msgIdx, g₁, vis₁, hext_kn, hdmsg, haddr₁, hσ₁, hmsg_at, hE₁⟩ := hacc
          have hrc₁ : ReadCollisionKeygen interp
              kyber1024KeyPair ks S g₁ (ss' ++ ext.map .network ++ [m]) (evs₁ ++ [.run ev]) := by
            by_contra hnrc₁
            exact hExt ⟨g₁, ss' ++ ext.map .network ++ [m], vis₁, hE₁, hnrc₁⟩
          have hσ₁' : ∀ ts n, ts < (runTraceN ks ss').length →
              g₁.σ ts n = g'.σ ts n := fun ts n hlt => congrFun (hσ₁ ts hlt) n
          have hσ₁'' : ∀ ts, ts < (runTraceN ks ss').length →
              g₁.σ ts = g'.σ ts := fun ts hlt => funext fun n => hσ₁' ts n hlt
          have hreach' : (runTraceN ks ss').Reachable reachability :=
            runSteps_reachable_kg ss' hE'.2.2.2.1.2.1 hE'.2.2.2.1.2.2.1
          have hE'₁ := explainsKeygen_of_agree_stampsLt_kg hE' (Nat.le_refl _) haddr₁ hσ₁''
          have hnrc'₁ : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g₁ ss' evs₁ := by
            intro hrc
            exact hnrc' (readCollisionKeygen_of_agree_stampsLt_kg haddr₁ hσ₁'' hE'.2.2.2.1 (Nat.le_refl _) hrc)
          by_contra hnc_acc
          have htr' := traceEntriesLt_of_reachable interp S g' _ hreach' (Nat.le_refl _)
          have hvis_lt' := matchesEventsAtKeygen_visStampsLt_kg hE'.2.2.2.2 hE'.2.2.2.1.2.1 hE'.2.2.2.1.2.2.1
            (Nat.le_refl _) htr'
          have hsalts_lt' := stampsLt_honestSaltsOfKeygen_kg (DY.Trace.le_refl _) htr'
          have ht_lt' := Symbolic.Swarm.CREF.TR.FreshSigma.attackerKnows_stampsLt htr'.1 ht_acc.1
          have hnc_acc₁ : ¬ RecvCollisionOnKeygen interp ks S g₁ (runTraceN ks ss') vis'
              (honestSaltsOfKeygen ks ss') t_acc := by
            rwa [recvCollisionOnKeygen_of_agree_stampsLt_iff_kg haddr₁ hσ₁'' hreach' (Nat.le_refl _)
              hvis_lt' hsalts_lt' ht_lt']
          have hnc_ext : ¬ RecvCollisionOnKeygen interp ks S g₁ (runTraceN ks (ss' ++ ext.map .network)) vis'
              (honestSaltsOfKeygen ks ss') t_acc := by
            rw [runTraceN, runSteps_append_rw]
            exact (recvCollisionOnKeygen_append_networks_iff_kg (tr := runTraceN ks ss') hext_kn).not.mpr hnc_acc₁
          have hm_dec : (∃ p stIdx pqIdx rc, m = .messageDecrypt p stIdx msgIdx pqIdx rc) ∨
              (∃ p stIdx skIdx pqIdx rc, m = .messageDecryptSkipped p stIdx msgIdx skIdx pqIdx rc) := by
            cases m <;> simp [DY.Libsignal.Composed.Refinement.Step.decryptMsgIdx?] at hdmsg
            · subst hdmsg; exact Or.inl ⟨_, _, _, _, rfl⟩
            · subst hdmsg; exact Or.inr ⟨_, _, _, _, _, rfl⟩
          exact not_readCollisionKeygen_snoc_signalMsg_decrypt_kg hE'₁.2.2.2.2 hnrc'₁
            (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl)
            hm_dec
            (fun t ht_at => by
              rw [hmsg_at] at ht_at; injection ht_at with ht_eq; subst ht_eq; exact hnc_ext)
            hrc₁
    unfold DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen
    rw [hcmd]
    refine ⟨⟨out, hex⟩, ?_⟩
    rcases hwrap with ⟨_, hin⟩ | ⟨_, hbob, p, hp, hmsg, hact, hik⟩
    · rw [hin]; exact Or.inl ⟨rfl, hSigOnly⟩
    · cases hin : ev.input with
      | nil => rw [hin] at hp; unfold parsePreKeyWire at hp; cases hp
      | cons tag rest =>
        rw [hin] at hp
        refine Or.inr ⟨p, hp, Or.inl ⟨hact, ?_, hik, hmsg ▸ hSigOnly⟩⟩
        have hi0 := hinv.clean g0 ss0 vis0 hE0 hnrc0
        obtain ⟨_, _, st₀, stateIdx, _, hst₀_get, hcurr₀, _⟩ := hi0.recInv ev.party _ hrec_old
        have hrecB : t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending s_old)) := hbob ▸ hrec_old
        obtain ⟨ek, hek_mem, hek_eq⟩ := hi0.bobBaseKey _ hrecB stateIdx st₀ (hbob ▸ hst₀_get) hcurr₀
        have habk := hinv.bobActiveBk.2 _ hrecB
        rw [habk] at hact; injection hact.1 with habk_eq
        exact ⟨ek, mem_bobDoneBaseKeysKg_of_sessionBaseKeys_kg hek_mem, by rw [← habk_eq, hek_eq]⟩

private theorem whisperTrialsKeygen_mem_of_gamma_chain_kg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) {st₀ : TRState} {msg₀ : TRSignalMsg} {c : RecvChain}
    {seed : DY.Bytes} {c' : RecvChain} (hver₀ : msg₀.version = messageVersion)
    (hst₀ : st₀ ∈ availableStatesKeygen ks tr) (hc : c ∈ st₀.recv)
    (hγ_rk : gamma interp S g c.ratchetKey = gamma interp S g msg₀.ratchetKey)
    (hcons : consumeMessageKey c msg₀.counter = some (seed, c')) :
    ∃ ctx ∈ whisperTrialsKeygen interp ks S g tr msg₀, ctx.peerIk = st₀.peerIk ∧ ctx.myIk = st₀.myIk ∧
      ctx.ownSalts = ownKeysKeygen ks tr st₀ msg₀ ∧
      ctx.seed? = some seed := by
  refine ⟨{ peerIk := st₀.peerIk, myIk := st₀.myIk,
            extra := [c.chainKey, c'.chainKey] ++ DY.Libsignal.TripleRatchet.skippedSeeds c msg₀.counter,
            ownSalts := ownKeysKeygen ks tr st₀ msg₀,
            seed? := some seed }, ?_, rfl, rfl, rfl, rfl⟩
  unfold whisperTrialsKeygen
  simp only [hver₀, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨st₀, hst₀, List.mem_append_left _ (List.mem_map.mpr ⟨c, ?_, ?_⟩)⟩
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hc, decide_eq_true hγ_rk⟩)
  · rw [hcons]

private theorem assumedInjectiveKg_kdfExtract (s i : DY.Bytes) :
    assumedInjectiveKg (DY.KdfExtract.kdfExtract s i) = true := by
  unfold assumedInjectiveKg
  have hv : (DY.KdfExtract.kdfExtract s i).view? DY.KdfExtract.KdfExtract.SubF = some { salt := s, ikm := i } :=
    DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF) { salt := s, ikm := i }
  rw [hv]; simp

private theorem kdfExtract_not_mem_plaintextTermsKg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List DY.Libsignal.Composed.Refinement.Step}
    {evs : List CliEventKg} {vis : List VisEntry} (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g
      initIds bobBk tr ss evs vis)
    (s i : DY.Bytes) :
    DY.KdfExtract.kdfExtract s i ∉ DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg vis := by
  intro hmem
  obtain ⟨ts, sz, heq⟩ := plaintextTermsKg_is_randTerm hM _ hmem
  have hv1 : (DY.KdfExtract.kdfExtract s i).view? DY.KdfExtract.KdfExtract.SubF = some { salt := s, ikm := i } :=
    DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF) { salt := s, ikm := i }
  have hv2 : (randTerm ts sz).view? DY.KdfExtract.KdfExtract.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes)
  rw [heq] at hv1; rw [hv1] at hv2; cases hv2

private theorem self_mem_memo_kdfExtract_kg
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (s i : DY.Bytes) :
    (DY.KdfExtract.kdfExtract s i, (gamma' interp S g (DY.KdfExtract.kdfExtract s i)).shape,
      gamma interp S g (DY.KdfExtract.kdfExtract s i)) ∈
      (gamma' interp S g (DY.KdfExtract.kdfExtract s i)).memo := by
  have hne : gamma interp S g (DY.KdfExtract.kdfExtract s i) ≠ [] := by
    intro hnil
    have hlen : (gamma interp S g (DY.KdfExtract.kdfExtract s i)).length = 32 := by
      rw [gamma_kdfExtract_tr, length_hmacWith]
    rw [hnil] at hlen; cases hlen
  have hpack : DY.KdfExtract.kdfExtract s i = ({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack := rfl
  have hns : notSpqrHeaded (DY.KdfExtract.kdfExtract s i) := by
    rw [hpack]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]; rfl
  have hno : Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded (DY.KdfExtract.kdfExtract s i) := by
    rw [hpack]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [DY.BytesView.view?_pack_eq_none DY.PQKem.Pk.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Signature.Vk.SubF]; rfl
    · rw [DY.BytesView.view?_pack_eq_none DY.Signature.Sign.SubF]; rfl
  exact Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g _ hne hns hno

private theorem memo_mem_computeMac_seed_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt seed peerIk myIk wire : DY.Bytes)
    {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' interp S g seed).memo) :
    e ∈ (gamma' interp S g (computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).macKey peerIk myIk wire)).memo := by
  unfold computeMac DY.Libsignal.TripleRatchet.trMsgKeys
    DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.hkdfBlock2
    DY.Libsignal.TripleRatchet.hkdfBlock1
  exact Symbolic.Swarm.CREF.TR.G1.memo_mem_of_trunc8 interp S g _
    (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_left interp S g _ _
      (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_left interp S g _ _
        (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_right interp S g _ _ he)))

private theorem seed_shape_eq_of_not_recvCollision_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step} {evs : List CliEventKg}
    {vis : List VisEntry} {t : DY.Bytes} {msg : TRSignalMsg} {ctx_c ctx_s : TrialCtxKg}
    {ck_c ck_s k_own pqSalt_s peerIk_s myIk_s : DY.Bytes} (hM : MatchesEventsKeygen interp kemKeyGen ks S g
      (setupTraceN ks) ss evs vis)
    (hparse : parseTrSignalMsg t = some msg) (hncol : ¬ RecvCollisionOnKeygen interp ks S g (runTraceN ks ss) vis
      (honestSaltsOfKeygen ks ss) t)
    (hctx_c : ctx_c ∈ whisperTrialsKeygen interp ks S g (runTraceN ks ss) msg)
    (hseed_c : ctx_c.seed? = some (DY.Libsignal.TripleRatchet.kdfCk ck_c).2) (hk_own : k_own ∈ ctx_c.ownSalts)
    (hmac_c : gamma interp S g (computeMac
        (DY.Libsignal.TripleRatchet.trMsgKeys k_own (DY.Libsignal.TripleRatchet.kdfCk ck_c).2).macKey
        ctx_c.peerIk ctx_c.myIk msg.wire) = gamma interp S g msg.mac)
    (hctx_s : ctx_s ∈ whisperTrialsKeygen interp ks S g (runTraceN ks ss) msg)
    (hseed_s : ctx_s.seed? = some (DY.Libsignal.TripleRatchet.kdfCk ck_s).2) (hmac_s : msg.mac = computeMac
        (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt_s (DY.Libsignal.TripleRatchet.kdfCk ck_s).2).macKey
        peerIk_s myIk_s msg.wire) :
    (gamma' interp S g (DY.Libsignal.TripleRatchet.kdfCk ck_c).2).shape =
      (gamma' interp S g (DY.Libsignal.TripleRatchet.kdfCk ck_s).2).shape := by
  let tr := runTraceN ks ss
  let salts := honestSaltsOfKeygen ks ss
  let seed_c := (DY.Libsignal.TripleRatchet.kdfCk ck_c).2
  let seed_s := (DY.Libsignal.TripleRatchet.kdfCk ck_s).2
  unfold RecvCollisionOnKeygen at hncol
  rw [hparse] at hncol
  dsimp only at hncol
  have hnotMemo : ¬ DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp ks S g
      (fun u => u.AttackerKnows tr) tr vis
      (t :: (whisperTrialsKeygen interp ks S g tr msg).flatMap (trialTermsKg salts msg)) [] :=
    fun h => hncol (Or.inl h)
  have hnotTrunc : ¬ DY.Libsignal.Composed.Refinement.Keygen.TruncatedMacSeedCollisionKg interp S g salts msg
      (whisperTrialsKeygen interp ks S g tr msg) :=
    fun h => hncol (Or.inr (Or.inr h))
  have hγ_eq : gamma interp S g seed_c = gamma interp S g seed_s := by
    by_contra hne
    exact hnotTrunc ⟨ctx_c, hctx_c, seed_c, hseed_c, k_own, hk_own, hmac_c, ctx_s, hctx_s, seed_s, hseed_s, hne,
      Or.inr ⟨peerIk_s, myIk_s, pqSalt_s, msg.wire, hmac_s, rfl⟩⟩
  by_contra hsh_ne
  apply hnotMemo
  have hseed_c_eq : seed_c = DY.KdfExtract.kdfExtract ck_c (litByte 0x01) := rfl
  have hseed_s_eq : seed_s = DY.KdfExtract.kdfExtract ck_s (litByte 0x01) := rfl
  have hx1_mem_c : (seed_c, (gamma' interp S g seed_c).shape, gamma interp S g seed_c) ∈
      (gamma' interp S g (computeMac (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seed_c).macKey
        ctx_c.peerIk ctx_c.myIk msg.wire)).memo :=
    memo_mem_computeMac_seed_kg interp S g DY.Spqr.zeroKey seed_c ctx_c.peerIk ctx_c.myIk msg.wire
      (hseed_c_eq ▸ self_mem_memo_kdfExtract_kg interp S g ck_c (litByte 0x01))
  have hcmac_in_trial : computeMac (DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seed_c).macKey
        ctx_c.peerIk ctx_c.myIk msg.wire ∈
      trialTermsKg salts msg ctx_c := by
    unfold trialTermsKg
    rw [hseed_c]
    have hzk : DY.Spqr.zeroKey ∈ salts := by
      dsimp only [salts]; unfold honestSaltsOfKeygen
      exact List.mem_cons_self
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨DY.Spqr.zeroKey, hzk, ?_⟩)
    dsimp only
    exact List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hx1_new : (seed_c, (gamma' interp S g seed_c).shape, gamma interp S g seed_c) ∈
      (t :: (whisperTrialsKeygen interp ks S g tr msg).flatMap (trialTermsKg salts msg)).flatMap
        (fun u => (gamma' interp S g u).memo) :=
    List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem t (List.mem_flatMap.mpr ⟨ctx_c, hctx_c, hcmac_in_trial⟩), hx1_mem_c⟩
  have hx2_mem_t : (seed_s, (gamma' interp S g seed_s).shape, gamma interp S g seed_s) ∈
      (gamma' interp S g t).memo := by
    rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse, hmac_s]
    exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _
      (memo_mem_computeMac_seed_kg interp S g pqSalt_s seed_s peerIk_s myIk_s msg.wire
        (hseed_s_eq ▸ self_mem_memo_kdfExtract_kg interp S g ck_s (litByte 0x01)))
  have hx2_new : (seed_s, (gamma' interp S g seed_s).shape, gamma interp S g seed_s) ∈
      (t :: (whisperTrialsKeygen interp ks S g tr msg).flatMap (trialTermsKg salts msg)).flatMap
        (fun u => (gamma' interp S g u).memo) :=
    List.mem_flatMap.mpr ⟨t, List.mem_cons_self, hx2_mem_t⟩
  exact ⟨(seed_c, (gamma' interp S g seed_c).shape, gamma interp S g seed_c), hx1_new,
    (seed_s, (gamma' interp S g seed_s).shape, gamma interp S g seed_s), List.mem_append_right _ hx2_new,
    hsh_ne, Or.inl (hseed_c_eq ▸ assumedInjectiveKg_kdfExtract _ _),
    fun hpt => False.elim (kdfExtract_not_mem_plaintextTermsKg hM ck_c (litByte 0x01)
      (hseed_c_eq ▸ by simpa [List.append_nil] using hpt)),
    fun hpt => False.elim (kdfExtract_not_mem_plaintextTermsKg hM ck_s (litByte 0x01)
      (hseed_s_eq ▸ by simpa [List.append_nil] using hpt)),
    hγ_eq⟩

private def SeedAtCounterOfSessionKg (tr : ExecTrace)
    (s : SessionInfo) (n : UInt32) (r : Nat) (seed : DY.Bytes) : Prop :=
  1 ≤ r ∧ ∃ d ikm dh₁ ck₀, Symbolic.Swarm.COMPOSED.CompRatchet.CompSessionAt tr s d ikm dh₁ ∧
    Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1 dh₁ ikm (r - 1) ck₀ ∧
    seed = (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt ck₀ n.toNat)).2

private theorem seedAtCounter_of_skippedKeyStored_kg
    {tr : ExecTrace} (hreach : tr.Reachable DY.Libsignal.Composed.reachability) {s : SessionInfo} {pk seed : DY.Bytes}
    {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hsk : tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx srcIdx) skIdx) :
    SeedAtCounterOfSessionKg tr s n rIdx seed := by
  have hInv := compScheduleInv_reachable hreach
  obtain ⟨hpos, _, d, ikm, dh₁, ck₀, hsess, hroot, hseed⟩ :=
    hInv.eventOK (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx srcIdx) ⟨skIdx, hsk⟩
  exact ⟨hpos, d, ikm, dh₁, ck₀, hsess, hroot, hseed⟩

private theorem seedAtCounter_of_recvChain_kg
    {tr : ExecTrace} (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {p : Participant} {stateIdx : Nat} {st : TRState} {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (hst : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st) (hc : c ∈ st.recv)
    (hcons : consumeMessageKey c n = some (seed, c')) :
    SeedAtCounterOfSessionKg tr (st.sessionInfo p) n c.rIdx seed := by
  have hInv := compScheduleInv_reachable hreach
  have hst_at := at?_eq_some_of_getLocalState_some hst
  obtain ⟨_, _, _, ⟨d, ikm, dh₁, hsess, _, _, hrecv⟩, _⟩ := hInv.stateOK p st stateIdx hst_at
  obtain ⟨_, _, _, _, _, ck₀, hroot, _, hseed, _⟩ :=
    Symbolic.Swarm.COMPOSED.CompRatchet.consumeMessageKey_compSchedule (hrecv c hc) hcons
  exact ⟨(hrecv c hc).1, d, ikm, dh₁, ck₀, hsess, hroot, hseed⟩

private theorem seedAtCounter_of_ratchet_kg
    {tr : ExecTrace} (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {p : Participant} {stateIdx : Nat} {st : TRState} {pk : DY.Bytes} {c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (hst : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st) (hcons : consumeMessageKey
      (trDhRatchetState st pk tr.length).2 n = some (seed, c')) :
    SeedAtCounterOfSessionKg tr (st.sessionInfo p) n (st.rIdx + 2) seed := by
  have hInv := compScheduleInv_reachable hreach
  have hst_at := at?_eq_some_of_getLocalState_some hst
  obtain ⟨hpos, _, _, ⟨d, ikm, dh₁, hsess, hrk, _, _⟩, _⟩ := hInv.stateOK p st stateIdx hst_at
  have hck0 : (trDhRatchetState st pk tr.length).2.chainKey =
      (DY.Libsignal.TripleRatchet.createChain st.rk pk st.dhs).2 := rfl
  have hidx0 : (trDhRatchetState st pk tr.length).2.index = 0 := rfl
  have hroot : Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1 dh₁ ikm (st.rIdx + 2 - 1)
      (DY.Libsignal.TripleRatchet.createChain st.rk pk st.dhs).2 := by
    have hsub : st.rIdx + 2 - 1 = (st.rIdx - 1) + 2 := by omega
    rw [hsub]
    refine ⟨st.rk, pk, st.dhs, ?_, rfl⟩
    have hst_eq : st.rIdx - 1 + 1 = st.rIdx := by omega
    rwa [hst_eq]
  refine ⟨by omega, d, ikm, dh₁, (DY.Libsignal.TripleRatchet.createChain st.rk pk st.dhs).2, hsess, hroot, ?_⟩
  have hseed_eq := ((Symbolic.Swarm.CREF.TR.consumeMessageKey_eq_some_iff_rfb1 _ n seed c').mp hcons).2.2.2.1
  rw [hck0, hidx0] at hseed_eq
  simpa using hseed_eq

private theorem rIdx_eq_of_same_session_seed_shape_kg
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {tr : ExecTrace} {s : SessionInfo} {n : UInt32} {r₁ r₂ : Nat} {seed₁ seed₂ : DY.Bytes}
    (h₁ : SeedAtCounterOfSessionKg tr s n r₁ seed₁) (h₂ : SeedAtCounterOfSessionKg tr s n r₂ seed₂)
    (hsh : (gamma' interp S g seed₁).shape = (gamma' interp S g seed₂).shape) :
    r₁ = r₂ := by
  obtain ⟨hpos₁, d₁, ikm₁, dh₁, ck₁, hs₁, hr₁, hsd₁⟩ := h₁
  obtain ⟨hpos₂, d₂, ikm₂, dh₂, ck₂, hs₂, hr₂, hsd₂⟩ := h₂
  obtain ⟨hikm, hdh⟩ := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.compSessionAt_same_sinfo_eq hs₁ hs₂
  subst hikm; subst hdh
  rw [hsd₁, hsd₂] at hsh
  have hsh_ck := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.shape_chainKeyAt_inj' interp S g n.toNat
    (Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.shape_kdfCk_snd_inj' interp S g hsh)
  have hm := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.compChainRootFrom1_depth_eq_of_shape_eq
    interp S g hr₁ hr₂ hsh_ck
  omega

private theorem receiveMessage_at?_inv_kg {tr : ExecTrace} {idx : Nat} {m : DY.Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some m) :
    (tr.at? idx : Option DY.Network.ExecEntryT) = some ⟨m⟩ := by
  rw [DY.Network.receiveMessage_eq_1, Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    DY.getEntry_eq_1, DY.Traceful.run_mk] at h
  cases hat : (tr.at? idx : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; simp only [DY.Traceful.run_pure, Option.some.injEq] at h
    rcases e with ⟨m'⟩; dsimp only at h; subst h; rfl

private theorem receiveSignalMsg_ok_inv_kg {tr : ExecTrace} {msgIdx : Nat} {msg : TRSignalMsg}
    (hrmsg : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 = some msg) :
    ∃ t, tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧ msg.version = messageVersion := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg at hrmsg
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage (Inv := (· = tr)) msgIdx) tr rfl] at hrmsg
  rcases hnet : ((DY.Network.receiveMessage msgIdx).run tr).1 with _ | t
  · rw [hnet] at hrmsg; cases hrmsg
  · rw [hnet] at hrmsg; dsimp only at hrmsg
    have ht_at : tr.getMessageSentAt msgIdx = some t := by
      rw [DY.Trace.getMessageSentAt_eq_1, receiveMessage_at?_inv_kg hnet]
    rcases hp : parseTrSignalMsg t with _ | msg'
    · rw [hp, DY.Traceful.run_failure] at hrmsg; cases hrmsg
    · rw [hp] at hrmsg; dsimp only at hrmsg
      rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hrmsg
      by_cases hv : msg'.version = messageVersion
      · simp only [_root_.guard, hv, ↓reduceIte, DY.Traceful.run_pure, Option.some.injEq] at hrmsg
        subst hrmsg; exact ⟨t, ht_at, hp, hv⟩
      · simp only [_root_.guard, hv, ↓reduceIte, DY.Traceful.run_failure] at hrmsg; cases hrmsg

private theorem send_recv_verify_ok_inv_kg {α : Type}
    {tr : ExecTrace} {st : TRState} {msg : TRSignalMsg} {key seed : DY.Bytes} {pqIdx : Nat}
    {cont : DY.Bytes → DY.Bytes → Traceful α} (hok : ((do
      let _ ← DY.Network.sendMessage key
      let pqSalt ← DY.Network.receiveMessage pqIdx
      let ptTerm ← DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed
      cont pqSalt ptTerm).run tr).1.isSome = true) :
    ∃ pqSalt ptTerm,
      ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).cipherKey
        (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm := by
  let tr_k := tr.append (⟨key⟩ : DY.Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run_kg key tr
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hsm1, hsm2] at hok; dsimp only at hok
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage (Inv := (· = tr_k)) pqIdx) tr_k rfl] at hok
  rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr_k).1 with _ | pqSalt
  · rw [hpq] at hok; cases hok
  · rw [hpq] at hok; dsimp only at hok
    have hpq_at := receiveMessage_at?_inv_kg hpq
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.verifyMacAndDecrypt (Inv := (· = tr_k)) st msg pqSalt seed) tr_k rfl] at hok
    rcases hvm : ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed).run tr_k).1 with _ | ptTerm
    · rw [hvm] at hok; cases hok
    · unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvm
      rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hvm
      by_cases hm : msg.mac = computeMac
          (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
      · simp only [_root_.guard, hm, ↓reduceIte, DY.Traceful.run_pure, liftM, monadLift, MonadLift.monadLift,
          DY.Traceful.run_mk] at hvm
        exact ⟨pqSalt, ptTerm, hpq_at, hm, hvm⟩
      · simp only [_root_.guard, hm, ↓reduceIte, DY.Traceful.run_failure] at hvm; cases hvm

private theorem decryptSkipped_step_inv_kg
    {tr : ExecTrace} {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (DY.Libsignal.Composed.Refinement.Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr = true) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (seed key pqSalt ptTerm spqr' : DY.Bytes) (rIdx srcIdx : Nat),
      ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧
      parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      (tr.at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
        some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩ ∧
      (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true ∧
      skippedKeyUsedB tr skIdx = false ∧
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).cipherKey
        (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
      (DY.Libsignal.Composed.Refinement.Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr =
        decSkippedTr tr me stateIdx skIdx rIdx srcIdx st msg.ratchetKey seed key pqSalt ptTerm spqr' msg.counter := by
  have hok' : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr).1.isSome = true :=
    (Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr).symm.trans hok
  have hnext_eq : (DY.Libsignal.Composed.Refinement.Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr =
      (DY.Libsignal.Composed.Refinement.Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx false).next tr := by
    unfold DY.Libsignal.Composed.Refinement.Step.next toInput
      DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
    rw [run_bind_pure_val]
    exact stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok'
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, getLocalState_snd] at hok'
  rcases hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst] at hok'; cases hok'
  · rw [hst] at hok'; dsimp only at hok'
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg (Inv := (· = tr)) msgIdx) tr rfl] at hok'
    rcases hrmsg : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 with _ | msg
    · rw [hrmsg] at hok'; cases hok'
    · rw [hrmsg] at hok'; dsimp only at hok'
      obtain ⟨t, ht_sent, hparse, hver⟩ := receiveSignalMsg_ok_inv_kg hrmsg
      rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.getEntry_eq_1, DY.Traceful.run_mk] at hok'
      rcases hsk : (tr.at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) with _ | e
      · rw [hsk] at hok'; cases hok'
      · rcases e with ⟨ev⟩; rw [hsk] at hok'; dsimp only at hok'
        cases ev with
        | SkippedKeyStored s pk n seed rIdx srcIdx =>
          dsimp only at hok'
          by_cases hg : s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
              (findRecvChain st.toDRState.recv pk).isSome = true
          · rcases hg with ⟨rfl, rfl, rfl, hfc⟩
            have hg_snd : ((_root_.guard (st.sessionInfo me = st.sessionInfo me ∧ msg.ratchetKey = msg.ratchetKey ∧
                msg.counter = msg.counter ∧ (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
                Traceful Unit).run tr).2.val = tr := by
              simp only [_root_.guard, hfc, and_self, ↓reduceIte, DY.Traceful.run_pure]
            rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hg_snd] at hok'
            simp only [_root_.guard, hfc, and_self, ↓reduceIte, DY.Traceful.run_pure] at hok'
            have hgt_snd : ((DY.Libsignal.TripleRatchet.guardTrace fun t => !DY.Libsignal.TripleRatchet.skippedKeyUsedB t skIdx).run tr).2.val = tr := by
              unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
            rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hgt_snd] at hok'
            cases hused : skippedKeyUsedB tr skIdx with
            | true =>
              have hgt0 : ((DY.Libsignal.TripleRatchet.guardTrace fun t => !DY.Libsignal.TripleRatchet.skippedKeyUsedB t skIdx).run tr).1 = none := by
                unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]; simp [hused]
              rw [hgt0] at hok'; cases hok'
            | false =>
              have hgt1 : ((DY.Libsignal.TripleRatchet.guardTrace fun t => !DY.Libsignal.TripleRatchet.skippedKeyUsedB t skIdx).run tr).1 = some () := by
                unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]; simp [hused]
              rw [hgt1] at hok'; dsimp only at hok'
              rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
              · rw [hspqr] at hok'; dsimp only at hok'; rw [DY.Traceful.run_failure] at hok'; cases hok'
              · rw [hspqr] at hok'; dsimp only at hok'
                obtain ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hsym⟩ := send_recv_verify_ok_inv_kg hok'
                exact ⟨st, t, msg, seed, key, pqSalt, ptTerm, spqr', rIdx, srcIdx,
                  rfl, ht_sent, hparse, hver, rfl, hfc, rfl, hspqr, hpq_at, hmac_eq, hsym,
                  hnext_eq.trans (Symbolic.Swarm.CREF.TR.RecvDec.decryptSkipped_next_eq hst ht_sent hparse hver hsk hused
                    hspqr hpq_at hmac_eq hsym hfc)⟩
          · rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hok'
            simp only [_root_.guard, hg, ↓reduceIte, DY.Traceful.run_failure] at hok'; cases hok'
        | _ => dsimp only at hok'; rw [DY.Traceful.run_failure] at hok'; cases hok'

private theorem decrypt_step_inv_kg
    {tr : ExecTrace} {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg),
      ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧
      parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      ((∃ (c c' : RecvChain) (seed key pqSalt ptTerm spqr' : DY.Bytes),
          findRecvChain st.recv msg.ratchetKey = some c ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
          ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
          msg.mac = computeMac (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
          DY.SymEnc.symDec (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).cipherKey
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
          (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
            Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (tr.append (⟨key⟩ : DY.Network.ExecEntryT))
              me stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter) ∨
       (∃ (c' : RecvChain) (seed key pqSalt ptTerm spqr' : DY.Bytes),
          let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
          let c := (trDhRatchetState st msg.ratchetKey tr.length).2
          findRecvChain st.recv msg.ratchetKey = none ∧
          DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
          (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx :
            Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
          msg.mac = computeMac
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st1.peerIk st1.myIk msg.wire ∧
          DY.SymEnc.symDec (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).cipherKey
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
          (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
            Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (decRatchetPreTr tr me st1 msg.ratchetKey key)
              me stateIdx st1 c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter)) := by
  have hok' : ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr).1.isSome = true :=
    (Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr).symm.trans hok
  have hnext_eq : (DY.Libsignal.Composed.Refinement.Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      (DY.Libsignal.Composed.Refinement.Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx false).next tr := by
    unfold DY.Libsignal.Composed.Refinement.Step.next toInput
      DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
    rw [run_bind_pure_val]
    exact stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr
  rw [messageDecrypt_eq_inline] at hok'; dsimp only at hok'
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, getLocalState_snd] at hok'
  rcases hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst] at hok'; cases hok'
  · rw [hst] at hok'; dsimp only at hok'
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg (Inv := (· = tr)) msgIdx) tr rfl] at hok'
    rcases hrmsg : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 with _ | msg
    · rw [hrmsg] at hok'; cases hok'
    · rw [hrmsg] at hok'; dsimp only at hok'
      obtain ⟨t, ht_sent, hparse, hver⟩ := receiveSignalMsg_ok_inv_kg hrmsg
      refine ⟨st, t, msg, rfl, ht_sent, hparse, hver, ?_⟩
      rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c
      · right
        by_cases hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false
        · obtain ⟨hens1, hens2⟩ := Symbolic.Swarm.CREF.TR.RecvDec.ensureReceiverChain_run_ratchet tr hfind hlow
          rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hens1, hens2] at hok'; dsimp only at hok'
          rcases hcons : consumeMessageKey _ msg.counter with _ | ⟨seed, c'⟩
          · rw [hcons] at hok'; dsimp only at hok'; rw [DY.Traceful.run_failure] at hok'; cases hok'
          · rw [hcons] at hok'; dsimp only at hok'
            rcases hspqr : DY.Spqr.spqrRecv _ msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
            · rw [hspqr] at hok'; dsimp only at hok'; rw [DY.Traceful.run_failure] at hok'; cases hok'
            · rw [hspqr] at hok'; dsimp only at hok'
              obtain ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hsym⟩ := send_recv_verify_ok_inv_kg hok'
              exact ⟨c', seed, key, pqSalt, ptTerm, spqr', rfl, hlow, hcons, hspqr, hpq_at, hmac_eq, hsym,
                hnext_eq.trans (Symbolic.Swarm.CREF.TR.RecvDec.decrypt_next_ratchet_eq hst ht_sent hparse hver hfind hlow
                  hcons hspqr hpq_at hmac_eq hsym)⟩
        · exfalso
          have hlow_true : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = true := by
            cases h : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey <;> [exact absurd h hlow; rfl]
          have hens_fail : ((DY.Libsignal.TripleRatchet.ensureReceiverChain st msg.ratchetKey).run tr).1 = none := by
            rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
            unfold recvChainFor DY.Libsignal.TripleRatchet.TRState.toDRState
            dsimp only; rw [hfind]; simp only [hlow_true, ↓reduceIte, DY.Traceful.run_failure]
          rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hens_fail] at hok'; cases hok'
      · left
        obtain ⟨hens1, hens2⟩ := Symbolic.Swarm.CREF.TR.RecvDec.ensureReceiverChain_run_noRatchet tr hfind
        rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hens1, hens2] at hok'; dsimp only at hok'
        rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
        · rw [hcons] at hok'; dsimp only at hok'; rw [DY.Traceful.run_failure] at hok'; cases hok'
        · rw [hcons] at hok'; dsimp only at hok'
          rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
          · rw [hspqr] at hok'; dsimp only at hok'; rw [DY.Traceful.run_failure] at hok'; cases hok'
          · rw [hspqr] at hok'; dsimp only at hok'
            obtain ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hsym⟩ := send_recv_verify_ok_inv_kg hok'
            exact ⟨c, c', seed, key, pqSalt, ptTerm, spqr', rfl, hcons, rfl, hpq_at, hmac_eq, hsym,
              hnext_eq.trans (Symbolic.Swarm.CREF.TR.RecvDec.decrypt_next_noRatchet_eq hst ht_sent hparse hver hfind
                hcons hspqr hpq_at hmac_eq hsym)⟩

private theorem drawsMatch_singleton_randTerm32_eq_kg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry} {coins : HwBytes} {idx : Nat}
    (hgwf : GhostWFKeygen ks g vis) (hv_mem : rngEntry (randTerm idx 32) ∈ vis)
    (hdm : DrawsMatchKeygen interp kemKeyGen ks S g [rngEntry (randTerm idx 32)] coins) (hlen : coins.length = 32) :
    g.σ idx 32 = coins ∧ gamma interp S g (randTerm idx 32) = coins := by
  obtain ⟨pieces, _, hpref, hfa⟩ := hdm
  cases hfa with
  | @cons p _ _ _ hbm hnil =>
    cases hnil
    have hp_eq : gamma interp S g (randTerm idx 32) = p := by
      unfold BytesMatchEntryKeygen at hbm
      simp only [rngEntry, List.map_cons, List.map_nil] at hbm
      exact (List.cons.inj hbm.2).1
    have hσ_eq : gamma interp S g (randTerm idx 32) = g.σ idx 32 :=
      Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos interp S g idx 32 (by decide)
    have hσ_len : (g.σ idx 32).length = 32 := hgwf.1 _ hv_mem rfl idx 32 (by decide) List.mem_cons_self
    have hp_pref : p <+: coins := by simpa using hpref
    obtain ⟨suf, hsuf⟩ := hp_pref
    have hsuf_len : suf.length = 0 := by
      have h1 := congrArg List.length hsuf
      rw [List.length_append, ← hp_eq, hσ_eq, hσ_len, hlen] at h1; omega
    have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero hsuf_len
    rw [hsuf_nil, List.append_nil] at hsuf
    exact ⟨(hσ_eq.symm.trans hp_eq).trans hsuf, hp_eq.trans hsuf⟩

private theorem pendingPreKey_eq_none_of_msgKey_kg
    {T : ExecTrace} {p : Participant} {st' : TRState} {k j stateIdx rIdx : Nat} {seed pqSalt : DY.Bytes} {n : UInt32}
    (hat : (T.at? k : Option StEntry) = some ⟨⟨p, st'⟩⟩) (hj_lt : j < k) (hmk : T.EventLoggedAt
      (MessageKey (st'.sessionInfo p) .receiver seed pqSalt n rIdx stateIdx) j) :
    DY.Libsignal.Composed.Refinement.pendingPreKey T k = none := by
  unfold DY.Libsignal.Composed.Refinement.pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [hat]; simp only [Option.map_some]
  have hsd : sessionHasDecrypted T (st'.sessionInfo p) k = true := by
    unfold sessionHasDecrypted
    refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj_lt, ?_⟩
    rw [DY.Trace.getEventAt_eq_1]; rw [DY.Trace.EventLoggedAt_eq_1] at hmk; rw [hmk]
    simp
  rw [hsd]; rfl

private theorem frame_sessionBaseKeys_and_pq_of_nonPQ_ext_kg
    {tr T : ExecTrace} {k : Nat} {p : Participant} {stateIdx : Nat} {st st' : TRState} (hle : tr ≤ T)
    (hnon_pq : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)))
    (hnon_comp : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_lt : ∀ i, i < k → (T.at? i : Option StEntry) = (tr.at? i : Option StEntry))
    (hst_k : (T.at? k : Option StEntry) = some ⟨⟨p, st'⟩⟩)
    (hst_old : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hsinfo : st'.sessionInfo p = st.sessionInfo p) (hT_len : T.length = k + 1) (htr_le_k : tr.length ≤ k) :
    (∀ s0, sessionHandshakeEvents T s0 = sessionHandshakeEvents tr s0) ∧
    (sessionBaseKeys T k = sessionBaseKeys tr stateIdx) ∧
    (∀ j, j < k → sessionBaseKeys T j = sessionBaseKeys tr j) ∧
    bobDoneLrBaseKeysKg T = bobDoneLrBaseKeysKg tr ∧
    bobDonePqPksKg T = bobDonePqPksKg tr ∧
    (∀ q opk, opkUsedB T q opk = opkUsedB tr q opk) := by
  have hlen_le : tr.length ≤ T.length := DY.Trace.length_le _ _ hle
  have hget_pq : ∀ i, T.getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := fun i => by
    rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, hnon_pq i]
  have hget_comp : ∀ i, T.getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i := fun i => by
    rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, hnon_comp i]
  have hfilter_ext : ∀ {α : Type} (f : Nat → Option α), (∀ i, tr.length ≤ i → f i = none) →
      (List.range T.length).filterMap f = (List.range tr.length).filterMap f := by
    intro α f hnone
    have hsplit : T.length = tr.length + (T.length - tr.length) := by omega
    rw [hsplit, List.range_add, List.filterMap_append]
    have hnil : ((List.range (T.length - tr.length)).map (tr.length + ·)).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hj
      exact hnone _ (by omega)
    rw [hnil, List.append_nil]
  have hshe : ∀ s0, sessionHandshakeEvents T s0 = sessionHandshakeEvents tr s0 := by
    intro s0
    unfold sessionHandshakeEvents
    have hstep : (List.range T.length).filterMap (fun i =>
        match T.getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) => if s = s0 then T.getEventAt PQXDHEvent d else none
        | none => none) =
      (List.range T.length).filterMap (fun i =>
        match tr.getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) => if s = s0 then tr.getEventAt PQXDHEvent d else none
        | none => none) := by
      congr 1; funext i; rw [hget_comp i]
      cases tr.getEventAt ComposedEvent i with
      | none => rfl
      | some ev => cases ev; simp only [hget_pq]
    exact hstep.trans (hfilter_ext _ fun i hi => by
      rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr hi])
  have hsbk_k : sessionBaseKeys T k = sessionBaseKeys tr stateIdx := by
    unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
    have hat_old := at?_eq_some_of_getLocalState_some hst_old
    rw [hst_k, hat_old]; simp only [Option.map_some, hsinfo, hshe]
  have hsbk_lt : ∀ j, j < k → sessionBaseKeys T j = sessionBaseKeys tr j := fun j hj => by
    unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
    rw [hst_lt j hj]
    cases (tr.at? j : Option StEntry) with
    | none => rfl
    | some e => simp only [Option.map_some, hshe]
  have hlr : bobDoneLrBaseKeysKg T = bobDoneLrBaseKeysKg tr := by
    unfold bobDoneLrBaseKeysKg
    have hstep : (List.range T.length).filterMap (fun i =>
        match T.getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) =
      (List.range T.length).filterMap (fun i =>
        match tr.getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
          if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
        | _ => none) := by
      congr 1; funext i; rw [hget_pq i]
    exact hstep.trans (hfilter_ext _ fun i hi => by
      rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr hi])
  have hpq : bobDonePqPksKg T = bobDonePqPksKg tr := by
    unfold bobDonePqPksKg
    have hstep : (List.range T.length).filterMap (fun i =>
        match T.getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) =
      (List.range T.length).filterMap (fun i =>
        match tr.getEventAt PQXDHEvent i with
        | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
        | _ => none) := by
      congr 1; funext i; rw [hget_pq i]
    exact hstep.trans (hfilter_ext _ fun i hi => by
      rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr hi])
  have hopk : ∀ q opk, opkUsedB T q opk = opkUsedB tr q opk := by
    intro q opk
    unfold opkUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [hget_pq i] at h
      by_cases hlt : i < tr.length
      · exact ⟨i, hlt, h⟩
      · rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr (Nat.le_of_not_lt hlt)] at h
        cases h
    · rintro ⟨i, hi, h⟩
      exact ⟨i, Nat.lt_of_lt_of_le hi hlen_le, by rw [hget_pq i]; exact h⟩
  exact ⟨hshe, hsbk_k, hsbk_lt, hlr, hpq, hopk⟩

private theorem pendingPreKey_old_of_nonPQ_nonMK_kg {tr T : ExecTrace} {j : Nat} {q : Participant} {st_q : TRState}
    (hshe : ∀ s0, sessionHandshakeEvents T s0 = sessionHandshakeEvents tr s0) (hst_j : (T.at? j : Option StEntry) =
        (tr.at? j : Option StEntry))
    (hj_at : (tr.at? j : Option StEntry) = some ⟨⟨q, st_q⟩⟩) (hmk_lt : ∀ i, i < j → (T.getEventAt TREvent i =
         tr.getEventAt TREvent i)) :
    DY.Libsignal.Composed.Refinement.pendingPreKey T j = DY.Libsignal.Composed.Refinement.pendingPreKey tr j := by
  unfold DY.Libsignal.Composed.Refinement.pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [hst_j, hj_at]; simp only [Option.map_some]
  have hsd : sessionHasDecrypted T (st_q.sessionInfo q) j = sessionHasDecrypted tr (st_q.sessionInfo q) j := by
    unfold sessionHasDecrypted
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [hmk_lt i hi] at h⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [hmk_lt i hi]⟩
  rw [hsd, hshe]

private theorem at?_non_tr_logSkippedKeysTr_kg {E : Type} [DY.ExecTraceTypes.Has E] (hnone : ∀ ev : TREvent,
      (proj (DY.TraceEntryHas.inj (⟨ev⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry) :
        ExecTrace.Entry) : Option E) = none)
    (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace) (i : Nat),
      ((Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr s pk rIdx srcIdx ck n k tr).at? i : Option E) =
        (tr.at? i : Option E)
  | 0, _, _, _, _ => rfl
  | k + 1, ck, n, tr, i => by
    unfold Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
    rw [at?_non_tr_logSkippedKeysTr_kg hnone s pk rIdx srcIdx k, at?_append_non_entry _ _ (hnone _)]

private theorem not_mem_receiverChains_of_findNone_kg {r : RatchetState} {their : PublicKey}
    (hFindNone : r.findReceiverChainKey their = .ok none)
    {rc : CryptoGames.LibsignalSession.ReceiverChain} (hrc : rc ∈ r.receiverChains) :
    rc.senderRatchetKey ≠ their := by
  intro heq
  have hnone := Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_none r their hFindNone
  unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex at hnone
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hrc
  have hsome : (r.receiverChains.findIdx? (fun c => c.senderRatchetKey == their)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨rc, hrc, beq_iff_eq.mpr heq⟩
  rw [hnone] at hsome; cases hsome

private theorem publicKey_eq_of_serialize_eq_kg {pk₁ pk₂ : PublicKey}
    (h : pk₁.serialize = pk₂.serialize) : pk₁ = pk₂ := by
  rcases pk₁ with ⟨⟨l₁, hl₁⟩⟩
  rcases pk₂ with ⟨⟨l₂, hl₂⟩⟩
  have hcons : (0x05#8 :: l₁) = (0x05#8 :: l₂) := by simpa [PublicKey.serialize] using h
  injection hcons with _ hl
  subst hl; rfl

private theorem logSkippedKeysTr_eq_kg (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace),
      Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr s pk rIdx srcIdx ck n k tr =
        Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.logSkippedKeysTr s pk rIdx srcIdx ck n k tr
  | _, _, 0, _ => rfl
  | ck, n, k + 1, tr => by
    unfold Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.logSkippedKeysTr
    exact logSkippedKeysTr_eq_kg s pk rIdx srcIdx _ _ k _

private theorem decTailTr_eq_kg (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    Symbolic.Swarm.CREF.TR.RecvDec.decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n =
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n := by
  unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.decTailTr
  dsimp only
  rw [logSkippedKeysTr_eq_kg]

private theorem skippedKeyUsedB_decRatchetPreTr_kg
    (tr : ExecTrace) (me : Participant) (st1 : TRState) (pk key : DY.Bytes) (skIdx : Nat) :
    skippedKeyUsedB (decRatchetPreTr tr me st1 pk key) skIdx = skippedKeyUsedB tr skIdx := by
  unfold decRatchetPreTr
  rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.skippedKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ h => by cases h),
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.skippedKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ h => by cases h),
      skippedKeyUsedB_append_non_tr_a2 _ _ rfl,
      skippedKeyUsedB_append_non_tr_a2 _ _ rfl]

private theorem receiverKeyUsedB_decRatchetPreTr_kg
    (tr : ExecTrace) (me : Participant) (st1 : TRState) (pk key : DY.Bytes)
    (s' : SessionInfo) (seed' : DY.Bytes) (cnt' : UInt32) (rIdx' : Nat) :
    receiverKeyUsedB (decRatchetPreTr tr me st1 pk key) s' seed' cnt' rIdx' =
      receiverKeyUsedB tr s' seed' cnt' rIdx' := by
  unfold decRatchetPreTr
  rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.receiverKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ _ _ _ _ h => by cases h),
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.receiverKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ _ _ _ _ h => by cases h),
      receiverKeyUsedB_append_non_tr_a2 _ _ rfl,
      receiverKeyUsedB_append_non_tr_a2 _ _ rfl]

private theorem eventLoggedAt_decRatchetPreTr_lt_kg
    (tr : ExecTrace) (me : Participant) (st1 : TRState) (pk key : DY.Bytes)
    {ev : TREvent} {i : Nat} (hi : i < tr.length) :
    (decRatchetPreTr tr me st1 pk key).EventLoggedAt ev i ↔ tr.EventLoggedAt ev i := by
  rw [DY.Trace.EventLoggedAt_eq_1, DY.Trace.EventLoggedAt_eq_1]
  unfold decRatchetPreTr
  rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length_kg]; omega),
      Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length_kg]; omega),
      at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl]

private theorem hsk'_decTailTr_of_pre_kg {tr_pre : ExecTrace} {me : Participant} {stateIdx : Nat}
    {st1 : TRState} {c c' : RecvChain} {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {pk_k seed_k : DY.Bytes} {n_k : UInt32} {rIdx_k srcIdx_k skIdx_k : Nat} (hlog_pre : tr_pre.EventLoggedAt
      (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st1.sessionInfo me) pk_k n_k seed_k rIdx_k srcIdx_k) skIdx_k)
    (hsu_pre : !DY.Libsignal.TripleRatchet.skippedKeyUsedB tr_pre skIdx_k)
    (hru_pre : !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr_pre (st1.sessionInfo me) seed_k n_k rIdx_k)
    (hlt_pre : skIdx_k < tr_pre.length) (hne_cnt : ¬ (seed = seed_k ∧ n = n_k ∧ c.rIdx = rIdx_k)) :
    (Symbolic.Swarm.CREF.TR.RecvDec.decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).EventLoggedAt
      (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st1.sessionInfo me) pk_k n_k seed_k rIdx_k srcIdx_k) skIdx_k ∧
    !DY.Libsignal.TripleRatchet.skippedKeyUsedB
      (Symbolic.Swarm.CREF.TR.RecvDec.decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) skIdx_k ∧
    !DY.Libsignal.TripleRatchet.receiverKeyUsedB
      (Symbolic.Swarm.CREF.TR.RecvDec.decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n)
      (st1.sessionInfo me) seed_k n_k rIdx_k := by
  rw [decTailTr_eq_kg]
  refine ⟨?_, ?_, ?_⟩
  · rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.eventLoggedAt_decTailTr_lt _ _ _ _ _ _ _ _ _ _ _ _ hlt_pre]; exact hlog_pre
  · rw [skippedKeyUsedB_decTailTr]; exact hsu_pre
  · rw [receiverKeyUsedB_decTailTr]
    have hfalse : decide (st1.sessionInfo me = st1.sessionInfo me ∧ seed = seed_k ∧ n = n_k ∧ c.rIdx = rIdx_k) = false := by
      simp [hne_cnt]
    rw [hfalse, Bool.or_false]; exact hru_pre

private structure DecStepCtxKg (interp : ExternInterpretation) (ks : KeygenSetup) (g : Ghost)
    (ss_pre : List DY.Libsignal.Composed.Refinement.Step) (t : CliTurnKg) (evs₁ : List CliEventKg)
    (accepted : List HwBytes) (c : CliCallKg) (peer : CryptoVerification.SignalSession.Address)
    (out : HwBytes) (files : DirectorySnapshot) (stB_pre : PqParty) (peerId' : Option IdentityKey)
    (x : RecordExtras) (g' : GhostState HwBytes) (s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes)
    (st₀ : TRState) (stateIdx : Nat) : Prop where
  hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks
  hcmd : c.cmd = .recv peer
  hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c
  hnot_nm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c
  hP_bob : c.party = ks.bob →
    Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB_pre (t.dirs ks.bob)
  hdeq_bob : c.party = ks.bob → CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
          (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          { stB_pre with peerId := peerId', session := some (x, g') }))
  hi : StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss_pre t evs₁ accepted
  hparty_ab : c.party = ks.alice ∨ c.party = ks.bob
  hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending s_old))
  hrec_new : (t.after ks c 0 out files).records ks c.party = some (recordBytes (sessionToRecordRec s_new))
  hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q
  hsteady_new : (recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
    Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new))
  hst_old : ((getLocalState c.party stateIdx : Traceful TRState).run (runTraceN ks ss_pre)).1 = some st₀
  hcurr_old : isCurrentSnapshot (runTraceN ks ss_pre) stateIdx = true
  hrel₀ : StateRel interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀
    (sessionToRecordRec s_old)
  hsk_inv₀ : ∀ c_k ∈ (sessionToRecordRec s_old).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
      ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k, (runTraceN ks ss_pre).EventLoggedAt
          (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo c.party) pk_k
            (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
        !DY.Libsignal.TripleRatchet.skippedKeyUsedB (runTraceN ks ss_pre) skIdx_k ∧
        !DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceN ks ss_pre)
          (st₀.sessionInfo c.party) seed_k (UInt32.ofBitVec k_m.1) rIdx_k ∧
        gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g seed_k = k_m.2 ∧
        c_k.senderRatchetKey = serializedKey
          (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pk_k) ∧
        (findRecvChain st₀.toDRState.recv pk_k).isSome = true
  hks₀ : TRKeyShape interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀
  hnd₀ : ((sessionToRecordRec s_old).current.receiverChains.map DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup ∧
      (∀ c_k ∈ (sessionToRecordRec s_old).current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c_k ∈ (sessionToRecordRec s_old).current.receiverChains,
        ∀ k_m ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k_m.1 < ck.1

private theorem false_of_findNone_and_recv_mem_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st₀ : TRState} {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes} {their : PublicKey} {c_r : RecvChain}
    (hrel₀ : StateRel interp S g st₀ (sessionToRecordRec s_old))
    (hFindNone : (ratchetStateOf s_old.state).findReceiverChainKey their = .ok none)
    (hc_mem : c_r ∈ st₀.recv) (hγ : gamma interp S g c_r.ratchetKey = their.bytes.toList) :
    False := by
  have hmem : serializedKey (gamma interp S g c_r.ratchetKey) ∈ (sessionToRecordRec s_old).current.receiverChains.map
        DY.Libsignal.Rust.ChainRec.senderRatchetKey := by
    rw [Symbolic.Swarm.CREF.TR.RecvHistStep.map_senderRatchetKey_of_stateRel hrel₀, List.map_map]
    exact List.mem_map_of_mem (f := serializedKey ∘ fun c : RecvChain => gamma interp S g c.ratchetKey) hc_mem
  simp only [sessionToRecordRec, sessionToSessionRec, List.map_map, List.mem_map] at hmem
  obtain ⟨rc_f, hrc_f, hsrk_f⟩ := hmem
  exact not_mem_receiverChains_of_findNone_kg hFindNone hrc_f (publicKey_eq_of_serialize_eq_kg (by
    dsimp only [Function.comp_def, receiverChainToChainRec] at hsrk_f
    rw [hsrk_f, hγ, PublicKey.serialize]; rfl))

private theorem stepInvAtKg_of_dec_step_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step} {s_step : DY.Libsignal.Composed.Refinement.Step}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    {peer : CryptoVerification.SignalSession.Address} {out : HwBytes} {files : DirectorySnapshot}
    {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes} {st₀ st' : TRState} {stateIdx k : Nat}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (habk_eq : s_new.aliceBaseKey = s_old.aliceBaseKey) (hle : runTraceN ks ss_pre ≤
      runTraceN ks (ss_pre ++ [s_step]))
    (hT_len : (runTraceN ks (ss_pre ++ [s_step])).length = k + 1) (htr_le_k : (runTraceN ks ss_pre).length ≤ k)
    (hnon_pq : ∀ i, ((runTraceN ks (ss_pre ++ [s_step])).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)))
    (hnon_comp : ∀ i, ((runTraceN ks (ss_pre ++ [s_step])).at? i :
        Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_lt : ∀ i, i < k → ((runTraceN ks (ss_pre ++ [s_step])).at? i : Option StEntry) =
      ((runTraceN ks ss_pre).at? i : Option StEntry))
    (hst_k : ((runTraceN ks (ss_pre ++ [s_step])).at? k : Option StEntry) = some ⟨⟨c.party, st'⟩⟩)
    (hsinfo : st'.sessionInfo c.party = st₀.sessionInfo c.party) (hinit : st'.initiator = st₀.initiator)
    (hns_le : st'.ns.toNat ≤ st₀.ns.toNat) (hmk_ev : ∃ i_mk seed' pqSalt' n' rIdx' pIdx', i_mk < k ∧
      (runTraceN ks (ss_pre ++ [s_step])).EventLoggedAt (MessageKey (st'.sessionInfo c.party) .receiver
          seed' pqSalt' n' rIdx' pIdx') i_mk)
    (hrel' : StateRel interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st'
      (sessionToRecordRec s_new))
    (hsk_new' : ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k, (runTraceN ks (ss_pre ++ [s_step])).EventLoggedAt
            (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st'.sessionInfo c.party) pk_k
              (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.skippedKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceN ks (ss_pre ++ [s_step]))
            (st'.sessionInfo c.party) seed_k (UInt32.ofBitVec k_m.1) rIdx_k ∧
          gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g seed_k = k_m.2 ∧
          c_k.senderRatchetKey = serializedKey
            (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pk_k) ∧
          (findRecvChain st'.toDRState.recv pk_k).isSome = true)
    (hks' : TRKeyShape interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st')
    (hnd' : ((sessionToRecordRec s_new).current.receiverChains.map
          DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup ∧
        (∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
        ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains,
          ∀ k_m ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k_m.1 < ck.1)
    (hsk_other : ∀ {q : Participant} {st_q : TRState} {pk_q seed_q : DY.Bytes} {n_q : UInt32}
      {rIdx_q srcIdx_q skIdx_q : Nat},
      q ≠ c.party →
      (runTraceN ks ss_pre).EventLoggedAt
        (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st_q.sessionInfo q) pk_q n_q seed_q
          rIdx_q srcIdx_q) skIdx_q →
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB (runTraceN ks ss_pre) skIdx_q →
      !DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceN ks ss_pre) (st_q.sessionInfo q) seed_q n_q rIdx_q →
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) skIdx_q ∧
      !DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceN ks (ss_pre ++ [s_step]))
        (st_q.sessionInfo q) seed_q n_q rIdx_q)
    (hok' : RecRecvRkOk (sessionToRecordRec s_new)) (hbf' : SkippedInstallByteFreshKg interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks (ss_pre ++ [s_step]))) :
    StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files)
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])
      accepted := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr₁ := runTraceN ks ss_pre
  let T := runTraceN ks (ss_pre ++ [s_step])
  let ev := runEventOfKg c (some (0, out))
  have hat_mono : ∀ {E : Type} [DY.ExecTraceTypes.Has E] {i : Nat}, i < tr₁.length →
      (T.at? i : Option E) = (tr₁.at? i : Option E) := fun {E} _ {i} hi_lt => by
    have hiT : i < T.length := Nat.lt_of_lt_of_le hi_lt (DY.Trace.length_le tr₁ T hle)
    simp only [DY.Trace.at?, hi_lt, hiT, ↓reduceDIte, DY.Trace.at_le tr₁ T i hi_lt hle]
  have hget_k : ((getLocalState c.party k : Traceful TRState).run T).1 = some st' := by
    rw [getLocalState_tr_fst, hst_k]; simp
  have hcurr_k : isCurrentSnapshot T k = true := by
    unfold isCurrentSnapshot getStoredLocalStateAt?
    rw [hT_len, hst_k]; simp only [Option.map_some, List.all_eq_true, List.mem_range']; intro j hj; omega
  have hroles' : Symbolic.Proofs.Keygen.SlotEnv.RoleSnapshotsKg ks T := by
    intro q st_q i hat_q
    have hlt_T : i < T.length := at?_eq_some_lt_length_kg hat_q
    by_cases hik : i = k
    · subst hik; rw [hst_k] at hat_q; injection hat_q with h1; injection h1 with h2
      injection h2 with hq_eq hst_eq; subst hq_eq; subst hst_eq; rw [hinit]
      exact ctx.hi.roles c.party st₀ stateIdx (at?_eq_some_of_getLocalState_some ctx.hst_old)
    · rw [hst_lt i (by rw [hT_len] at hlt_T; omega)] at hat_q; exact ctx.hi.roles q st_q i hat_q
  have hat_lt_of_ne : ∀ {q : Participant} {st_q : TRState} {idx : Nat}, q ≠ c.party →
      (T.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ →
      idx < tr₁.length ∧ (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by
    intro q st_q idx hne hat_q
    have hlt_T : idx < T.length := at?_eq_some_lt_length_kg hat_q
    have hne_k : idx ≠ k := fun heq => by
      subst heq; rw [hst_k] at hat_q; injection hat_q with h1; injection h1 with h2
      injection h2 with hq _; exact hne hq.symm
    have hat1 : (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by
      rwa [hst_lt idx (by rw [hT_len] at hlt_T; omega)] at hat_q
    exact ⟨at?_eq_some_lt_length_kg hat1, hat1⟩
  have hcurr_of_ne : ∀ {q : Participant} {st_q : TRState} {idx : Nat}, q ≠ c.party →
      (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ →
      isCurrentSnapshot tr₁ idx = true →
      isCurrentSnapshot T idx = true := by
    intro q st_q idx hne hat1 hcur1
    have hlt1 : idx < tr₁.length := at?_eq_some_lt_length_kg hat1
    have hatT : (T.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by
      rw [hst_lt idx (Nat.lt_of_lt_of_le hlt1 htr_le_k)]; exact hat1
    unfold isCurrentSnapshot getStoredLocalStateAt? at hcur1 ⊢
    rw [hat1] at hcur1; rw [hatT]; simp only [Option.map_some, List.all_eq_true] at hcur1 ⊢
    intro j hj; obtain ⟨m, hm, rfl⟩ := List.mem_range'.mp hj
    by_cases hjk : idx + 1 + 1 * m = k
    · rw [hjk, hst_k]; simp [bne_iff_ne.mpr hne.symm]
    · rw [hst_lt _ (by rw [hT_len] at hm; omega)]
      by_cases hlt_tr : idx + 1 + 1 * m < tr₁.length
      · exact hcur1 _ (List.mem_range'.mpr ⟨m, by omega, rfl⟩)
      · rw [at?_eq_none_of_le tr₁ (Nat.le_of_not_lt hlt_tr)]; rfl
  have hcurr_back_of_lt : ∀ {q : Participant} {st_q : TRState} {idx : Nat}, idx < tr₁.length →
      (tr₁.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ →
      isCurrentSnapshot T idx = true →
      isCurrentSnapshot tr₁ idx = true := by
    intro q st_q idx hlt1 hat1 hcurT
    have hatT : (T.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by
      rw [hst_lt idx (Nat.lt_of_lt_of_le hlt1 htr_le_k)]; exact hat1
    unfold isCurrentSnapshot getStoredLocalStateAt? at hcurT ⊢
    rw [hatT] at hcurT; rw [hat1]; simp only [Option.map_some, List.all_eq_true] at hcurT ⊢
    intro j hj; obtain ⟨m, hm, rfl⟩ := List.mem_range'.mp hj
    have hlt_tr : idx + 1 + 1 * m < tr₁.length := by omega
    have h := hcurT _ (List.mem_range'.mpr ⟨m, by dsimp only [tr₁] at hm; rw [hT_len]; omega, rfl⟩)
    rwa [hst_lt _ (Nat.lt_of_lt_of_le hlt_tr htr_le_k)] at h
  obtain ⟨hshe, hsbk_k, hsbk_lt, hlr, hpq, hopk⟩ :=
    frame_sessionBaseKeys_and_pq_of_nonPQ_ext_kg hle hnon_pq hnon_comp hst_lt hst_k ctx.hst_old hsinfo hT_len htr_le_k
  have hids_eq : finalInitIdsKg (evs₁ ++ [.run ev]) = finalInitIdsKg evs₁ := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg_snoc_run]
    simp [Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg,
      DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg, ev,
      runEventOfKg, ctx.hcmd]
  have havail : ∀ st_a ∈ availableStatesKeygen ks T, st_a ∈ availableStatesKeygen ks tr₁ ∨ st_a = st' := by
    intro st_a hmem
    unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN at hmem
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi_mem, hls_eq⟩ := List.mem_filterMap.mp hls
    unfold DY.Libsignal.Composed.Refinement.newIndices at hi_mem; rw [List.mem_range'] at hi_mem
    unfold DY.ExecTrace.getLocalStateAt at hls_eq
    cases hat : (T.at? i : Option StEntry) with
    | none => rw [hat] at hls_eq; cases hls_eq
    | some e =>
      rw [hat] at hls_eq; simp only [Option.map_some, Option.some.injEq] at hls_eq; subst hls_eq
      by_cases hik : i = k
      · subst hik; rw [hst_k] at hat; injection hat with h1
        exact Or.inr (congrArg (fun x => x.st.state) h1.symm)
      · rw [hst_lt i (by rw [hT_len] at hi_mem; omega)] at hat
        exact Or.inl (mem_availableStatesKeygen_of_trStateStoredAt ks ss_pre hat)
  refine
    { recInv := ?_
      recCanon := ?_
      pkTrack :=
        { lr_baseKeys_iff := fun bk => by rw [hlr]; exact ctx.hi.pkTrack.lr_baseKeys_iff bk
          ot_kyber_fresh_of_unused := fun stB hB' kidx hkidx hky => by
            obtain ⟨stB₀, hB₀, hky₀⟩ :=
              (bobDir_of_recv_step_same_keys_kg ctx.hwf ctx.hbo ctx.hnot_nm ctx.hP_bob ctx.hdeq_bob hB').1 kidx hkidx hky
            rw [hpq]; exact ctx.hi.pkTrack.ot_kyber_fresh_of_unused stB₀ hB₀ kidx hkidx hky₀
          bob_opk_unused_of_present := fun stB hB' oidx hoidx hsk => by
            obtain ⟨stB₀, hB₀, hsk₀⟩ :=
              (bobDir_of_recv_step_same_keys_kg ctx.hwf ctx.hbo ctx.hnot_nm ctx.hP_bob ctx.hdeq_bob hB').2 oidx hoidx hsk
            rw [hopk]; exact ctx.hi.pkTrack.bob_opk_unused_of_present stB₀ hB₀ oidx hoidx hsk₀
          alice_opk_unused := fun opk => by rw [hopk]; exact ctx.hi.pkTrack.alice_opk_unused opk }
      bobBaseKey := ?_
      nsBound := ?_
      chist := ?_
      roles := hroles' }
  · intro q b hb
    by_cases hqc : q = c.party
    · subst hqc; rw [ctx.hrec_new] at hb; injection hb with hb'; subst hb'
      exact ⟨ctx.hparty_ab, sessionToRecordRec s_new, st', k,
        Or.inl rfl, hget_k, hcurr_k, hrel', hsk_new', hks', hnd'⟩
    · rw [ctx.hrec_other q hqc] at hb
      obtain ⟨hq_ab, rec_q, st_q, idx_q, hrec_or, hget_q, hcur_q, hrel_q, hsk_q, hks_q, hnd_q⟩ := ctx.hi.recInv q b hb
      have hat_q := at?_eq_some_of_getLocalState_some hget_q
      have hlt_q : idx_q < tr₁.length := at?_eq_some_lt_length_kg hat_q
      have hget_qT : ((getLocalState q idx_q : Traceful TRState).run T).1 = some st_q := by
        rw [getLocalState_tr_fst, hst_lt idx_q (Nat.lt_of_lt_of_le hlt_q htr_le_k), hat_q]; simp
      refine ⟨hq_ab, rec_q, st_q, idx_q, hrec_or, hget_qT, hcurr_of_ne hqc hat_q hcur_q, hrel_q, ?_, hks_q, hnd_q⟩
      intro c_k hc_k k_m hk_m
      obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk_q c_k hc_k k_m hk_m
      have hlogT : T.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
          (st_q.sessionInfo q) pk_k (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k := by
        rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
        rw [hat_mono (at?_eq_some_lt_length_kg hlog)]; exact hlog
      obtain ⟨hsuT, hruT⟩ := hsk_other hqc hlog hsu hru
      exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlogT, hsuT, hruT, hgam, hsrk, hfind⟩
  · intro q b hb; rw [hids_eq]
    by_cases hqc : q = c.party
    · subst hqc; rw [ctx.hrec_new] at hb; injection hb with hb'; subst hb'
      refine Or.inl ⟨ctx.hsteady_new, fun st_q idx_q hget_q hcur_q => ?_⟩
      have hidx_eq : idx_q = k :=
        a2b_currentSnapshot_unique hget_q hget_k hcur_q hcurr_k
          ((hroles' c.party st_q idx_q (at?_eq_some_of_getLocalState_some hget_q)).trans
            (hroles' c.party st' k hst_k).symm)
      subst hidx_eq
      obtain ⟨i_mk, seed', pqSalt', n', rIdx', pIdx', hi_lt, hmk⟩ := hmk_ev
      exact pendingPreKey_eq_none_of_msgKey_kg hst_k hi_lt hmk
    · rw [ctx.hrec_other q hqc] at hb
      rcases ctx.hi.recCanon q b hb with ⟨hsteady, hpp_none⟩ | ⟨hqa, halice⟩ | hquar
      · refine Or.inl ⟨hsteady, fun st_q idx_q hget_q hcur_q => ?_⟩
        obtain ⟨hlt1, hat1⟩ := hat_lt_of_ne hqc (at?_eq_some_of_getLocalState_some hget_q)
        have hget1 : ((getLocalState q idx_q : Traceful TRState).run tr₁).1 = some st_q := by
          rw [getLocalState_tr_fst, hat1]; simp
        rw [pendingPreKey_old_of_nonPQ_nonMK_kg hshe (hst_lt idx_q (Nat.lt_of_lt_of_le hlt1 htr_le_k)) hat1
          (fun i hi_lt => by rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, hat_mono (Nat.lt_trans hi_lt hlt1)])]
        exact hpp_none st_q idx_q hget1 (hcurr_back_of_lt hlt1 hat1 hcur_q)
      · subst hqa
        obtain ⟨sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
          hc1, hc2, hc3, hget_a, hcur_a, hinit_a, hpeer_a, hek_sent, hct_sent, hpp_a, hrest⟩ := halice
        have hat_a := at?_eq_some_of_getLocalState_some hget_a
        have hlt_a : idx_a < tr₁.length := at?_eq_some_lt_length_kg hat_a
        have hget_aT : ((getLocalState ks.alice idx_a : Traceful TRState).run T).1 = some st_a := by
          rw [getLocalState_tr_fst, hst_lt idx_a (Nat.lt_of_lt_of_le hlt_a htr_le_k), hat_a]; simp
        have hsent_mono : ∀ idx m, tr₁.getMessageSentAt idx = some m → T.getMessageSentAt idx = some m := fun idx m hm => by
          rw [DY.Trace.getMessageSentAt_eq_1] at hm ⊢
          cases hatm : (tr₁.at? idx : Option DY.Network.ExecEntryT) with
          | none => rw [hatm] at hm; cases hm
          | some e => rw [hat_mono (at?_eq_some_lt_length_kg hatm), hatm]; rwa [hatm] at hm
        refine Or.inr (Or.inl ⟨rfl, sess₀, sc₀, remote₀, items₀, kpk₀, st_a, idx_a, ekIdx, ctIdx, ek, ct,
          hc1, hc2, hc3, hget_aT, hcurr_of_ne hqc hat_a hcur_a, hinit_a, hpeer_a,
          hsent_mono ekIdx ek hek_sent, hsent_mono ctIdx ct hct_sent, ?_, hrest⟩)
        rw [pendingPreKey_old_of_nonPQ_nonMK_kg hshe (hst_lt idx_a (Nat.lt_of_lt_of_le hlt_a htr_le_k)) hat_a
          (fun i hi_lt => by rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, hat_mono (Nat.lt_trans hi_lt hlt_a)])]
        exact hpp_a
      · exact Or.inr (Or.inr hquar)
  · intro rr hrr idx st_b hget_b hcur_b
    by_cases hcb : c.party = ks.bob
    · have hrec_new_b : (t.after ks c 0 out files).records ks ks.bob =
          some (recordBytes (sessionToRecordRec s_new)) := hcb ▸ ctx.hrec_new
      rw [hrec_new_b] at hrr; injection hrr with hrb_eq
      have habk_rr : rr.current.aliceBaseKey = s_old.aliceBaseKey :=
        (by simpa [Symbolic.Swarm.CREF.TR.normPending, Symbolic.Swarm.CREF.TR.normPendingS, sessionToRecordRec,
          sessionToSessionRec, habk_eq] using
          congrArg (fun r => r.current.aliceBaseKey) (Symbolic.Swarm.CREF.TR.recordBytes_injective hrb_eq) :
          s_old.aliceBaseKey = rr.current.aliceBaseKey).symm
      have hidx_k : idx = k :=
        a2b_currentSnapshot_unique hget_b (hcb ▸ hget_k) hcur_b hcurr_k
          ((hroles' ks.bob st_b idx (at?_eq_some_of_getLocalState_some hget_b)).trans
            (hroles' ks.bob st' k (hcb ▸ hst_k)).symm)
      subst hidx_k
      obtain ⟨ek, hek_mem, hek_eq⟩ := ctx.hi.bobBaseKey (sessionToRecordRecPending s_old)
        (hcb ▸ ctx.hrec_old) stateIdx st₀ (hcb ▸ ctx.hst_old) ctx.hcurr_old
      exact ⟨ek, hsbk_k.symm ▸ hek_mem, by rw [habk_rr]; exact hek_eq⟩
    · rw [ctx.hrec_other ks.bob (Ne.symm hcb)] at hrr
      obtain ⟨hlt1, hat1⟩ := hat_lt_of_ne (Ne.symm hcb) (at?_eq_some_of_getLocalState_some hget_b)
      have hget1 : ((getLocalState ks.bob idx : Traceful TRState).run tr₁).1 = some st_b := by
        rw [getLocalState_tr_fst, hat1]; simp
      obtain ⟨ek, hek_mem, hek_eq⟩ := ctx.hi.bobBaseKey rr hrr idx st_b hget1 (hcurr_back_of_lt hlt1 hat1 hcur_b)
      exact ⟨ek, (hsbk_lt idx (Nat.lt_of_lt_of_le hlt1 htr_le_k)).symm ▸ hek_mem, hek_eq⟩
  · intro q idx st_q hget_q
    rw [show (t.after ks c 0 out files).sent = t.sent by simp [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, ctx.hcmd]]
    have hat_q := at?_eq_some_of_getLocalState_some hget_q
    have hlt_T : idx < T.length := at?_eq_some_lt_length_kg hat_q
    by_cases hik : idx = k
    · subst hik; rw [hst_k] at hat_q; injection hat_q with h1; injection h1 with h2
      injection h2 with _ hst_eq; subst hst_eq
      exact Nat.le_trans hns_le (ctx.hi.nsBound c.party stateIdx st₀ ctx.hst_old)
    · rw [hst_lt idx (by rw [hT_len] at hlt_T; omega)] at hat_q
      exact ctx.hi.nsBound q idx st_q (by rw [getLocalState_tr_fst, hat_q]; simp)
  · have hnew_rk := Symbolic.Swarm.CREF.CliPure.TR.CHistStep.recvRk_lens_notLow_of_stateRel hrel' hok'
    have hnew_nd := Symbolic.Swarm.CREF.TR.RecvHistStep.recvRk_nodup_of_stateRel hrel' hnd'.1
    refine ⟨fun st_a hmem c_r hc_r => by rcases havail st_a hmem with h | rfl; exact ctx.hi.chist.1 st_a h c_r hc_r; exact (hnew_rk c_r hc_r).1,
      fun st_a hmem c_r hc_r => by rcases havail st_a hmem with h | rfl; exact ctx.hi.chist.2.1 st_a h c_r hc_r; exact (hnew_rk c_r hc_r).2,
      hbf', fun st_a hmem => (havail st_a hmem).elim (ctx.hi.chist.2.2.2 st_a) (fun h => h ▸ hnew_nd)⟩

private theorem stepInvAtKg_decTailTr_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step} {s_step : DY.Libsignal.Composed.Refinement.Step}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    {peer : CryptoVerification.SignalSession.Address} {out : HwBytes} {files : DirectorySnapshot}
    {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes} {st₀ st1 : TRState} {stateIdx : Nat}
    {c_c c' : RecvChain} {pkL seed pqSalt ptTerm spqr' : DY.Bytes} {ctr : UInt32} {tr_pre : ExecTrace}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (habk_eq : s_new.aliceBaseKey = s_old.aliceBaseKey) (hT_eq : runTraceN ks (ss_pre ++ [s_step]) =
      Symbolic.Swarm.CREF.TR.RecvDec.decTailTr tr_pre c.party stateIdx st1 c_c c' pkL seed pqSalt ptTerm spqr' ctr)
    (hsinfo1 : st1.sessionInfo c.party = st₀.sessionInfo c.party) (hinit1 : st1.initiator = st₀.initiator)
    (hns_le : st1.ns.toNat ≤ st₀.ns.toNat) (hle_pre : runTraceN ks ss_pre ≤ tr_pre)
    (hnon_pq_pre : ∀ i, (tr_pre.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)))
    (hnon_comp_pre : ∀ i, (tr_pre.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_pre : ∀ i, (tr_pre.at? i : Option StEntry) = ((runTraceN ks ss_pre).at? i : Option StEntry))
    (hsu_pre : ∀ idx, skippedKeyUsedB tr_pre idx = skippedKeyUsedB (runTraceN ks ss_pre) idx)
    (hru_pre : ∀ s0 sd n0 r0, receiverKeyUsedB tr_pre s0 sd n0 r0 =
      receiverKeyUsedB (runTraceN ks ss_pre) s0 sd n0 r0)
    (hlog_pre_back : ∀ s0 pk0 n0 seed0 rIdx0 src0 i0,
      tr_pre.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0 →
      (runTraceN ks ss_pre).EventLoggedAt
        (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0)
    (hnew_bf : ∀ c0, recvChainFor st₀.toDRState pkL = some (c0, true) → ∀ c_m ∈ st₀.recv,
        gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g c_m.ratchetKey ≠
          gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pkL)
    (hrel' : StateRel interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
      (sessionToRecordRec s_new))
    (hsk_new' : ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k, (runTraceN ks (ss_pre ++ [s_step])).EventLoggedAt
            (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
              (({ st1 with recv := setRecvChain st1.recv c', spqr := spqr' } : TRState).sessionInfo c.party)
              pk_k (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.skippedKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceN ks (ss_pre ++ [s_step]))
            (({ st1 with recv := setRecvChain st1.recv c', spqr := spqr' } : TRState).sessionInfo c.party)
            seed_k (UInt32.ofBitVec k_m.1) rIdx_k ∧
          gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g seed_k = k_m.2 ∧
          c_k.senderRatchetKey = serializedKey
            (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pk_k) ∧
          (findRecvChain
            ({ st1 with recv := setRecvChain st1.recv c', spqr := spqr' } : TRState).toDRState.recv pk_k).isSome = true)
    (hks' : TRKeyShape interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' })
    (hnd' : ((sessionToRecordRec s_new).current.receiverChains.map
          DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup ∧
        (∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
        ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains,
          ∀ k_m ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k_m.1 < ck.1)
    (hok' : RecRecvRkOk (sessionToRecordRec s_new)) :
    StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files)
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])
      accepted := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr₁ := runTraceN ks ss_pre
  let T := runTraceN ks (ss_pre ++ [s_step])
  let st' : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
  let jCount := ctr.toNat - c_c.index.toNat
  let tr_log := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
    (st1.sessionInfo c.party) pkL c_c.rIdx stateIdx c_c.chainKey c_c.index jCount tr_pre
  let k := tr_log.length + 2
  have hle_log : tr_pre ≤ tr_log := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr_le _ _ _ _ _ _ _ _
  have hle : tr₁ ≤ T := by
    dsimp only [T]; rw [hT_eq]; unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr; dsimp only
    exact DY.Trace.le_trans _ _ _ hle_pre (DY.Trace.le_trans _ _ _ hle_log
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))
  have hT_len : T.length = k + 1 := by
    dsimp only [T, k]; rw [hT_eq, Symbolic.Swarm.CREF.TR.RecvDec.decTailTr_length]
    dsimp only [tr_log, jCount]; rw [Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr_length]
  have htr_le_k : tr₁.length ≤ k := by
    have := DY.Trace.length_le tr₁ tr_log (DY.Trace.le_trans _ _ _ hle_pre hle_log)
    dsimp only [k]; omega
  have hnon_pq : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) := fun i => by
    dsimp only [T]; rw [hT_eq]; unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr; dsimp only
    rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_non_tr_logSkippedKeysTr_kg (fun _ => rfl), hnon_pq_pre]
  have hnon_comp : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) := fun i => by
    dsimp only [T]; rw [hT_eq]; unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr; dsimp only
    rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_non_tr_logSkippedKeysTr_kg (fun _ => rfl), hnon_comp_pre]
  have hst_lt : ∀ i, i < k → (T.at? i : Option StEntry) = (tr₁.at? i : Option StEntry) := fun i hi_lt => by
    dsimp only [T]; rw [hT_eq]; unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _
        (by simp only [append_length_kg]; dsimp only [k, tr_log, jCount] at hi_lt; exact hi_lt),
      at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl,
      Symbolic.Swarm.CREF.TR.RecvDec.at?_stEntry_logSkippedKeysTr, hst_pre]
  have hst_k : (T.at? k : Option StEntry) = some ⟨⟨c.party, st'⟩⟩ := by
    dsimp only [T]; rw [hT_eq]; unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr; dsimp only
    have hlen2 : ((tr_log.append (⟨Received c.party st1.peer pkL ctr ptTerm⟩ :
          Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).append
        (⟨MessageKey (st1.sessionInfo c.party) .receiver seed pqSalt ctr c_c.rIdx stateIdx⟩ :
          Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).length = k := by simp only [append_length_kg, k]
    rw [← hlen2]; exact at?_append_length_kg _ _
  have hmk_ev : ∃ i_mk seed' pqSalt' n' rIdx' pIdx', i_mk < k ∧
      T.EventLoggedAt (MessageKey (st'.sessionInfo c.party) .receiver seed' pqSalt' n' rIdx' pIdx') i_mk := by
    refine ⟨tr_log.length + 1, seed, pqSalt, ctr, c_c.rIdx, stateIdx, by dsimp only [k]; omega, ?_⟩
    dsimp only [T]; rw [hT_eq, DY.Trace.EventLoggedAt_eq_1]; unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr; dsimp only
    rw [at?_append_non_entry _ _ rfl]
    have hlen1 : (tr_log.append (⟨Received c.party st1.peer pkL ctr ptTerm⟩ :
          Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).length = tr_log.length + 1 := by simp only [append_length_kg]
    rw [← hlen1]; exact at?_append_length_kg _ _
  have hsk_other : ∀ {q : Participant} {st_q : TRState} {pk_q seed_q : DY.Bytes} {n_q : UInt32}
      {rIdx_q srcIdx_q skIdx_q : Nat}, q ≠ c.party →
      tr₁.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st_q.sessionInfo q) pk_q n_q seed_q
        rIdx_q srcIdx_q) skIdx_q →
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB tr₁ skIdx_q →
      !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr₁ (st_q.sessionInfo q) seed_q n_q rIdx_q →
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB T skIdx_q ∧
      !DY.Libsignal.TripleRatchet.receiverKeyUsedB T (st_q.sessionInfo q) seed_q n_q rIdx_q := by
    intro q st_q pk_q seed_q n_q rIdx_q srcIdx_q skIdx_q hq_ne _ hsu_q hru_q
    have hsinfo_ne : st1.sessionInfo c.party ≠ st_q.sessionInfo q := fun heq =>
      hq_ne (congrArg DY.Libsignal.TripleRatchet.SessionInfo.me heq).symm
    dsimp only [T]
    rw [hT_eq, decTailTr_eq_kg, skippedKeyUsedB_decTailTr, hsu_pre, receiverKeyUsedB_decTailTr, hru_pre]
    simp only [hsinfo_ne, false_and, decide_false, Bool.or_false]; exact ⟨hsu_q, hru_q⟩
  have hbf' : SkippedInstallByteFreshKg interp S g T := by
    intro s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog0 hst0 hrc0 c_m hc_m
    have hlog_log : tr_log.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0 := by
      dsimp only [T] at hlog0; rw [hT_eq] at hlog0
      rw [DY.Trace.EventLoggedAt_eq_1] at hlog0 ⊢
      unfold Symbolic.Swarm.CREF.TR.RecvDec.decTailTr at hlog0; dsimp only at hlog0
      rw [at?_append_non_entry _ _ rfl] at hlog0
      have htr_log_def : Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
          (st1.sessionInfo c.party) pkL c_c.rIdx stateIdx c_c.chainKey c_c.index jCount tr_pre = tr_log := rfl
      rw [htr_log_def] at hlog0
      have hlt2 : i0 < tr_log.length + 2 := by
        have := at?_eq_some_lt_length_kg hlog0; simp only [append_length_kg] at this; omega
      by_cases h1 : i0 = tr_log.length + 1
      · subst h1
        have hlen1 : (tr_log.append (⟨Received c.party st1.peer pkL ctr ptTerm⟩ :
            Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).length = tr_log.length + 1 := by simp only [append_length_kg]
        rw [← hlen1, at?_append_length_kg] at hlog0; cases hlog0
      · rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length_kg]; omega)] at hlog0
        by_cases h0 : i0 = tr_log.length
        · subst h0; rw [at?_append_length_kg] at hlog0; cases hlog0
        · rwa [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by omega)] at hlog0
    rcases (Symbolic.Swarm.CREF.TR.eventLoggedAt_logSkippedKeysTr_iff
        (st1.sessionInfo c.party) pkL c_c.rIdx stateIdx c_c.chainKey c_c.index jCount tr_pre _ i0).mp hlog_log with
        hpre_log | ⟨_, _, _, heq_ev⟩
    · have hlog1 := hlog_pre_back _ _ _ _ _ _ _ hpre_log
      have hsrc_lt := skippedKeySrcLt_runTraceN_kg ks ss_pre s0 pk0 n0 seed0 rIdx0 src0 i0 hlog1
      have hst1 : (tr₁.at? src0 : Option StEntry) = some ⟨⟨p0, st0⟩⟩ := by
        rwa [hst_lt src0 (Nat.lt_of_lt_of_le hsrc_lt htr_le_k)] at hst0
      exact ctx.hi.chist.2.2.1 s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog1 hst1 hrc0 c_m hc_m
    · injection heq_ev with _ hpk0 _ _ _ hsrc0; subst pk0; subst src0
      have hat_old := at?_eq_some_of_getLocalState_some ctx.hst_old
      rw [hst_lt stateIdx (Nat.lt_of_lt_of_le (at?_eq_some_lt_length_kg hat_old) htr_le_k), hat_old] at hst0
      injection hst0 with h1; injection h1 with h2; injection h2 with _ hst0_eq; subst hst0_eq
      exact hnew_bf c0 hrc0 c_m hc_m
  exact stepInvAtKg_of_dec_step_kg ctx habk_eq hle hT_len htr_le_k hnon_pq hnon_comp hst_lt hst_k
    hsinfo1 hinit1 hns_le hmk_ev hrel' hsk_new' hks' hnd' hsk_other hok' hbf'

private theorem stepInvAtKg_decSkipped_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step} {s_step : DY.Libsignal.Composed.Refinement.Step}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    {peer : CryptoVerification.SignalSession.Address} {out : HwBytes} {files : DirectorySnapshot}
    {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes} {st₀ : TRState} {stateIdx skIdx rIdx srcIdx : Nat}
    {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {ctr : UInt32}
    {their : PublicKey} {counter : BitVec 32} {mkGen : MessageKeyGenerator}
    {r2 : RatchetState} {newPqrState : HwBytes}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (hs_new_eq : s_new = { s_old with
        state := { s_old.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none })
    (hRel_tr : Symbolic.Swarm.CREF.TR.TRSkippedRIdxChainRel (runTraceN ks ss_pre) c.party st₀)
    (hT_eq : runTraceN ks (ss_pre ++ [s_step]) = decSkippedTr (runTraceN ks ss_pre) c.party stateIdx skIdx rIdx srcIdx
        st₀ pk seed key pqSalt ptTerm spqr' ctr)
    (hsk_at : ((runTraceN ks ss_pre).at? skIdx : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
      some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo c.party) pk ctr seed rIdx srcIdx⟩)
    (hTake : exec (CryptoGames.LibsignalSession.RatchetState.takeSkippedKey their counter)
      (ratchetStateOf s_old.state) = (.ok (some mkGen), r2))
    (hctr_eq : ctr = UInt32.ofBitVec counter) (hpk_ser_eq : serializedKey
      (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pk) = their.serialize)
    (hspqr_gam : gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g spqr' = newPqrState) :
    StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files)
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])
      accepted := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr₁ := runTraceN ks ss_pre
  let T := runTraceN ks (ss_pre ++ [s_step])
  let st' : TRState := { st₀ with spqr := spqr' }
  let k := tr₁.length + 4
  have hle : tr₁ ≤ T := by
    dsimp only [T]; rw [hT_eq]; unfold decSkippedTr; dsimp only
    exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))
  have hT_len : T.length = k + 1 := by
    dsimp only [T, k]; rw [hT_eq, Symbolic.Swarm.CREF.TR.RecvDec.decSkippedTr_length]
  have hnon_pq : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) := fun i => by
    dsimp only [T]; rw [hT_eq]; unfold decSkippedTr; dsimp only
    repeat rw [at?_append_non_entry _ _ rfl]
  have hnon_comp : ∀ i, (T.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) := fun i => by
    dsimp only [T]; rw [hT_eq]; unfold decSkippedTr; dsimp only
    repeat rw [at?_append_non_entry _ _ rfl]
  have hst_lt : ∀ i, i < k → (T.at? i : Option StEntry) = (tr₁.at? i : Option StEntry) := fun i hi_lt => by
    dsimp only [T]; rw [hT_eq]; unfold decSkippedTr; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _
      (by simp only [append_length_kg]; dsimp only [k] at hi_lt; exact hi_lt)]
    repeat rw [at?_append_non_entry _ _ rfl]
  have hst_k : (T.at? k : Option StEntry) = some ⟨⟨c.party, st'⟩⟩ := by
    dsimp only [T]; rw [hT_eq]; unfold decSkippedTr; dsimp only
    have hlen4 : (((((tr₁.append (⟨key⟩ : DY.Network.ExecEntryT)).append
        (⟨SkippedKeyUsed (st₀.sessionInfo c.party) skIdx⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).append
        (⟨Received c.party st₀.peer pk ctr ptTerm⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).append
        (⟨MessageKey (st₀.sessionInfo c.party) .receiver seed pqSalt ctr rIdx stateIdx⟩ :
          Symbolic.Swarm.CREF.TR.RecvDec.TREntry))).length = k := by simp only [append_length_kg, k]
    rw [← hlen4]; exact at?_append_length_kg _ _
  have hmk_ev : ∃ i_mk seed' pqSalt' n' rIdx' pIdx', i_mk < k ∧
      T.EventLoggedAt (MessageKey (st'.sessionInfo c.party) .receiver seed' pqSalt' n' rIdx' pIdx') i_mk := by
    refine ⟨tr₁.length + 3, seed, pqSalt, ctr, rIdx, stateIdx, by dsimp only [k]; omega, ?_⟩
    dsimp only [T]; rw [hT_eq, DY.Trace.EventLoggedAt_eq_1]; unfold decSkippedTr; dsimp only
    rw [at?_append_non_entry _ _ rfl]
    have hlen3 : (((tr₁.append (⟨key⟩ : DY.Network.ExecEntryT)).append
        (⟨SkippedKeyUsed (st₀.sessionInfo c.party) skIdx⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).append
        (⟨Received c.party st₀.peer pk ctr ptTerm⟩ :
          Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).length = tr₁.length + 3 := by simp only [append_length_kg]
    rw [← hlen3]; exact at?_append_length_kg _ _
  have hrel' : StateRel interp S g st' (sessionToRecordRec s_new) :=
    hs_new_eq ▸ (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.stateRel_of_takeSkippedKey_tr_g1
      interp S g ctx.hrel₀ hTake hspqr_gam).2
  have hnd' := hs_new_eq ▸ Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.nodup_and_lt_of_takeSkippedKey_tr_g1
    (newPqrState := newPqrState) hTake ctx.hnd₀
  have hks' : TRKeyShape interp S g st' :=
    (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.trKeyShape_with_spqr_g1 interp S g st₀ spqr').mpr ctx.hks₀
  have hsk_new' : ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k,
          T.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st'.sessionInfo c.party) pk_k
            (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.skippedKeyUsedB T skIdx_k ∧
          !DY.Libsignal.TripleRatchet.receiverKeyUsedB T (st'.sessionInfo c.party) seed_k
            (UInt32.ofBitVec k_m.1) rIdx_k ∧
          gamma interp S g seed_k = k_m.2 ∧
          c_k.senderRatchetKey = serializedKey (gamma interp S g pk_k) ∧
          (findRecvChain st'.toDRState.recv pk_k).isSome = true := by
    obtain ⟨ci, ch, idx, _, hch, hsrk_ch, _, hmk_at, hmk_ctr, _, hr2, _⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
    intro c_k hc_k k_m hk_m
    rw [hs_new_eq] at hc_k
    simp only [sessionToRecordRec, sessionToSessionRec, hr2, ratchetStateOf, List.mem_map] at hc_k
    obtain ⟨rc, hrc_mem, rfl⟩ := hc_k
    have hch_len : ci < s_old.state.receiverChains.length := (List.getElem?_eq_some_iff.mp hch).1
    have ⟨c_old, hc_old_mem, hsrk_eq, hk_old_mem, hne_pair⟩ :
        ∃ c_old ∈ (sessionToRecordRec s_old).current.receiverChains,
          c_old.senderRatchetKey = (receiverChainToChainRec rc).senderRatchetKey ∧
          k_m ∈ c_old.messageKeys ∧
          ¬ ((receiverChainToChainRec rc).senderRatchetKey = their.serialize ∧ k_m.1 = counter) := by
      obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hrc_mem
      rw [List.length_set] at hj_len
      by_cases hji : j = ci
      · subst hji; rw [List.getElem_set_self] at hj_eq; subst hj_eq
        refine ⟨receiverChainToChainRec ch, List.mem_map_of_mem (List.mem_of_getElem? hch), rfl, ?_, ?_⟩
        · obtain ⟨mk0, hmk0, rfl⟩ := List.mem_map.mp hk_m
          exact List.mem_map.mpr ⟨mk0, List.mem_of_mem_eraseIdx hmk0, rfl⟩
        · rintro ⟨_, hk_ctr⟩
          obtain ⟨mk0, hmk0, hkm_eq⟩ := List.mem_map.mp hk_m
          have hmk0_ctr : mk0.counter = counter := (congrArg Prod.fst hkm_eq).trans hk_ctr
          have hnd_mk : (ch.messageKeys.map CryptoGames.LibsignalSession.MessageKeyGenerator.counter).Nodup := by
            simpa [receiverChainToChainRec, List.map_map, Function.comp_def] using
              ctx.hnd₀.2.1 _ (List.mem_map_of_mem (List.mem_of_getElem? hch))
          have hidx_lt : idx < ch.messageKeys.length := (List.getElem?_eq_some_iff.mp hmk_at).1
          have hidx_eq : ch.messageKeys[idx] = mkGen := (List.getElem?_eq_some_iff.mp hmk_at).2
          have hmem_map : counter ∈ (ch.messageKeys.map CryptoGames.LibsignalSession.MessageKeyGenerator.counter).eraseIdx idx := by
            rw [List.eraseIdx_map, ← hmk0_ctr]; exact List.mem_map_of_mem hmk0
          obtain ⟨j', hj'_lt, hj'_eq⟩ := List.getElem_of_mem hmem_map
          rw [List.length_eraseIdx_of_lt (by rw [List.length_map]; exact hidx_lt), List.length_map] at hj'_lt
          by_cases hlt_idx : j' < idx
          · simp only [List.getElem_eraseIdx, hlt_idx, ↓reduceDIte] at hj'_eq
            have hjeq : j' = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_mk)
              (a₁ := ⟨j', by rw [List.length_map]; omega⟩) (a₂ := ⟨idx, by rw [List.length_map]; exact hidx_lt⟩)
              (by dsimp only; rw [hj'_eq, List.getElem_map, hidx_eq, hmk_ctr]))
            omega
          · simp only [List.getElem_eraseIdx, hlt_idx, ↓reduceDIte] at hj'_eq
            have hjeq : j' + 1 = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_mk)
              (a₁ := ⟨j' + 1, by rw [List.length_map]; omega⟩) (a₂ := ⟨idx, by rw [List.length_map]; exact hidx_lt⟩)
              (by dsimp only; rw [hj'_eq, List.getElem_map, hidx_eq, hmk_ctr]))
            omega
      · rw [List.getElem_set_ne (Ne.symm hji)] at hj_eq
        refine ⟨receiverChainToChainRec rc, List.mem_map_of_mem (hj_eq ▸ List.getElem_mem hj_len), rfl, hk_m, ?_⟩
        rintro ⟨hsrk_rc, _⟩
        have hnd_srk : (s_old.state.receiverChains.map (fun r => r.senderRatchetKey.serialize)).Nodup := by
          simpa [sessionToRecordRec, sessionToSessionRec,
            receiverChainToChainRec, Function.comp_def, List.map_map] using ctx.hnd₀.1
        have hch_get : s_old.state.receiverChains[ci] = ch := (List.getElem?_eq_some_iff.mp hch).2
        have hjj := (List.nodup_iff_injective_getElem.mp hnd_srk)
          (a₁ := ⟨j, by rw [List.length_map]; exact hj_len⟩) (a₂ := ⟨ci, by rw [List.length_map]; exact hch_len⟩)
          (by dsimp only; rw [List.getElem_map, List.getElem_map, hj_eq, hch_get]
              exact hsrk_rc.trans (congrArg PublicKey.serialize hsrk_ch).symm)
        exact hji (congrArg Fin.val hjj)
    obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hsrk, hfind⟩ :=
      ctx.hsk_inv₀ c_old hc_old_mem k_m hk_old_mem
    have hne_triple : ¬ (seed = seed_k ∧ ctr = UInt32.ofBitVec k_m.1 ∧ rIdx = rIdx_k) := by
      rintro ⟨_, hctr_k, hrIdx_k⟩
      apply hne_pair; refine ⟨?_, (congrArg UInt32.toBitVec (hctr_eq.symm.trans hctr_k)).symm⟩
      have hlog_s : tr₁.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
          (st₀.sessionInfo c.party) pk ctr seed rIdx srcIdx) skIdx := by rw [DY.Trace.EventLoggedAt_eq_1]; exact hsk_at
      have hpk_eq : pk = pk_k := hRel_tr.1 _ _ _ _ _ _ _ _ _ _ _ hlog_s (hrIdx_k ▸ hlog)
      rw [← hsrk_eq, hsrk, ← hpk_eq, hpk_ser_eq]
    have hres := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_hsk'_decSkipped
      (stateIdx := stateIdx) (key := key) (pqSalt := pqSalt) (ptTerm := ptTerm) (spqr' := spqr')
      hsk_at hlog hsu hru hgam (hsrk_eq.symm.trans hsrk) hfind hne_triple
    dsimp only [T]; rw [hT_eq]
    exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hres.1, hres.2.1, hres.2.2.1,
      hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩
  have hsk_other : ∀ {q : Participant} {st_q : TRState} {pk_q seed_q : DY.Bytes} {n_q : UInt32}
      {rIdx_q srcIdx_q skIdx_q : Nat}, q ≠ c.party →
      tr₁.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st_q.sessionInfo q) pk_q n_q seed_q
        rIdx_q srcIdx_q) skIdx_q →
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB tr₁ skIdx_q →
      !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr₁ (st_q.sessionInfo q) seed_q n_q rIdx_q →
      !DY.Libsignal.TripleRatchet.skippedKeyUsedB T skIdx_q ∧
      !DY.Libsignal.TripleRatchet.receiverKeyUsedB T (st_q.sessionInfo q) seed_q n_q rIdx_q := by
    intro q st_q pk_q seed_q n_q rIdx_q srcIdx_q skIdx_q hq_ne hlog_q hsu_q hru_q
    have hsinfo_ne : st₀.sessionInfo c.party ≠ st_q.sessionInfo q := fun heq =>
      hq_ne (congrArg DY.Libsignal.TripleRatchet.SessionInfo.me heq).symm
    have hsk_ne : skIdx ≠ skIdx_q := fun heq => by
      subst heq; rw [DY.Trace.EventLoggedAt_eq_1, hsk_at] at hlog_q
      injection hlog_q with h1; injection h1 with h2; injection h2 with hsi; exact hsinfo_ne hsi
    dsimp only [T]
    rw [hT_eq, Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.skippedKeyUsedB_decSkippedTr_g1,
      Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.receiverKeyUsedB_decSkippedTr_g1]
    simp only [beq_false_of_ne hsk_ne, hsinfo_ne, false_and, decide_false, Bool.or_false]
    exact ⟨hsu_q, hru_q⟩
  have hok' : RecRecvRkOk (sessionToRecordRec s_new) :=
    recRecvRkOk_of_stateRel hrel' fun c_r hc_r =>
      have hst₀_avail := mem_availableStatesKeygen_of_getLocalState_kg ctx.hst_old
      ⟨ctx.hi.chist.1 st₀ hst₀_avail c_r hc_r, ctx.hi.chist.2.1 st₀ hst₀_avail c_r hc_r⟩
  have hbf' : SkippedInstallByteFreshKg interp S g T := by
    intro s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog0 hst0 hrc0 c_m hc_m
    have hlog1 : tr₁.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0 := by
      dsimp only [T] at hlog0; rw [hT_eq] at hlog0
      rw [DY.Trace.EventLoggedAt_eq_1] at hlog0 ⊢
      unfold decSkippedTr at hlog0; dsimp only at hlog0
      rw [at?_append_non_entry _ _ rfl] at hlog0
      by_cases hi_lt : i0 < tr₁.length
      · have hi_lt' : i0 < (runTraceN ks ss_pre).length := hi_lt
        rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length_kg]; omega),
          Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length_kg]; omega),
          Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length_kg]; omega),
          at?_append_non_entry _ _ rfl] at hlog0
        exact hlog0
      · exfalso
        have hlt_T0 : i0 < tr₁.length + 4 := by
          have := at?_eq_some_lt_length_kg hlog0; simp only [append_length_kg] at this; omega
        have hstep_ne : ∀ (trA : ExecTrace) (evA : TREvent),
            (∀ s' pk' n' sd' ri' sr', evA ≠ .SkippedKeyStored s' pk' n' sd' ri' sr') →
            ((trA.append (⟨evA⟩ : Symbolic.Swarm.CREF.TR.RecvDec.TREntry)).at? i0 :
              Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
              some ⟨.SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0⟩ →
            (trA.at? i0 : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
              some ⟨.SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0⟩ := fun trA evA hne h => by
          have hlt := at?_eq_some_lt_length_kg h; simp only [append_length_kg] at hlt
          by_cases he : i0 = trA.length
          · subst he; rw [at?_append_length_kg] at h; injection h with h1; injection h1 with h2
            exact False.elim (hne _ _ _ _ _ _ h2)
          · rwa [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by omega)] at h
        have h1 := hstep_ne _ _ (fun _ _ _ _ _ _ h => by cases h)
          (hstep_ne _ _ (fun _ _ _ _ _ _ h => by cases h)
            (hstep_ne _ _ (fun _ _ _ _ _ _ h => by cases h) hlog0))
        rw [at?_append_non_entry _ _ rfl, at?_eq_none_of_le tr₁ (Nat.le_of_not_lt hi_lt)] at h1; cases h1
    have hsrc_lt := skippedKeySrcLt_runTraceN_kg ks ss_pre s0 pk0 n0 seed0 rIdx0 src0 i0 hlog1
    have hst1 : (tr₁.at? src0 : Option StEntry) = some ⟨⟨p0, st0⟩⟩ := by
      rwa [hst_lt src0 (by dsimp only [k, tr₁] at hsrc_lt ⊢; omega)] at hst0
    exact ctx.hi.chist.2.2.1 s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog1 hst1 hrc0 c_m hc_m
  exact stepInvAtKg_of_dec_step_kg ctx (by rw [hs_new_eq]) hle hT_len (by dsimp only [k, tr₁]; omega)
    hnon_pq hnon_comp hst_lt hst_k rfl rfl (Nat.le_refl _) hmk_ev hrel' hsk_new' hks' hnd' hsk_other hok' hbf'

private theorem stepInvAtKg_decNoRatchet_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step} {s_step : DY.Libsignal.Composed.Refinement.Step}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    {peer : CryptoVerification.SignalSession.Address} {out : HwBytes} {files : DirectorySnapshot}
    {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes} {st₀ : TRState} {stateIdx : Nat}
    {c_s c' : RecvChain} {pkL seed key pqSalt ptTerm spqr' : DY.Bytes} {ctr : UInt32}
    {their : PublicKey} {counter : BitVec 32}
    {ck ck_adv ck_next : ChainKey} {r_adv r2 : RatchetState} {newPqrState : HwBytes}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (hreach : (runTraceN ks ss_pre).Reachable reachability) (hF : Symbolic.Swarm.CREF.TR.TRRecvCountersFresh
      (runTraceN ks ss_pre) c.party st₀)
    (hs_new_eq : s_new = { s_old with
        state := { s_old.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none })
    (hT_eq : runTraceN ks (ss_pre ++ [s_step]) = Symbolic.Swarm.CREF.TR.RecvDec.decTailTr
        ((runTraceN ks ss_pre).append (⟨key⟩ : DY.Network.ExecEntryT))
        c.party stateIdx st₀ c_s c' pkL seed pqSalt ptTerm spqr' ctr)
    (hfind_s : findRecvChain st₀.recv pkL = some c_s) (hcons_s : consumeMessageKey c_s ctr = some (seed, c'))
    (hFind : (ratchetStateOf s_old.state).findReceiverChainKey their = .ok (some ck))
    (hNotLt : ¬ (counter < ck.index)) (hJump : (counter - ck.index).toNat ≤ maxForwardJumps) (hAdv : exec
      (advanceChain (sha256CompressFunction interp)
        their counter (counter - ck.index).toNat ck) (ratchetStateOf s_old.state) = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (sha256CompressFunction interp) = .ok ck_next) (hSet : exec
      (setReceiverChainKey their ck_next) r_adv = (.ok (), r2))
    (hctr_eq : ctr = UInt32.ofBitVec counter) (hpk_gam : their.bytes.toList =
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pkL)
    (hspqr_gam : gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g spqr' = newPqrState) :
    StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files)
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])
      accepted := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr₁ := runTraceN ks ss_pre
  let tr_pre := tr₁.append (⟨key⟩ : DY.Network.ExecEntryT)
  let T := runTraceN ks (ss_pre ++ [s_step])
  let st' : TRState := { st₀ with recv := setRecvChain st₀.recv c', spqr := spqr' }
  have hst₀_avail := mem_availableStatesKeygen_of_getLocalState_kg ctx.hst_old
  have hnodup_st₀ : (st₀.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup :=
    List.Nodup.of_map (fun x => gamma interp S g x) (by rw [List.map_map]; exact ctx.hi.chist.2.2.2 st₀ hst₀_avail)
  obtain ⟨ci, ch, c_c, mks', seed_c, c_c', hch, hc_c_get, _, hsrk_c, htheir_c, _, _,
      hcons_c, _, _, _, _, hR2Eq, hrel_ex, hMksSub⟩ :=
    stateRel_and_consumeMessageKey_of_existing_tr interp S g
      ctx.hrel₀ hnodup_st₀ (rk_and_recvCk_len_of_stateRel_kg ctx.hrel₀).2 hspqr_gam hFind hNotLt hJump hAdv hNext hSet
  have hc_s_mem : c_s ∈ st₀.recv := by
    unfold findRecvChain at hfind_s; exact List.mem_of_find?_eq_some hfind_s
  have hc_s_rk : c_s.ratchetKey = pkL := by
    unfold findRecvChain at hfind_s
    have h := List.find?_some hfind_s; exact beq_iff_eq.mp h
  have hc_c_mem : c_c ∈ st₀.recv := List.mem_of_getElem? hc_c_get
  have hc_eq : c_c = c_s := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_recvChain_eq_of_gamma
    ctx.hrel₀ ctx.hnd₀.1 hc_c_mem hc_s_mem (by
      have h1 : their.bytes.toList = gamma interp S g c_c.ratchetKey := by
        rw [htheir_c]; exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _
          (ctx.hi.chist.1 st₀ hst₀_avail c_c hc_c_mem)
      rw [← h1, hpk_gam, hc_s_rk])
  subst c_c
  have hcons_eq : (seed_c, c_c') = (seed, c') := Option.some.inj ((hctr_eq ▸ hcons_c).symm.trans hcons_s)
  injection hcons_eq with hseed_eq hc'_eq; subst seed_c; subst c_c'
  have hrel' : StateRel interp S g st' (sessionToRecordRec s_new) := by
    have hrec_eq : sessionToRecordRec s_new = sessionToRecordRec
          { s_old with state := { s_old.state with receiverChains := r2.receiverChains, pqRatchetState := newPqrState } } := by
      rw [hs_new_eq, hR2Eq]; rfl
    rw [hrec_eq]; exact hrel_ex
  have hnd' : ((sessionToRecordRec s_new).current.receiverChains.map
        DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup ∧
      (∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains,
        ∀ k_m ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k_m.1 < ck.1 :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.nodup_and_lt_of_existing_tr
      hFind hNotLt hAdv hNext hSet (by rw [hs_new_eq]) ctx.hnd₀
  have hks' := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.trKeyShape_setRecvChain_spqr ctx.hks₀ c' spqr'
  have hsk_new' : ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k,
          T.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st'.sessionInfo c.party) pk_k
            (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.skippedKeyUsedB T skIdx_k ∧
          !DY.Libsignal.TripleRatchet.receiverKeyUsedB T (st'.sessionInfo c.party) seed_k
            (UInt32.ofBitVec k_m.1) rIdx_k ∧
          gamma interp S g seed_k = k_m.2 ∧
          c_k.senderRatchetKey = serializedKey (gamma interp S g pk_k) ∧
          (findRecvChain st'.toDRState.recv pk_k).isSome = true := by
    intro c_k hc_k k_m hk_m
    have hIdxLe : c_s.index ≤ ctr := by
      unfold consumeMessageKey at hcons_s
      split_ifs at hcons_s with hlt; rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hlt; omega
    have hSub : (∃ c_old ∈ (sessionToRecordRec s_old).current.receiverChains,
        c_old.senderRatchetKey = c_k.senderRatchetKey ∧ k_m ∈ c_old.messageKeys) ∨
        (c_k.senderRatchetKey = serializedKey (gamma interp S g pkL) ∧ ∃ j < ctr.toNat - c_s.index.toNat,
            UInt32.ofBitVec k_m.1 = c_s.index + UInt32.ofNat j ∧ UInt32.ofBitVec k_m.1 ≠ ctr ∧
            k_m.2 = gamma interp S g (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt c_s.chainKey j)).2) := by
      rw [hs_new_eq] at hc_k
      simp only [sessionToRecordRec, sessionToSessionRec, hR2Eq, ratchetStateOf, List.mem_map] at hc_k
      obtain ⟨rc, hrc_mem, rfl⟩ := hc_k
      rcases CryptoVerification.SessionModel.AdvanceAndFrame.mem_set_or s_old.state.receiverChains ci
          { ch with chainKey := some ck_next, messageKeys := mks' } rc hrc_mem with rfl | hrc_old
      · obtain ⟨mk0, hmk0, rfl⟩ := List.mem_map.mp hk_m
        rcases hMksSub mk0 hmk0 with hold_mk | ⟨j, hjLt, _, hjU32, hjNe, hjSeed, _⟩
        · exact Or.inl ⟨receiverChainToChainRec ch, List.mem_map_of_mem (List.mem_of_getElem? hch), rfl,
            List.mem_map_of_mem (f := fun m : MessageKeyGenerator => (m.counter, m.seed)) hold_mk⟩
        · exact Or.inr ⟨by show ch.senderRatchetKey.serialize = _; rw [hsrk_c, PublicKey.serialize, hpk_gam]; rfl,
            j, hctr_eq ▸ hjLt, hjU32, hctr_eq ▸ hjNe, hjSeed⟩
      · exact Or.inl ⟨receiverChainToChainRec rc, List.mem_map_of_mem hrc_old, rfl, hk_m⟩
    dsimp only [T]; rw [hT_eq, decTailTr_eq_kg]
    rcases hSub with ⟨c_old, hc_old, hsrkEq, hk_old⟩ | ⟨hlinkNew, j, hjLt, hjU32, hjNe, hjSeed⟩
    · obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hlink, hfind_k⟩ :=
        ctx.hsk_inv₀ c_old hc_old k_m hk_old
      have hlt_pre : skIdx_k < tr_pre.length := by
        have hlt_tr : skIdx_k < tr₁.length := at?_eq_some_lt_length_kg (by rwa [DY.Trace.EventLoggedAt_eq_1] at hlog)
        simp only [tr_pre, append_length_kg]; omega
      have hne_cnt : ¬ (seed = seed_k ∧ ctr = UInt32.ofBitVec k_m.1 ∧ c_s.rIdx = rIdx_k) :=
        Symbolic.Swarm.CREF.CliPure.TR.not_consumed_of_skippedKeyStored_tr hF hc_s_mem hIdxLe hlog
      refine ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, ?_, ?_, ?_, hgam, hsrkEq.symm.trans hlink, ?_⟩
      · rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.eventLoggedAt_decTailTr_lt _ _ _ _ _ _ _ _ _ _ _ _ hlt_pre,
          Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.eventLoggedAt_append_non_tr_a2 _ _ rfl]; exact hlog
      · rw [skippedKeyUsedB_decTailTr, skippedKeyUsedB_append_non_tr_a2 _ _ rfl]; exact hsu
      · rw [receiverKeyUsedB_decTailTr, receiverKeyUsedB_append_non_tr_a2 _ _ rfl]
        simp only [hne_cnt, and_false, decide_false, Bool.or_false]; exact hru
      · dsimp only [st']; rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.findRecvChain_setRecvChain_isSome]; exact hfind_k
    · refine ⟨pkL, c_s.rIdx, stateIdx, tr_pre.length + j,
        (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt c_s.chainKey j)).2,
        ?_, ?_, ?_, hjSeed.symm, hlinkNew, ?_⟩
      · rw [hjU32]
        exact Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.hsk'_decTailTr_of_new_exact_tr
          tr_pre c.party stateIdx st₀ c_s c' pkL seed pqSalt ptTerm spqr' ctr hjLt
      · have hge : (runTraceN ks ss_pre).length ≤ tr_pre.length + j := by
          simp only [tr_pre, tr₁, append_length_kg]; omega
        rw [skippedKeyUsedB_decTailTr, skippedKeyUsedB_append_non_tr_a2 _ _ rfl,
          Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.skippedKeyUsedB_of_ge_length_tr hreach hge]; rfl
      · rw [receiverKeyUsedB_decTailTr]
        have hne_ctr : ¬ (ctr = UInt32.ofBitVec k_m.1) := fun h => hjNe h.symm
        simp only [hne_ctr, false_and, and_false, decide_false, Bool.or_false]
        rw [receiverKeyUsedB_append_non_tr_a2 _ _ rfl]
        have hge_idx : c_s.index ≤ UInt32.ofBitVec k_m.1 := by
          rw [hjU32, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_ofNat']
          have hctr_lt : ctr.toNat < 2 ^ 32 := ctr.toBitVec.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [show st'.sessionInfo c.party = st₀.sessionInfo c.party from rfl,
          Symbolic.Swarm.CREF.CliPure.TR.receiverKeyUsedB_false_of_ge_tr hF hc_s_mem _ hge_idx]; rfl
      · dsimp only [st']; rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.findRecvChain_setRecvChain_isSome]
        exact List.find?_isSome.mpr ⟨c_s, hc_s_mem, beq_iff_eq.mpr hc_s_rk⟩
  have hok' : RecRecvRkOk (sessionToRecordRec s_new) :=
    recRecvRkOk_of_stateRel hrel' fun c_r hc_r => by
      rcases Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.mem_setRecvChain_tr hc_r with hc_eq | hold
      · rw [hc_eq, Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c_s c' ctr seed hcons_s]
        exact ⟨ctx.hi.chist.1 st₀ hst₀_avail c_s hc_s_mem, ctx.hi.chist.2.1 st₀ hst₀_avail c_s hc_s_mem⟩
      · exact ⟨ctx.hi.chist.1 st₀ hst₀_avail c_r hold, ctx.hi.chist.2.1 st₀ hst₀_avail c_r hold⟩
  exact stepInvAtKg_decTailTr_kg ctx (by rw [hs_new_eq]) hT_eq rfl rfl (Nat.le_refl _) (DY.Trace.append_le _ _)
    (fun i => at?_append_non_entry _ _ rfl i) (fun i => at?_append_non_entry _ _ rfl i)
    (fun i => at?_append_non_entry _ _ rfl i) (fun idx => skippedKeyUsedB_append_non_tr_a2 _ _ rfl idx)
    (fun s0 sd n0 r0 => receiverKeyUsedB_append_non_tr_a2 _ _ rfl s0 sd n0 r0)
    (fun _ _ _ _ _ _ _ h => by rwa [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.eventLoggedAt_append_non_tr_a2 _ _ rfl] at h)
    (fun c0 hrc0 => by rw [Symbolic.Swarm.CREF.CliPure.TR.recvChainFor_eq_some_false_of_findRecvChain_some hfind_s] at hrc0; cases hrc0)
    hrel' hsk_new' hks' hnd' hok'

private theorem stepInvAtKg_decRatchet_kg {interp : ExternInterpretation} (hEq : ExternCryptoLawsHold interp)
    {ks : KeygenSetup} {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step}
    {s_step : DY.Libsignal.Composed.Refinement.Step} {t : CliTurnKg} {evs₁ : List CliEventKg}
    {accepted : List HwBytes} {c : CliCallKg} {peer : CryptoVerification.SignalSession.Address}
    {out : HwBytes} {files : DirectorySnapshot} {stB_pre : PqParty} {peerId' : Option IdentityKey}
    {x : RecordExtras} {g' : GhostState HwBytes} {s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {st₀ : TRState} {stateIdx : Nat} {c' : RecvChain} {pkL seed key pqSalt ptTerm spqr' : DY.Bytes} {ctr : UInt32}
    {their : PublicKey} {counter : BitVec 32}
    {ck_r ck_adv ck_next : ChainKey} {r1 r_adv r2 : RatchetState} {newPqrState : HwBytes}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (hreach : (runTraceN ks ss_pre).Reachable reachability) (hF : Symbolic.Swarm.CREF.TR.TRRecvCountersFresh
      (runTraceN ks ss_pre) c.party st₀)
    (hs_new_eq : s_new = { s_old with
        state := { s_old.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none })
    (hT_eq : runTraceN ks (ss_pre ++ [s_step]) = Symbolic.Swarm.CREF.TR.RecvDec.decTailTr (decRatchetPreTr
          (runTraceN ks ss_pre) c.party
          (trDhRatchetState st₀ pkL (runTraceN ks ss_pre).length).1 pkL key)
        c.party stateIdx
        (trDhRatchetState st₀ pkL (runTraceN ks ss_pre).length).1
        (trDhRatchetState st₀ pkL (runTraceN ks ss_pre).length).2
        c' pkL seed pqSalt ptTerm spqr' ctr)
    (hcons_s : consumeMessageKey (trDhRatchetState st₀ pkL (runTraceN ks ss_pre).length).2 ctr = some (seed, c'))
    (hFindNone : (ratchetStateOf s_old.state).findReceiverChainKey their = .ok none) (hDh : exec
      (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep (cryptoOf' (interpOfParams interp realPEParams)) their
        (bytesToKey32 c.coins))
      (ratchetStateOf s_old.state) = (.ok ck_r, r1))
    (hNotLt : ¬ (counter < ck_r.index)) (hJump : (counter - ck_r.index).toNat ≤ maxForwardJumps) (hAdv : exec
      (advanceChain (sha256CompressFunction interp)
        their counter (counter - ck_r.index).toNat ck_r) r1 = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (sha256CompressFunction interp) = .ok ck_next) (hSet : exec
      (setReceiverChainKey their ck_next) r_adv = (.ok (), r2))
    (hcoins_len : c.coins.length = 32) (hrng_eq : g.σ (runTraceN ks ss_pre).length 32 = c.coins)
    (hctr_eq : ctr = UInt32.ofBitVec counter) (hpk_gam : their.bytes.toList =
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pkL)
    (hspqr_gam : gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g spqr' = newPqrState) :
    StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files)
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])
      accepted := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr₁ := runTraceN ks ss_pre
  let st1 := (trDhRatchetState st₀ pkL tr₁.length).1
  let c_r := (trDhRatchetState st₀ pkL tr₁.length).2
  let tr_pre := decRatchetPreTr tr₁ c.party st1 pkL key
  let T := runTraceN ks (ss_pre ++ [s_step])
  let st' : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
  have hst₀_avail := mem_availableStatesKeygen_of_getLocalState_kg ctx.hst_old
  obtain ⟨hrk_len₀, hck_len₀⟩ := rk_and_recvCk_len_of_stateRel_kg ctx.hrel₀
  have hpk_len : (gamma interp S g pkL).length = 32 := by rw [← hpk_gam]; exact their.bytes.2
  have htheir_vec : their = ⟨CryptoGames.Ratchet.LibsignalInst.vec32 (gamma interp S g pkL)⟩ := by
    have h1 : their.bytes.toList = (DY.Libsignal.Composed.Refinement.vec32 (gamma interp S g pkL)).toList := by
      rw [Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hpk_len]; exact hpk_gam
    rcases their with ⟨⟨l, hl⟩⟩; congr 1; apply Subtype.ext; exact h1
  have hDh' : exec (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep (Proofs.libsignal.Hooks2.cryptoOf' interp)
        their (pinCoins (some c.coins)))
      (ratchetStateOf s_old.state) = (.ok ck_r, r1) := by
    have hpin : pinCoins (some c.coins) = bytesToKey32 c.coins := by
      dsimp only [pinCoins, Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hpin]; exact hDh
  obtain ⟨_, mks', seed_c, c_c', hcons_c, _, _, _, _, _, _, hR2Eq, hrel_dh, hR2Mem, hMksSub⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interp S g hEq
      (E := fun _ b => b) (D := fun _ b => b)
      ctx.hrel₀ hrk_len₀ ctx.hks₀.1 hck_len₀ htheir_vec hpk_len hrng_eq hcoins_len hspqr_gam
      hFindNone hDh' hNotLt hJump hAdv hNext hSet
  have hcons_eq : (seed_c, c_c') = (seed, c') := Option.some.inj ((hctr_eq ▸ hcons_c).symm.trans hcons_s)
  injection hcons_eq with hseed_eq hc'_eq; subst seed_c; subst c_c'
  have hrel' : StateRel interp S g st' (sessionToRecordRec s_new) := hs_new_eq ▸ hrel_dh
  have hnd' : ((sessionToRecordRec s_new).current.receiverChains.map
        DY.Libsignal.Rust.ChainRec.senderRatchetKey).Nodup ∧
      (∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains,
        ∀ k_m ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k_m.1 < ck.1 :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.nodup_and_lt_of_dhRatchetStep_tr
      hFindNone hDh' hNotLt hAdv hNext hSet (by rw [hs_new_eq]) ctx.hnd₀
  have hks' : TRKeyShape interp S g st' :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.trKeyShape_trDhRatchetState_recv_spqr interp S g ctx.hks₀
      (hrng_eq ▸ hcoins_len)
  have hlen_pre : tr_pre.length = tr₁.length + 4 :=
    Symbolic.Swarm.CREF.TR.RecvDec.decRatchetPreTr_length tr₁ c.party st1 pkL key
  have hR1Rc : r1.receiverChains = CryptoGames.LibsignalSession.RatchetState.evictReceiverChains
        (s_old.state.receiverChains ++ [⟨their, some ck_r, []⟩]) := by
    obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh'; rw [hr1_eq]; rfl
  have hsk_new' : ∀ c_k ∈ (sessionToRecordRec s_new).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k,
          T.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st'.sessionInfo c.party) pk_k
            (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.skippedKeyUsedB T skIdx_k ∧
          !DY.Libsignal.TripleRatchet.receiverKeyUsedB T (st'.sessionInfo c.party) seed_k
            (UInt32.ofBitVec k_m.1) rIdx_k ∧
          gamma interp S g seed_k = k_m.2 ∧
          c_k.senderRatchetKey = serializedKey (gamma interp S g pk_k) ∧
          (findRecvChain st'.toDRState.recv pk_k).isSome = true := by
    intro c_k hc_k k_m hk_m
    have hgt_rIdx : st₀.rIdx < c_r.rIdx := by change st₀.rIdx < st₀.rIdx + 2; omega
    dsimp only [T]; rw [hT_eq]; rw [hs_new_eq] at hc_k
    simp only [sessionToRecordRec, sessionToSessionRec, hR2Eq, List.mem_map] at hc_k
    obtain ⟨rc', hrc', rfl⟩ := hc_k
    obtain ⟨mk, hmk, rfl⟩ := List.mem_map.mp hk_m
    rcases CryptoVerification.SessionModel.AdvanceAndFrame.mem_set_or r1.receiverChains
        (r1.receiverChains.length - 1) ⟨their, some ck_next, mks'⟩ rc' hrc' with rfl | hrc_r1
    · rw [decTailTr_eq_kg]
      obtain ⟨j, hjLt, _, hjU32, hjNe, hjSeed, _⟩ := hMksSub mk hmk
      refine ⟨pkL, c_r.rIdx, stateIdx, tr_pre.length + j,
        (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt c_r.chainKey j)).2,
        ?_, ?_, ?_, hjSeed.symm, by show their.serialize = _; rw [PublicKey.serialize, hpk_gam]; rfl,
        Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_findRecvChain_trDhRatchetState_self_isSome
          st₀ pkL tr₁.length c' spqr'⟩
      · rw [hjU32]
        exact Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.hsk'_decTailTr_of_new_exact_tr
          tr_pre c.party stateIdx st1 c_r c' pkL seed pqSalt ptTerm spqr' ctr (hctr_eq ▸ hjLt)
      · have hge : (runTraceN ks ss_pre).length ≤ tr_pre.length + j := by
          dsimp only [tr₁] at hlen_pre; omega
        rw [skippedKeyUsedB_decTailTr]
        dsimp only [tr_pre]
        rw [skippedKeyUsedB_decRatchetPreTr_kg,
          Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.skippedKeyUsedB_of_ge_length_tr hreach hge]; rfl
      · rw [receiverKeyUsedB_decTailTr]
        have hne_ctr : ¬ (ctr = UInt32.ofBitVec mk.counter) := fun h => (hctr_eq ▸ hjNe) h.symm
        simp only [hne_ctr, false_and, and_false, decide_false, Bool.or_false]
        rw [receiverKeyUsedB_decRatchetPreTr_kg, show st'.sessionInfo c.party = st₀.sessionInfo c.party from rfl,
          Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.receiverKeyUsedB_false_of_gt_rIdx_tr hF hgt_rIdx]; rfl
    · rw [hR1Rc] at hrc_r1
      have hne_new : rc' ≠ ⟨their, some ck_r, []⟩ := fun h => by subst h; cases hmk
      rcases List.mem_append.mp (List.mem_of_mem_drop hrc_r1) with hrc_old | hrc_s
      · obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hlink, hfind_old⟩ :=
          ctx.hsk_inv₀ _ (List.mem_map_of_mem hrc_old) _ (List.mem_map.mpr ⟨mk, hmk, rfl⟩)
        have hlt_tr : skIdx_k < tr₁.length := at?_eq_some_lt_length_kg (by rwa [DY.Trace.EventLoggedAt_eq_1] at hlog)
        obtain ⟨hlog_post, hsu_post, hru_post⟩ := hsk'_decTailTr_of_pre_kg
          (stateIdx := stateIdx) (st1 := st1) (c := c_r) (c' := c') (pk := pkL)
          (seed := seed) (pqSalt := pqSalt) (ptTerm := ptTerm) (spqr' := spqr') (n := ctr)
          (by change tr_pre.EventLoggedAt _ _; rw [eventLoggedAt_decRatchetPreTr_lt_kg _ _ _ _ _ hlt_tr]; exact hlog)
          (by dsimp only [tr_pre]; rw [skippedKeyUsedB_decRatchetPreTr_kg]; exact hsu)
          (by change !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr_pre _ _ _ _; rw [receiverKeyUsedB_decRatchetPreTr_kg]; exact hru)
          (by omega)
          (Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.not_consumed_of_skippedKeyStored_gt_rIdx_tr hF hgt_rIdx hlog)
        exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_post, hsu_post, hru_post, hgam, hlink,
          Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_findRecvChain_trDhRatchetState_old_isSome
            ctx.hrel₀ ctx.hnd₀.1 hrc_r1 hne_new hlink hfind_old⟩
      · exact False.elim (hne_new (List.mem_singleton.mp hrc_s))
  have hok' : RecRecvRkOk (sessionToRecordRec s_new) := by
    have hok₀ := recRecvRkOk_of_stateRel ctx.hrel₀ fun c_m hc_m =>
      ⟨ctx.hi.chist.1 st₀ hst₀_avail c_m hc_m, ctx.hi.chist.2.1 st₀ hst₀_avail c_m hc_m⟩
    refine Symbolic.Swarm.CREF.CliPure.TR.CHistStep.recRecvRkOk_of_subset_or_dhRatchetStep interp hEq
      (E := fun _ b => b) (D := fun _ b => b) hok₀ hDh' fun k_s hk_s => ?_
    rw [hs_new_eq] at hk_s
    simp only [sessionToRecordRec, sessionToSessionRec, List.mem_map] at hk_s
    obtain ⟨c_rec, ⟨rc', hrc', rfl⟩, rfl⟩ := hk_s
    rcases hR2Mem rc' hrc' with hold | rfl
    · exact Or.inl (by simp only [sessionToRecordRec,
        sessionToSessionRec, List.mem_map]; exact ⟨_, ⟨rc', hold, rfl⟩, rfl⟩)
    · exact Or.inr rfl
  exact stepInvAtKg_decTailTr_kg ctx (by rw [hs_new_eq]) hT_eq rfl rfl
    (by change (0 : UInt32).toNat ≤ st₀.ns.toNat; exact Nat.zero_le _)
    (by unfold decRatchetPreTr
        exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))
    (fun i => by unfold decRatchetPreTr; repeat rw [at?_append_non_entry _ _ rfl])
    (fun i => by unfold decRatchetPreTr; repeat rw [at?_append_non_entry _ _ rfl])
    (fun i => by unfold decRatchetPreTr; repeat rw [at?_append_non_entry _ _ rfl])
    (fun idx => skippedKeyUsedB_decRatchetPreTr_kg tr₁ c.party st1 pkL key idx)
    (fun s0 sd n0 r0 => receiverKeyUsedB_decRatchetPreTr_kg tr₁ c.party st1 pkL key s0 sd n0 r0)
    (fun _ _ _ _ _ _ _ h => Symbolic.Swarm.CREF.TR.eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 h)
    (fun _ _ c_m hc_m hγ_eq => false_of_findNone_and_recv_mem_kg ctx.hrel₀ hFindNone hc_m (hγ_eq.trans hpk_gam.symm))
    hrel' hsk_new' hks' hnd' hok'

private theorem extract_recv_parsed_kg {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) {ks : KeygenSetup}
    {g : Ghost} {tr_pre : ExecTrace} {evs₁ : List CliEventKg} {ev : RunEvent} {body : HwBytes} {wrapped : Bool}
    {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {st₀ : TRState} {stateIdx : Nat} {parsed : SignalMessage} {inp : VisEntry}
    {t_s spqr_s' key_s : DY.Bytes} {msg_s : TRSignalMsg} {spqrMsgIdx : UInt32}
    {newPqrState : HwBytes} {pqrKey : CryptoGames.HKDF.Salt}
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) (hrf_inp : ReadsFaithfullyKeygen interp ks
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g tr_pre inp ev.input)
    (hinp_eq : inp = ⟨.recv, [t_s], if wrapped then .preKeyInner (sessionBaseKeys tr_pre stateIdx)
      else .whisper, none⟩)
    (hrel₀ : StateRel interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀
      (sessionToRecordRec s_old))
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hparse_s : parseTrSignalMsg t_s = some msg_s)
    (hspqr_s : DY.Spqr.spqrRecv st₀.spqr msg_s.pqRatchet spqrMsgIdx = some (spqr_s', key_s))
    (hSpqr : (spqrV1 realCrypto.F realPqxdhPrims.K).recv
      s_old.state.pqRatchetState parsed.pqRatchet = .ok (newPqrState, pqrKey)) :
    let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
    t_s ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr_pre body ∧
    msg_s.counter = UInt32.ofBitVec parsed.counter ∧
    parsed.senderRatchetKey.bytes.toList = gamma interp S g msg_s.ratchetKey ∧
    gamma interp S g spqr_s' = newPqrState := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  have ht_rep : t_s ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp S g tr_pre body := by
    rw [hinp_eq] at hrf_inp
    rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, _, p, hp, hmsg, _, _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrf_inp; rwa [hin] at hrf_inp
    · simp only [↓reduceIte] at hrf_inp; exact hmsg ▸ hrf_inp p hp
  have hf := (ht_rep.2.2.2 msg_s hparse_s).2.2.2 parsed hTryFrom
  have hspqr_st : gamma interp S g st₀.spqr = s_old.state.pqRatchetState :=
    (stateRel_sessionToRecordRec_extract_TR interp S g st₀ s_old hrel₀).2.2.1.symm
  have hspqr_gam : gamma interp S g spqr_s' = newPqrState := by
    have hst_pack := DY.Spqr.spqrRecv_state st₀.spqr msg_s.pqRatchet spqrMsgIdx (spqr_s', key_s) hspqr_s
    dsimp only at hst_pack; rw [hst_pack]
    exact (gamma_spqrRecv_realOpaqueSem hmatch g st₀.spqr msg_s.pqRatchet
      s_old.state.pqRatchetState parsed.pqRatchet newPqrState pqrKey hspqr_st hf.2.2.1 hSpqr).1
  exact ⟨ht_rep, UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using hf.2.2.2.1)), hf.2.1.symm, hspqr_gam⟩

private theorem skipped_branch_rIdx_eq_kg {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step} {evs₁ : List CliEventKg} {vis₁ : List VisEntry}
    {c_party : Participant} {st₀ : TRState} {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {parsed : SignalMessage} {body out : HwBytes} {remIk : IdentityKey} {expected : Option HwBytes}
    {mkGen : MessageKeyGenerator} {r2 : RatchetState} {newPqrState : HwBytes} {pqrKey : CryptoGames.HKDF.Salt}
    {t_s seed_s pqSalt_s : DY.Bytes} {msg_s : TRSignalMsg} {rIdx_s : Nat} {ctx_s : TrialCtxKg}
    (hm_pre : MatchesEventsAtKeygen interp kyber1024KeyPair ks
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g none none
      (setupTraceN ks) ss_pre evs₁ vis₁)
    (hreach_pre : (runTraceN ks ss_pre).Reachable reachability) (hst₀_avail : st₀ ∈ availableStatesKeygen ks
      (runTraceN ks ss_pre))
    (hrel₀ : StateRel interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀
      (sessionToRecordRec s_old))
    (hks₀ : TRKeyShape interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀)
    (hsk_inv₀ : ∀ c_k ∈ (sessionToRecordRec s_old).current.receiverChains, ∀ k_m ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k, (runTraceN ks ss_pre).EventLoggedAt
            (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo c_party) pk_k
              (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.skippedKeyUsedB (runTraceN ks ss_pre) skIdx_k ∧
          !DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceN ks ss_pre)
            (st₀.sessionInfo c_party) seed_k (UInt32.ofBitVec k_m.1) rIdx_k ∧
          gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g seed_k = k_m.2 ∧
          c_k.senderRatchetKey = serializedKey
            (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pk_k) ∧
          (findRecvChain st₀.toDRState.recv pk_k).isSome = true)
    (hRem : s_old.state.remoteIdentity = some remIk)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (ht_rep : t_s ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss_pre) body)
    (hparse_s : parseTrSignalMsg t_s = some msg_s) (hver_s : msg_s.version = messageVersion)
    (hctr_eq : msg_s.counter = UInt32.ofBitVec parsed.counter) (hrk_gam : parsed.senderRatchetKey.bytes.toList =
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g msg_s.ratchetKey)
    (hSpqr : (spqrV1 realCrypto.F realPqxdhPrims.K).recv
      s_old.state.pqRatchetState parsed.pqRatchet = .ok (newPqrState, pqrKey))
    (hDec : (interpW (interpOfParams interp realPEParams)).dec
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).iv parsed.ciphertext = some out)
    (hTake : exec (CryptoGames.LibsignalSession.RatchetState.takeSkippedKey parsed.senderRatchetKey parsed.counter)
      (ratchetStateOf s_old.state) = (.ok (some mkGen), r2))
    (hMac : parsed.verifyMacWithAddresses (cryptoOf' (interpOfParams interp realPEParams)).F expected remIk
      s_old.state.localIdentity (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).macKey = true)
    (hnc_t : ¬ RecvCollisionOnKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss_pre) vis₁
      (honestSaltsOfKeygen ks ss_pre) t_s)
    (hctx_s : ctx_s ∈ whisperTrialsKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss_pre) msg_s)
    (hctx_s_seed : ctx_s.seed? = some seed_s) (hmac_s : msg_s.mac = computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt_s seed_s).macKey st₀.peerIk st₀.myIk msg_s.wire)
    (hseed_s_at : SeedAtCounterOfSessionKg (runTraceN ks ss_pre)
      (st₀.sessionInfo c_party) msg_s.counter rIdx_s seed_s) :
    ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k, (runTraceN ks ss_pre).EventLoggedAt
        (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored (st₀.sessionInfo c_party) pk_k
          (UInt32.ofBitVec parsed.counter) seed_k rIdx_k srcIdx_k) skIdx_k ∧
      serializedKey (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g pk_k) =
        parsed.senderRatchetKey.serialize ∧
      rIdx_k = rIdx_s := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr_pre := runTraceN ks ss_pre
  obtain ⟨_, ch, _, _, hch, hsrk_ch, _, _, hmk_ctr, hmk_mem, _, _⟩ :=
    Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
  let c_ch := receiverChainToChainRec ch
  have hkm_mem : (parsed.counter, mkGen.seed) ∈ c_ch.messageKeys := by
    have : (mkGen.counter, mkGen.seed) ∈ c_ch.messageKeys :=
      List.mem_map_of_mem (f := fun m : MessageKeyGenerator => (m.counter, m.seed)) hmk_mem
    rwa [hmk_ctr] at this
  obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_k, _, _, hseed_k_gam, hpk_k_ser, hfind_k⟩ :=
    hsk_inv₀ c_ch (List.mem_map_of_mem (List.mem_of_getElem? hch)) (parsed.counter, mkGen.seed) hkm_mem
  have hser_pk_k : serializedKey (gamma interp S g pk_k) = parsed.senderRatchetKey.serialize := by
    rw [← hpk_k_ser]; exact congrArg PublicKey.serialize hsrk_ch
  have hγ_pk_k : gamma interp S g pk_k = gamma interp S g msg_s.ratchetKey := by
    simpa [serializedKey, ecKey, PublicKey.serialize, CryptoGames.LibsignalSession.djbType, hrk_gam] using hser_pk_k
  obtain ⟨ctx_c, hctx_c, hctx_c_peer, hctx_c_my, hctx_c_own, hctx_c_seed⟩ :=
    whisperTrialsKeygen_mem_of_skippedKeyStored interp ks S g tr_pre hver_s hst₀_avail hfind_k (hctr_eq ▸ hlog_k) hγ_pk_k
  obtain ⟨_, hMacBytes, _⟩ := gamma_mac_and_dec_of_branch_kg hmatch hrel₀ hks₀ hRem hTryFrom ht_rep hparse_s
    hseed_k_gam.symm hSpqr hMac hDec
  let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg_s.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  have hk_own_mem : k_own ∈ ctx_c.ownSalts := by
    rw [hctx_c_own]; exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
  have hmac_c : gamma interp S g (computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys k_own seed_k).macKey ctx_c.peerIk ctx_c.myIk msg_s.wire) =
      gamma interp S g msg_s.mac := by
    rw [hctx_c_peer, hctx_c_my, ← hMacBytes, (ht_rep.2.2.2 msg_s hparse_s).2.1]
  have hseed_k_at := seedAtCounter_of_skippedKeyStored_kg hreach_pre (hctr_eq ▸ hlog_k)
  have hsd_k := hseed_k_at.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hsd_s := hseed_s_at.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hsh_eq : (gamma' interp S g seed_k).shape = (gamma' interp S g seed_s).shape := by
    rw [hsd_k, hsd_s]
    exact seed_shape_eq_of_not_recvCollision_kg hm_pre hparse_s hnc_t
      hctx_c (hsd_k ▸ hctx_c_seed) hk_own_mem (hsd_k ▸ hmac_c) hctx_s (hsd_s ▸ hctx_s_seed) (hsd_s ▸ hmac_s)
  exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_k, hser_pk_k,
    rIdx_eq_of_same_session_seed_shape_kg interp S g hseed_k_at hseed_s_at hsh_eq⟩

private theorem existing_branch_rIdx_eq_kg {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) {ks : KeygenSetup}
    {g : Ghost} {ss_pre : List DY.Libsignal.Composed.Refinement.Step} {evs₁ : List CliEventKg} {vis₁ : List VisEntry}
    {c_party : Participant} {stateIdx : Nat} {st₀ : TRState} {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {parsed : SignalMessage} {body out : HwBytes} {remIk : IdentityKey} {expected : Option HwBytes}
    {ck ck_adv ck_next : ChainKey} {r_adv r2 : RatchetState} {mkGen : MessageKeyGenerator}
    {newPqrState : HwBytes} {pqrKey : CryptoGames.HKDF.Salt}
    {t_s seed_s pqSalt_s spqr_s' : DY.Bytes} {msg_s : TRSignalMsg} {rIdx_s : Nat} {ctx_s : TrialCtxKg}
    (hm_pre : MatchesEventsAtKeygen interp kyber1024KeyPair ks
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g none none
      (setupTraceN ks) ss_pre evs₁ vis₁)
    (hreach_pre : (runTraceN ks ss_pre).Reachable reachability)
    (hst_s : ((getLocalState c_party stateIdx : Traceful TRState).run (runTraceN ks ss_pre)).1 = some st₀)
    (hst₀_avail : st₀ ∈ availableStatesKeygen ks (runTraceN ks ss_pre))
    (hrk_len : ∀ c ∈ st₀.recv, (gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g c.ratchetKey).length = 32)
    (hnodup_st₀ : (st₀.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup) (hrel₀ : StateRel interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀
      (sessionToRecordRec s_old))
    (hks₀ : TRKeyShape interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g st₀)
    (hRem : s_old.state.remoteIdentity = some remIk)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (ht_rep : t_s ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg interp
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss_pre) body)
    (hparse_s : parseTrSignalMsg t_s = some msg_s) (hver_s : msg_s.version = messageVersion)
    (hctr_eq : msg_s.counter = UInt32.ofBitVec parsed.counter) (hrk_gam : parsed.senderRatchetKey.bytes.toList =
      gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g msg_s.ratchetKey)
    (hspqr_gam : gamma interp (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g spqr_s' = newPqrState)
    (hSpqr : (spqrV1 realCrypto.F realPqxdhPrims.K).recv
      s_old.state.pqRatchetState parsed.pqRatchet = .ok (newPqrState, pqrKey))
    (hDec : (interpW (interpOfParams interp realPEParams)).dec
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).iv parsed.ciphertext = some out)
    (hFind : (ratchetStateOf s_old.state).findReceiverChainKey parsed.senderRatchetKey = .ok (some ck))
    (hNotLt : ¬ (parsed.counter < ck.index))
    (hJump : (parsed.counter - ck.index).toNat ≤ (ratchetStateOf s_old.state).maxForwardJumps) (hAdv : exec
      (advanceChain (cryptoOf' (interpOfParams interp realPEParams)).F
        parsed.senderRatchetKey parsed.counter (parsed.counter - ck.index).toNat ck)
      (ratchetStateOf s_old.state) = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (cryptoOf' (interpOfParams interp realPEParams)).F = .ok ck_next) (hSet : exec
      (setReceiverChainKey parsed.senderRatchetKey ck_next) r_adv = (.ok (), r2))
    (hMkGen : mkGen = ck_adv.messageKeys (cryptoOf' (interpOfParams interp realPEParams)).F)
    (hMac : parsed.verifyMacWithAddresses (cryptoOf' (interpOfParams interp realPEParams)).F expected remIk
      s_old.state.localIdentity (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).macKey = true)
    (hnc_t : ¬ RecvCollisionOnKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss_pre) vis₁
      (honestSaltsOfKeygen ks ss_pre) t_s)
    (hctx_s : ctx_s ∈ whisperTrialsKeygen interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g
      (runTraceN ks ss_pre) msg_s)
    (hctx_s_seed : ctx_s.seed? = some seed_s) (hmac_s : msg_s.mac = computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt_s seed_s).macKey st₀.peerIk st₀.myIk msg_s.wire)
    (hseed_s_at : SeedAtCounterOfSessionKg (runTraceN ks ss_pre)
      (st₀.sessionInfo c_party) msg_s.counter rIdx_s seed_s) :
    ∃ c_c ∈ st₀.recv, ∃ seed_c c_c', consumeMessageKey c_c msg_s.counter = some (seed_c, c_c') ∧
      c_c.rIdx = rIdx_s := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let tr_pre := runTraceN ks ss_pre
  obtain ⟨_, _, c_c, _, seed_c, c_c', _, hc_c_get, _, _, htheir_c, _, _, hcons_c, hmk_seed, _, _, _, _, _, _⟩ :=
    stateRel_and_consumeMessageKey_of_existing_tr interp S g
      hrel₀ hnodup_st₀ (rk_and_recvCk_len_of_stateRel_kg hrel₀).2 hspqr_gam hFind hNotLt hJump hAdv hNext hSet
  have hc_c_mem : c_c ∈ st₀.recv := List.mem_of_getElem? hc_c_get
  have hγ_c_rk : gamma interp S g c_c.ratchetKey = gamma interp S g msg_s.ratchetKey := by
    have h1 : parsed.senderRatchetKey.bytes.toList = gamma interp S g c_c.ratchetKey := by
      rw [htheir_c]; exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ (hrk_len c_c hc_c_mem)
    exact h1.symm.trans hrk_gam
  obtain ⟨ctx_c, hctx_c, hctx_c_peer, hctx_c_my, hctx_c_own, hctx_c_seed⟩ :=
    whisperTrialsKeygen_mem_of_gamma_chain_kg interp ks S g tr_pre hver_s hst₀_avail hc_c_mem hγ_c_rk (hctr_eq ▸ hcons_c)
  obtain ⟨_, hMacBytes, _⟩ := gamma_mac_and_dec_of_branch_kg hmatch hrel₀ hks₀ hRem hTryFrom ht_rep hparse_s
    (hMkGen ▸ hmk_seed) hSpqr hMac hDec
  let k_own : DY.Bytes := ({ st := st₀.spqr, msg := msg_s.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  have hk_own_mem : k_own ∈ ctx_c.ownSalts := by
    rw [hctx_c_own]; exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
  have hmac_c : gamma interp S g (computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys k_own seed_c).macKey ctx_c.peerIk ctx_c.myIk msg_s.wire) =
      gamma interp S g msg_s.mac := by
    rw [hctx_c_peer, hctx_c_my, ← hMacBytes, (ht_rep.2.2.2 msg_s hparse_s).2.1]
  have hseed_c_at := seedAtCounter_of_recvChain_kg hreach_pre hst_s hc_c_mem (hctr_eq ▸ hcons_c)
  have hsd_c := hseed_c_at.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hsd_s := hseed_s_at.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hsh_eq : (gamma' interp S g seed_c).shape = (gamma' interp S g seed_s).shape := by
    rw [hsd_c, hsd_s]
    exact seed_shape_eq_of_not_recvCollision_kg hm_pre hparse_s hnc_t
      hctx_c (hsd_c ▸ hctx_c_seed) hk_own_mem (hsd_c ▸ hmac_c) hctx_s (hsd_s ▸ hctx_s_seed) (hsd_s ▸ hmac_s)
  exact ⟨c_c, hc_c_mem, seed_c, c_c', hctr_eq ▸ hcons_c,
    rIdx_eq_of_same_session_seed_shape_kg interp S g hseed_c_at hseed_s_at hsh_eq⟩

theorem stepInvAtKg_of_signalMsg_decrypt_kg {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) (hEq : ExternCryptoLawsHold interp)
    {ks : KeygenSetup} (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    {peer : CryptoVerification.SignalSession.Address} {body out : HwBytes} {files : DirectorySnapshot}
    {wrapped : Bool} {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {s_old s_new : CryptoGames.LibsignalSessionApi.Session HwBytes}
    {s' : SessionState HwBytes} {parsed : SignalMessage} {msgType : MessageType} {expected : Option HwBytes}
    (hinv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs₁ accepted) (hcmd : c.cmd = .recv peer)
    (hcoins : c.coins.length = 32) (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hnot_nm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c) (hP_bob : c.party = ks.bob →
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB_pre (t.dirs ks.bob))
    (hdeq_bob : c.party = ks.bob → CryptoVerification.SignalSession.DirReadEquiv
        (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
        (CryptoVerification.SignalSession.filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
            (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            { stB_pre with peerId := peerId', session := some (x, g') })))
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ (runEventOfKg c (some (0, out))) body wrapped)
    (hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hrec_new : (t.after ks c 0 out files).records ks c.party = some (recordBytes (sessionToRecordRec s_new)))
    (hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q) (hsteady_new :
      (recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new)))
    (hs_new_state : s_new = { s_old with state := s', pendingPreKey := none, pendingKyberPreKey := none })
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType (bytesToKey32 c.coins) s_old.state = (.ok out, s'))
    {g : Ghost} {ss : List DY.Libsignal.Composed.Refinement.Step} {vis : List VisEntry}
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss vis
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]))
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks
      (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])) :
    StepInvAtKg interp ks (DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp) g ss
      (t.after ks c 0 out files)
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])
      accepted := by
  let S := DY.Libsignal.Composed.Refinement.Keygen.realOpaqueSem interp
  let ev := runEventOfKg c (some (0, out))
  obtain ⟨ss₁, pre, s_step, tail, vis₁, vis₂, rfl, rfl, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.matchesEventsKeygen_snoc_run1_split (out := out) rfl hE hnrc
  have hi_pre := Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
    (by unfold runTraceN; rw [runSteps_append_rw]
        exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible pre _ hpre)
    rfl (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
  let tr_pre := runTraceN ks (ss₁ ++ pre)
  have hm_pre := matchesEventsAtKeygen_append_invisible_kg hpre hE₁.2.2.2.2
  obtain ⟨hpre_wf, hs_wf⟩ := stepsWF_append_split_kg (ss₁ ++ pre) (s_step :: tail)
    (setupTraceN ks) (by simpa [List.append_assoc] using hE.2.2.2.1.2.2.1)
  have hrf_pre := (Symbolic.Proofs.DyWP.TraceWP.trRecvFreshAllKg_of_matchesEventsAtKeygen hm_pre hE.2.2.2.1.2.1 hpre_wf
    (fun q idx st _ hget _ => False.elim (Symbolic.Proofs.DyWP.TraceWP.noTRStored_setupTraceN ks q st idx
      (at?_eq_some_of_getLocalState_some hget)))
    (Symbolic.Proofs.DyWP.TraceWP.traceStatesP_setupTraceN ks)).1
  have hreach_pre : tr_pre.Reachable reachability := runSteps_reachable_kg (ss₁ ++ pre) hE.2.2.2.1.2.1 hpre_wf
  have hs_preCond : s_step.PreCond tr_pre := hs_wf.1
  obtain ⟨_, hparty_s, hfits, _, hok_s, _, hvis_eq, inp, drs, outs, hvis_split, hbm_inp, hdm, hom, hrf_inp, hpf⟩ := hrm
  have hrw_eq : runWrappedKg ev = wrapped :=
    signalMsgWrapSpecKg_runWrapped (peer := peer) (by simp [ev, runEventOfKg, hcmd]) hwrap
  have hrb_ev := signalMsgWrapSpecKg_recvBody hwrap
  have hnot_col_at : ∀ (msgIdx : Nat) (t_msg : DY.Bytes),
      ((∃ me stIdx pqIdx spqrIdx, s_step = .messageDecrypt me stIdx msgIdx pqIdx spqrIdx) ∨
       (∃ me stIdx skIdx pqIdx spqrIdx, s_step = .messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx)) →
      tr_pre.getMessageSentAt msgIdx = some t_msg →
      ¬ RecvCollisionOnKeygen interp ks S g tr_pre vis₁ (honestSaltsOfKeygen ks (ss₁ ++ pre)) t_msg := by
    intro msgIdx t_msg hs_dec ht_at hcol
    apply hnrc
    refine ⟨evs₁, ev, [], ss₁ ++ pre, tail, s_step, vis₁, out, rfl, by simp [List.append_assoc],
      ⟨peer, by simp [ev, runEventOfKg, hcmd]⟩, rfl, hm_pre, ?_⟩
    rcases hs_dec with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨body, t_msg, hrb_ev, ht_at, hcol⟩
  obtain ⟨hparty_ab, rr₀, st₀, stateIdx₀, hrr_or, hst₀_get, hcurr₀, hrel_rr₀, hsk_inv₀_rr, hks₀, hnd₀_rr⟩ :=
    hi_pre.recInv c.party _ hrec_old
  obtain ⟨hrel₀, hrc_eq_rr⟩ := Symbolic.Proofs.DyWP.StepWP.recInv_extract_stateRel
    (hrr_or.imp Eq.symm fun ⟨r, h, hr⟩ => ⟨r, h.symm, hr⟩) hrel_rr₀
  have hsk_inv₀ := hrc_eq_rr ▸ hsk_inv₀_rr
  have hnd₀ := hrc_eq_rr ▸ hnd₀_rr
  obtain ⟨hF_pre, hRel_pre⟩ := hrf_pre c.party stateIdx₀ st₀ hparty_ab hst₀_get hcurr₀
  have hst₀_avail := mem_availableStatesKeygen_of_getLocalState_kg hst₀_get
  have hnodup_st₀ : (st₀.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup :=
    List.Nodup.of_map (fun x => gamma interp S g x) (by rw [List.map_map]; exact hi_pre.chist.2.2.2 st₀ hst₀_avail)
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, _, hRem, hSpqr, hDec, hSt', hBranch⟩ :=
    tryDecryptFromRecord_realPEParams_branch hmatch hdec
  have hs_new_eq : s_new = { s_old with
        state := { s_old.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none } := by rw [hs_new_state, hSt']
  have hctx : DecStepCtxKg interp ks g (ss₁ ++ pre) t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx₀ :=
    ⟨hwf, hcmd, hbo, hnot_nm, hP_bob, hdeq_bob, hi_pre, hparty_ab, hrec_old, hrec_new, hrec_other,
      hsteady_new, hst₀_get, hcurr₀, hrel₀, hsk_inv₀, hks₀, hnd₀⟩
  have hstate_uniq : ∀ (stateIdx : Nat) (st_s : TRState),
      ((getLocalState c.party stateIdx : Traceful TRState).run tr_pre).1 = some st_s →
      isCurrentSnapshot tr_pre stateIdx = true →
      stateIdx = stateIdx₀ ∧ st_s = st₀ := fun stateIdx st_s hst_s hcurr_s => by
    have hi_eq := a2b_currentSnapshot_unique hst_s hst₀_get hcurr_s hcurr₀
      ((hi_pre.roles c.party st_s stateIdx (at?_eq_some_of_getLocalState_some hst_s)).trans
        (hi_pre.roles c.party st₀ stateIdx₀ (at?_eq_some_of_getLocalState_some hst₀_get)).symm)
    exact ⟨hi_eq, Option.some.inj ((hi_eq ▸ hst_s).symm.trans hst₀_get)⟩
  have hstep_post : StepInvAtKg interp ks S g (ss₁ ++ pre ++ [s_step])
      (t.after ks c 0 out files) (evs₁ ++ [.run ev]) accepted := by
    have hcmd_ev : ev.cmd = .recv peer := by simp [ev, runEventOfKg, hcmd]
    rw [hcmd_ev] at hfits
    cases hs_case : s_step with
    | bobStart b a kh regA mh pqIdx spqrIdx =>
      exfalso; subst hs_case
      rcases hwrap with ⟨_, hin⟩ | ⟨_, _, p, hp, _, hact, _⟩
      · have hvis_b : vis₂ = DY.Libsignal.Composed.Refinement.bobVis tr_pre
            ((DY.Libsignal.Composed.Refinement.Step.bobStart b a kh regA mh pqIdx spqrIdx).next tr_pre)
            mh (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr_pre) ++
            DY.Libsignal.Composed.Refinement.exposures tr_pre
              ((DY.Libsignal.Composed.Refinement.Step.bobStart b a kh regA mh pqIdx spqrIdx).next tr_pre) := by
          rw [hvis_eq]; unfold stepView; simp only [hok_s, ↓reduceIte]; rfl
        rw [hvis_split, DY.Libsignal.Composed.Refinement.bobVis, List.cons_append] at hvis_b
        have hinp_eq := (List.cons.inj hvis_b).1
        rw [hinp_eq, hin] at hbm_inp
        have hppw : parsePreKeyWire (wireWhisperTag :: body) = none := by
          unfold parsePreKeyWire
          simp [wirePrekeyTag, wireWhisperTag]
        have hbm2 := hbm_inp.2
        rcases hts : DY.Libsignal.Composed.Refinement.received tr_pre [mh.ek, mh.ct, mh.msg] ++
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr_pre).toList with
          _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rw [hts] at hbm2
        all_goals first | exact hbm2 | (obtain ⟨p0, hp0, _⟩ := hbm2.1; rw [hppw] at hp0; cases hp0)
      · exact (hpf p hp).1 hact
    | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
      rw [hs_case] at hparty_s hok_s hvis_eq hs_preCond hnot_col_at
      have hme : me = c.party := by simpa [DY.Libsignal.Composed.Refinement.Step.party?, runEventOfKg] using hparty_s
      subst hme
      obtain ⟨st_s, t_s, msg_s, seed_s, key_s, pqSalt_s, ptTerm_s, spqr_s', rIdx_s, srcIdx_s,
          hst_s, ht_at, hparse_s, hver_s, hsk_s, hfind_s, hunused_s, hspqr_s, hpq_s, hmac_s, hdec_s, hnext_s⟩ :=
        decryptSkipped_step_inv_kg hok_s
      have hcurr_s := preCond_of_stepIn_kg DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        (c.party, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr_pre hs_preCond
      obtain ⟨hidx_eq, hst_eq⟩ := hstate_uniq stateIdx st_s hst_s hcurr_s
      subst hidx_eq; subst st_s
      have hsv := stepView_decryptSkipped_kg (wrapped := wrapped) hst_s ht_at hparse_s hver_s hsk_s hunused_s
        hspqr_s hpq_s hmac_s hdec_s hfind_s
      rw [hrw_eq, hsv, hvis_split] at hvis_eq
      obtain ⟨ht_rep, hctr_eq, hrk_gam, hspqr_gam⟩ :=
        extract_recv_parsed_kg hmatch hwrap hrf_inp (List.cons.inj hvis_eq).1 hrel₀ hTryFrom hparse_s hspqr_s hSpqr
      have hnc_t := hnot_col_at msgIdx t_s (Or.inr ⟨c.party, stateIdx, skIdx, pqIdx, spqrMsgIdx, rfl⟩) ht_at
      have hlog_s : tr_pre.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
          (st₀.sessionInfo c.party) msg_s.ratchetKey msg_s.counter seed_s rIdx_s srcIdx_s) skIdx := by
        rw [DY.Trace.EventLoggedAt_eq_1]; exact hsk_s
      have hseed_s_at := seedAtCounter_of_skippedKeyStored_kg hreach_pre hlog_s
      obtain ⟨ctx_s, hctx_s, _, _, _, hctx_s_seed⟩ :=
        whisperTrialsKeygen_mem_of_skippedKeyStored interp ks S g tr_pre hver_s hst₀_avail hfind_s hlog_s rfl
      cases hBranch with
      | skipped _ _ _ hTake hMac =>
        obtain ⟨pk_k, rIdx_k, _, _, _, hlog_k, hser_pk_k, hrIdx_eq⟩ :=
          skipped_branch_rIdx_eq_kg hmatch hm_pre hreach_pre hst₀_avail hrel₀ hks₀ hsk_inv₀ hRem hTryFrom
            ht_rep hparse_s hver_s hctr_eq hrk_gam hSpqr hDec hTake hMac hnc_t hctx_s hctx_s_seed hmac_s hseed_s_at
        have hpk_eq : pk_k = msg_s.ratchetKey := hRel_pre.1 _ _ _ _ _ _ _ _ _ _ _ (hrIdx_eq ▸ hctr_eq ▸ hlog_k) hlog_s
        exact stepInvAtKg_decSkipped_kg hctx hs_new_eq hRel_pre
          (by unfold runTraceN; rw [runSteps_append_rw]; exact hnext_s)
          hsk_s hTake hctr_eq (hpk_eq ▸ hser_pk_k) hspqr_gam
      | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
        exfalso
        obtain ⟨c_c, hc_c_mem, _, _, hcons_c, hrIdx_eq⟩ :=
          existing_branch_rIdx_eq_kg hmatch hm_pre hreach_pre hst_s hst₀_avail (hi_pre.chist.1 st₀ hst₀_avail)
            hnodup_st₀ hrel₀ hks₀ hRem hTryFrom ht_rep hparse_s hver_s hctr_eq hrk_gam hspqr_gam
            hSpqr hDec hFind hNotLt hJump hAdv hNext hSet hMkGen hMac hnc_t hctx_s hctx_s_seed hmac_s hseed_s_at
        have hlt_idx : msg_s.counter < c_c.index :=
          (hF_pre.1 c_c hc_c_mem).2 msg_s.ratchetKey msg_s.counter seed_s srcIdx_s skIdx (hrIdx_eq ▸ hlog_s)
        unfold consumeMessageKey at hcons_c
        simp only [hlt_idx, ↓reduceIte] at hcons_c; cases hcons_c
      | ratchet _ _ _ _ _ hFindNone _ _ _ _ _ _ _ _ =>
        obtain ⟨c_f, hc_f_mem, hc_f_rk⟩ := List.find?_isSome.mp hfind_s
        exact False.elim (false_of_findNone_and_recv_mem_kg hrel₀ hFindNone hc_f_mem ((beq_iff_eq.mp hc_f_rk) ▸ hrk_gam.symm))
    | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
      rw [hs_case] at hparty_s hok_s hvis_eq hs_preCond hnot_col_at
      have hme : me = c.party := by simpa [DY.Libsignal.Composed.Refinement.Step.party?, runEventOfKg] using hparty_s
      subst hme
      obtain ⟨st_s, t_s, msg_s, hst_s, ht_at, hparse_s, hver_s, hdec_sym⟩ := decrypt_step_inv_kg hok_s
      have hcurr_s := preCond_of_stepIn_kg DY.Libsignal.TripleRatchet.messageDecrypt.reachability
        (c.party, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr_pre hs_preCond
      obtain ⟨hidx_eq, hst_eq⟩ := hstate_uniq stateIdx st_s hst_s hcurr_s
      subst hidx_eq; subst st_s
      have hnc_t := hnot_col_at msgIdx t_s (Or.inl ⟨c.party, stateIdx, pqIdx, spqrMsgIdx, rfl⟩) ht_at
      rcases hdec_sym with ⟨c_s, c', seed_s, key_s, pqSalt_s, ptTerm_s, spqr_s',
          hfind_s, hcons_s, hspqr_s, hpq_s, hmac_s, hdec_s, hnext_s⟩ |
        ⟨c', seed_s, key_s, pqSalt_s, ptTerm_s, spqr_s',
          hfind_none, hlow_s, hcons_s, hspqr_s, hpq_s, hmac_s, hdec_s, hnext_s⟩
      · have hsv := stepView_decrypt_noRatchet_kg (wrapped := wrapped) hst_s ht_at hparse_s hver_s
          hfind_s hcons_s hspqr_s hpq_s hmac_s hdec_s
        rw [hrw_eq, hsv, hvis_split] at hvis_eq
        obtain ⟨ht_rep, hctr_eq, hrk_gam, hspqr_gam⟩ :=
          extract_recv_parsed_kg hmatch hwrap hrf_inp (List.cons.inj hvis_eq).1 hrel₀ hTryFrom hparse_s hspqr_s hSpqr
        have hc_s_mem : c_s ∈ st₀.recv := List.mem_of_find?_eq_some hfind_s
        have hrecvSeed_s : recvSeed st₀ msg_s = some seed_s := by
          unfold recvSeed; simp only [hver_s, ↓reduceIte]
          unfold recvChainFor; rw [hfind_s]; exact congrArg (Option.map Prod.fst) hcons_s
        obtain ⟨ctx_s, hctx_s, _, _, _, hctx_s_seed⟩ :=
          whisperTrialsKeygen_mem_of_recvSeed interp ks S g tr_pre hst₀_avail hrecvSeed_s
        have hseed_s_at := seedAtCounter_of_recvChain_kg hreach_pre hst_s hc_s_mem hcons_s
        cases hBranch with
        | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet _ _ =>
          exact stepInvAtKg_decNoRatchet_kg hctx hreach_pre hF_pre hs_new_eq
            (by unfold runTraceN; rw [runSteps_append_rw]; exact hnext_s)
            hfind_s hcons_s hFind hNotLt hJump hAdv hNext hSet hctr_eq hrk_gam hspqr_gam
        | skipped _ _ _ hTake hMac =>
          exfalso
          obtain ⟨pk_k, _, srcIdx_k, skIdx_k, seed_k, hlog_k, _, hrIdx_eq⟩ :=
            skipped_branch_rIdx_eq_kg hmatch hm_pre hreach_pre hst₀_avail hrel₀ hks₀ hsk_inv₀ hRem hTryFrom
              ht_rep hparse_s hver_s hctr_eq hrk_gam hSpqr hDec hTake hMac hnc_t hctx_s hctx_s_seed hmac_s hseed_s_at
          have hlt_idx : msg_s.counter < c_s.index :=
            (hF_pre.1 c_s hc_s_mem).2 pk_k msg_s.counter seed_k srcIdx_k skIdx_k (hrIdx_eq ▸ hctr_eq ▸ hlog_k)
          unfold consumeMessageKey at hcons_s
          simp only [hlt_idx, ↓reduceIte] at hcons_s; cases hcons_s
        | ratchet _ _ _ _ _ hFindNone _ _ _ _ _ _ _ _ =>
          exfalso; unfold findRecvChain at hfind_s
          have h := List.find?_some hfind_s
          exact false_of_findNone_and_recv_mem_kg hrel₀ hFindNone hc_s_mem ((beq_iff_eq.mp h) ▸ hrk_gam.symm)
      · have hsv := stepView_decrypt_ratchet_kg (wrapped := wrapped) hst_s ht_at hparse_s hver_s
          hfind_none hlow_s hcons_s hspqr_s hpq_s hmac_s hdec_s
        rw [hrw_eq, hsv, hvis_split] at hvis_eq
        have htail_vis := (List.cons.inj hvis_eq).2
        obtain ⟨v_acc, hv_acc⟩ : ∃ v_acc, outs = [v_acc] := by
          unfold OutputsMatchKeygen at hom
          simp only [runEventOfKg, hcmd] at hom
          obtain ⟨v_acc, hv_eq, _⟩ := hom; exact ⟨v_acc, hv_eq⟩
        have hdrs_eq : drs = [rngEntry (randTerm tr_pre.length 32)] := by
          rw [hv_acc] at htail_vis; rcases drs with _ | ⟨d, _ | ⟨_, _⟩⟩ <;> simp at htail_vis
          exact congrArg List.singleton htail_vis.1
        have hv_rng_mem : rngEntry (randTerm tr_pre.length 32) ∈ vis₁ ++ vis₂ := by
          rw [hvis_split, hdrs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
        have hrng_eq := (drawsMatch_singleton_randTerm32_eq_kg hE.2.2.1 hv_rng_mem (hdrs_eq ▸ hdm) hcoins).1
        obtain ⟨ht_rep, hctr_eq, hrk_gam, hspqr_gam⟩ :=
          extract_recv_parsed_kg hmatch hwrap hrf_inp (List.cons.inj hvis_eq).1 hrel₀ hTryFrom hparse_s hspqr_s hSpqr
        have hrecvSeed_s : recvSeed st₀ msg_s = some seed_s := by
          unfold recvSeed; simp only [hver_s, ↓reduceIte]
          unfold recvChainFor; rw [hfind_none]; simp only [hlow_s, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (Option.map Prod.fst) hcons_s
        obtain ⟨ctx_s, hctx_s, _, _, _, hctx_s_seed⟩ :=
          whisperTrialsKeygen_mem_of_recvSeed interp ks S g tr_pre hst₀_avail hrecvSeed_s
        have hseed_s_at := seedAtCounter_of_ratchet_kg hreach_pre hst_s hcons_s
        cases hBranch with
        | ratchet ck_r ck_adv ck_next r1 r_adv hFindNone hDh hNotLt hJump hAdv hNext hSet _ _ =>
          have hmfj : r1.maxForwardJumps = maxForwardJumps := by
            obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh; rw [hr1_eq]; rfl
          exact stepInvAtKg_decRatchet_kg hEq hctx hreach_pre hF_pre hs_new_eq
            (by unfold runTraceN; rw [runSteps_append_rw]; exact hnext_s)
            hcons_s hFindNone hDh hNotLt (hmfj ▸ hJump) hAdv hNext hSet hcoins hrng_eq hctr_eq hrk_gam hspqr_gam
        | skipped _ _ _ hTake hMac =>
          exfalso
          obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_k, _, hrIdx_eq⟩ :=
            skipped_branch_rIdx_eq_kg hmatch hm_pre hreach_pre hst₀_avail hrel₀ hks₀ hsk_inv₀ hRem hTryFrom
              ht_rep hparse_s hver_s hctr_eq hrk_gam hSpqr hDec hTake hMac hnc_t hctx_s hctx_s_seed hmac_s hseed_s_at
          have := hF_pre.2.2.1 pk_k (UInt32.ofBitVec parsed.counter) seed_k rIdx_k srcIdx_k skIdx_k hlog_k; omega
        | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
          exfalso
          obtain ⟨c_c, hc_c_mem, _, _, _, hrIdx_eq⟩ :=
            existing_branch_rIdx_eq_kg hmatch hm_pre hreach_pre hst_s hst₀_avail (hi_pre.chist.1 st₀ hst₀_avail)
              hnodup_st₀ hrel₀ hks₀ hRem hTryFrom ht_rep hparse_s hver_s hctr_eq hrk_gam hspqr_gam
              hSpqr hDec hFind hNotLt hJump hAdv hNext hSet hMkGen hMac hnc_t hctx_s hctx_s_seed hmac_s hseed_s_at
          have := hF_pre.2.2.2.1 c_c hc_c_mem; omega
    | _ => exact False.elim (by rw [hs_case] at hfits; exact hfits)
  have hae_tail : Symbolic.Proofs.Keygen.SlotEnv.AppendsOnlyEnv (runTraceN ks (ss₁ ++ pre ++ [s_step]))
      (runTraceN ks (ss₁ ++ pre ++ s_step :: tail)) := by
    have hs : ss₁ ++ pre ++ s_step :: tail = (ss₁ ++ pre ++ [s_step]) ++ tail := by simp [List.append_assoc]
    have h1 : runTraceN ks (ss₁ ++ pre ++ s_step :: tail) = runSteps tail
          (runTraceN ks (ss₁ ++ pre ++ [s_step])) := by
      unfold runTraceN; rw [hs, runSteps_append_rw]
    rw [h1]; exact Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible tail _ htail
  exact Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv hae_tail rfl hstep_post

end Symbolic.Proofs.Keygen.SlotRecvW

