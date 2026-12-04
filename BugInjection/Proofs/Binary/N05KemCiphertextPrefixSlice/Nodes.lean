/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug05.Witness
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Defs
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.Literal

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N05KemCiphertextPrefixSliceCli` witness `traceKg` under
`natural-05-kem-ciphertext-prefix-slice`. The companion direct-ELF implementation half lives in
`NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (filesOf)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (HandshakeKeys agree encodeEC encodeKEM errToOption pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire preKeySpqrIndex)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg TRState computeMac consumeMessageKey createChain hkdfBlock1 hkdfBlock2 hkdfBlock3
   hmac kdfCk kdfRk lit litByte skippedSeeds spqrA2B spqrB2A trMsgKeys)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics VisEntry ecKey eventIdx gamma gamma' isAliceDone kyberCoinEntries
   kyberKey litOf node opaqueNode pubBytes randTerm rngEntry spqrKeyBytes spqrKeyNode)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen KeygenSetup KeygenPublicMatches MacTagForgeryOrCollisionKg
   MemoCollisionOnKeygen NextEventCollidesKeygen PreKeyRepKg TrialCtxKg activeBobBaseKeyKg
   bobPqskTerm? bobTrialsKeygen honestSaltsOfKeygen keygenIkSec keygenLrKyberSeed keygenSpkSec
   plaintextTermsKg preKeyRepresentationsOnKeygen realKemDecap realOpaqueSem runTraceN setupTraceN
   trialTermsKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files
  (n05KgFilesA n05KgFilesB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_kemRejKey gamma_randTerm_nz hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers assumedInjective_kemRejKey computeTrMacFast gamma_computeMac_trMsgKeys_real
   listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma_spqrChainKey_real spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (InDag SameSetupAsHB adFast adTailFast allDagCands38 anchorSfxs38 anchorSfxs38Of
   anchors_mem_anchorSfxs38 canonicalOut canonicalStA coreSingleCands38 dh1Fast dh2Fast dh3Fast
   dh4Fast encHmacFast ff32Bytes gamma_o_ek_ct_real hbAliceId hkdf123CandsOf hkdf12CandsOf
   inDag_agreeDhPk inDag_concat inDag_core38 inDag_kdf inDag_litBytes inDag_litOf inDag_mono
   inDag_trunc8 listCovers_flatMap_of_forall listCovers_mem_cons listCovers_proxyRoots38
   listCovers_union myIkFast ofByteArray_toUTF8_eq peerIkFast pk0Fast pk10Fast pk5Fast pkDhsFast
   pkEkFast pqxdhLabelBytes proxyRoots38 recvChain1 shapeFn38 spqrA2BBytes spqrIdx1Bytes
   termOfTag38 trStateProxyRoots_sub_proxyRoots38 utf8HwBytes whisperMsgKeysBytes
   whisperRatchetBytes zeroSaltBytes)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (cliEventsN05_eq msg38N05Fast msg38_n05_eq_fast not_explains_n05)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (compKyberCt0Lit compKyberCt0_eq dh1Fast_eq dh1Lit dh2Fast_eq dh2Lit dh3Fast_eq dh3Lit
   dh4Fast_eq dh4Lit pk0Fast_eq pk0Lit pk5Fast_eq pk5Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
  (sentWireInnerLit sentWireInner_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA (ck0Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
  (akMkFast_eq encSaltFast_eq encSaltLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (adLit adTailLit allDagCands38_eq anchorSfxs38_eq coreSingleCands38Lit encHmacLit
   tailDagCands38Lit)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 cliEvents evInit evRecv evSend rngMsg39)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice (iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
  (InnerWireCanonical encParsedMsg faithfulInner_of_gamma_encOut_generic parseTrSignalMsg_encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (agree_dhPk_comm encCiphertext encSalt_iniAliceStartState_eq_spqrChainKey spqrSend_spqrInit_key)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (checkInnerWireCanonicalAt innerWireCanonical_of_check sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq cB ptB)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil slowNat_serialize_succ
   slowNat_serialize_zero slowString_serialize_eq uint32_serialize_singleton view_pack_none)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat checkKeygenCompatLegacy cmdEq cmdEq_eq_true_iff
   extractBobPub_of_partyPublicMatches keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq
   noBareRand16_agree_dhPk noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk
   noBareRand16_litOf noBareRand16_pqxdhIkm noBareRand16_pqxdhKdf noBareRand16_serializedIk
   noBareRand16_trMsgKeys not_kyberMismatchOnKeygen_of_view_none
   not_memoCollisionOnKeygen_of_candHsBool_swap16 pqxdhSerNameBytes realSpqrSemantics_swap16Sem
   swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (b0Bytes_len32 dhsBytes_len32 encOutVal38 encOutVal38_eq hbAliceId_len32 hbBobId_len32
   hbSpk_len32 pk0Val38 pk0Val38_eq pkEkVal38 pkEkVal38_eq ptBytes_lt32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 honestSaltsOfKeygen_clean38 pqxdhState_clean38_cases
   setupTraceN_length_34 ssClean38 step0Clean38 step1Clean38_ok_and_next stepView_step0Clean38
   stepView_step1Clean38 storedStatesN_clean38 visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
  (checkCleanPrefix38EventsKg cleanGhost38Kg cleanPrefix38EventsKg_of_check
   cleanPrefix38Kg_explains realCoins38_swap16_clean38)

/-! ## 1. Witness Event Slices & Pre-Evaluated N05 Implicit-Reject Key Schedule Literals -/

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private def n05Ev0Kg : RunEvent :=
  match traceKg with
  | [.run e, _, _] => e | _ => dummyRunEvent

private def n05Ev1Kg : RunEvent :=
  match traceKg with
  | [_, .run e, _] => e | _ => dummyRunEvent

private def n05Ev2Kg : RunEvent :=
  match traceKg with
  | [_, _, .run e] => e | _ => dummyRunEvent

private theorem n05TraceKg_eq :
    traceKg = [.run n05Ev0Kg, .run n05Ev1Kg, .run n05Ev2Kg] := rfl

private theorem n05Setup_clear_eq_hb :
    { setup with kyberCts := [] } =
      { Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup with kyberCts := [] } :=
  rfl

private theorem sameSetupAsHB_n05 : SameSetupAsHB setup where
  hopk := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.withOpk n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hopk
  haliceId := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.aliceId n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.haliceId
  hbobId := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.bobId n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hbobId
  hspk := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.spk n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hspk
  hkyberPk := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.kyberPk n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hkyberPk
  hkyberSk := (congrArg (fun w => w.kyberSec.drop 1) n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hkyberSk
  hregIdA := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.regIdA n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hregIdA
  hspkId := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.spkId n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hspkId
  hkpkId := (congrArg Symbolic.BugInjection.PQXDHSpqrSetup.kpkId n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hkpkId

private def n05Ev0Fast : RunEvent :=
  { party := "alice"
    cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
    input := bundleFast
    coins := cliCoins0
    exit := some (0, []) }

private def n05Ev1Fast : RunEvent :=
  { party := "alice"
    cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
    input := ptB
    coins := cB
    exit := some (0, sentWireFast) }

private def n05Ev2Fast : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := msg38N05Fast
    coins := rngMsg39
    exit := some (0, acceptMsg40) }

private theorem n05Trace_eq_fast :
    trace = [.run n05Ev0Fast, .run n05Ev1Fast, .run n05Ev2Fast] := by
  rw [← cliEventsN05_eq]
  unfold cliEvents evInit evSend evRecv n05Ev0Fast n05Ev1Fast n05Ev2Fast
  rw [bunBytes_eq, sentWireBytes_eq, msg38_n05_eq_fast]
  rfl

private def n05Ikm3Lit : HwBytes := dh3Lit ++ zeroSaltBytes
private def n05Ikm2Lit : HwBytes := dh2Lit ++ n05Ikm3Lit
private def n05Ikm1Lit : HwBytes := dh1Lit ++ n05Ikm2Lit
private def n05IkmLit : HwBytes := ff32Bytes ++ n05Ikm1Lit

private def n05PrkLit : HwBytes := [
  0xf6#8, 0x64#8, 0xb2#8, 0x64#8, 0x76#8, 0x61#8, 0x4d#8, 0x22#8, 0x21#8, 0x4f#8, 0x64#8, 0x8d#8,
  0xa0#8, 0x83#8, 0x87#8, 0x6b#8, 0x83#8, 0x93#8, 0x7d#8, 0x15#8, 0x08#8, 0x14#8, 0xd0#8, 0xa5#8,
  0x1b#8, 0x78#8, 0xd6#8, 0x1e#8, 0x5d#8, 0xa8#8, 0xac#8, 0x2c#8]
private def n05RkLit : HwBytes := [
  0x90#8, 0xef#8, 0x27#8, 0xd1#8, 0x72#8, 0x68#8, 0x3d#8, 0xd9#8, 0x52#8, 0xc7#8, 0x8d#8, 0x1a#8,
  0x35#8, 0x35#8, 0x21#8, 0x1c#8, 0x5e#8, 0x21#8, 0x76#8, 0xb9#8, 0x91#8, 0x1a#8, 0xca#8, 0x68#8,
  0xf5#8, 0xb3#8, 0x92#8, 0x97#8, 0x2a#8, 0x30#8, 0x52#8, 0xf9#8]
private def n05CkLit : HwBytes := [
  0x70#8, 0x46#8, 0xdb#8, 0x34#8, 0x48#8, 0x3d#8, 0xaa#8, 0xf2#8, 0xf4#8, 0x93#8, 0xf7#8, 0xea#8,
  0x6e#8, 0x5f#8, 0x09#8, 0xcc#8, 0xb4#8, 0x30#8, 0x96#8, 0xb1#8, 0x07#8, 0x9f#8, 0xbe#8, 0x00#8,
  0xa8#8, 0xe3#8, 0xce#8, 0x29#8, 0xb4#8, 0x7e#8, 0x7a#8, 0x71#8]
private def n05PqrLit : HwBytes := [
  0x29#8, 0x54#8, 0x3a#8, 0x7b#8, 0xd8#8, 0x6c#8, 0x08#8, 0x73#8, 0x46#8, 0x1e#8, 0x94#8, 0x3e#8,
  0x59#8, 0x06#8, 0x4f#8, 0xdd#8, 0xd7#8, 0x31#8, 0xcc#8, 0x3c#8, 0x0f#8, 0x05#8, 0x0d#8, 0xca#8,
  0x9d#8, 0x77#8, 0xf3#8, 0x8e#8, 0x0b#8, 0xa8#8, 0xc6#8, 0xd7#8]
private def n05ChPrkLit : HwBytes := [
  0xc4#8, 0x88#8, 0x56#8, 0xbf#8, 0x39#8, 0x08#8, 0x76#8, 0xe2#8, 0xbe#8, 0xb2#8, 0x36#8, 0x65#8,
  0x33#8, 0x3a#8, 0x60#8, 0xb3#8, 0xb4#8, 0xf7#8, 0x4f#8, 0x16#8, 0x6c#8, 0xd6#8, 0x74#8, 0x36#8,
  0xe0#8, 0x75#8, 0x4d#8, 0xc7#8, 0xcb#8, 0xbc#8, 0xea#8, 0x3d#8]
private def n05ChRkLit : HwBytes := [
  0xc3#8, 0x80#8, 0x9c#8, 0xb6#8, 0xc0#8, 0xf7#8, 0x16#8, 0xa7#8, 0x22#8, 0x45#8, 0x9c#8, 0xae#8,
  0xab#8, 0xf4#8, 0x02#8, 0x16#8, 0x59#8, 0x6b#8, 0x3b#8, 0x11#8, 0xa3#8, 0xd3#8, 0x98#8, 0xd0#8,
  0xeb#8, 0x1d#8, 0xb0#8, 0x83#8, 0xeb#8, 0x49#8, 0x62#8, 0x22#8]
private def n05ChLit : HwBytes := [
  0x06#8, 0xfd#8, 0xe9#8, 0xa5#8, 0x96#8, 0xf7#8, 0xe7#8, 0x78#8, 0x6d#8, 0xfd#8, 0x67#8, 0xfb#8,
  0xc5#8, 0x08#8, 0x9e#8, 0x9d#8, 0x81#8, 0x63#8, 0x7f#8, 0x67#8, 0xe5#8, 0x77#8, 0xa9#8, 0x5f#8,
  0x0e#8, 0xec#8, 0xb6#8, 0xa0#8, 0x94#8, 0xb9#8, 0xc7#8, 0x64#8]
private def n05SeedLit : HwBytes := [
  0xd2#8, 0xe2#8, 0x6e#8, 0x45#8, 0x80#8, 0x04#8, 0xa3#8, 0x8b#8, 0x27#8, 0xf7#8, 0x0a#8, 0x16#8,
  0xe2#8, 0xa1#8, 0xeb#8, 0x7d#8, 0x76#8, 0x4c#8, 0xca#8, 0xf4#8, 0xc8#8, 0x09#8, 0x93#8, 0x2e#8,
  0xbf#8, 0x7a#8, 0xa6#8, 0x38#8, 0x69#8, 0xd5#8, 0x42#8, 0x4f#8]
private def n05Cks1Lit : HwBytes := [
  0xdf#8, 0xd8#8, 0xf9#8, 0xdf#8, 0x97#8, 0xda#8, 0x23#8, 0x0c#8, 0x4b#8, 0xb9#8, 0xfe#8, 0xae#8,
  0x3e#8, 0x45#8, 0x54#8, 0x68#8, 0x00#8, 0x6a#8, 0x5f#8, 0x25#8, 0xb0#8, 0x12#8, 0xc1#8, 0x31#8,
  0x74#8, 0x72#8, 0xe6#8, 0xd0#8, 0x79#8, 0xce#8, 0x86#8, 0x60#8]
private def n05SaltLit : HwBytes := [
  0xa1#8, 0xdc#8, 0x73#8, 0x42#8, 0x1f#8, 0xb8#8, 0xa4#8, 0xd8#8, 0x8d#8, 0x0e#8, 0x0d#8, 0xb2#8,
  0x1d#8, 0xbd#8, 0x1f#8, 0x63#8, 0x9a#8, 0xec#8, 0xd5#8, 0x67#8, 0x88#8, 0xd4#8, 0xd0#8, 0x5c#8,
  0xb7#8, 0xe7#8, 0xa3#8, 0x43#8, 0x0f#8, 0x7f#8, 0x02#8, 0xb0#8]
private def n05ZPrkLit : HwBytes := [
  0xbd#8, 0x71#8, 0xa2#8, 0x78#8, 0xf6#8, 0xc4#8, 0xbf#8, 0xa8#8, 0x08#8, 0x53#8, 0xfc#8, 0x5d#8,
  0xd6#8, 0x56#8, 0x4b#8, 0x23#8, 0x4a#8, 0x37#8, 0x7c#8, 0x84#8, 0x0e#8, 0x8b#8, 0x87#8, 0x99#8,
  0x02#8, 0x39#8, 0xee#8, 0xa3#8, 0xe8#8, 0x06#8, 0x0a#8, 0x86#8]
private def n05ZCkLit : HwBytes := [
  0xa8#8, 0x23#8, 0x0e#8, 0xe7#8, 0x4d#8, 0x8a#8, 0xf2#8, 0x99#8, 0x2a#8, 0x76#8, 0xba#8, 0x3d#8,
  0xc0#8, 0xe2#8, 0xd3#8, 0xbe#8, 0x17#8, 0x46#8, 0xa2#8, 0xe5#8, 0x84#8, 0x2a#8, 0xe5#8, 0x64#8,
  0x28#8, 0x38#8, 0x57#8, 0x8a#8, 0x32#8, 0x7e#8, 0xba#8, 0x2d#8]
private def n05ZMkLit : HwBytes := [
  0xa8#8, 0x56#8, 0xd9#8, 0xe5#8, 0x35#8, 0x62#8, 0x2c#8, 0x5e#8, 0xd3#8, 0xba#8, 0x54#8, 0xfc#8,
  0xda#8, 0x9d#8, 0x4e#8, 0x1e#8, 0xdb#8, 0xa3#8, 0x4d#8, 0xed#8, 0xe5#8, 0xa1#8, 0x06#8, 0x77#8,
  0xa3#8, 0xe5#8, 0xbf#8, 0xd6#8, 0xd2#8, 0x9f#8, 0x6e#8, 0x32#8]
private def n05ZIvLit : HwBytes := [
  0x31#8, 0xbb#8, 0xdc#8, 0x41#8, 0x98#8, 0x50#8, 0xc6#8, 0x86#8, 0xad#8, 0xce#8, 0x97#8, 0xbf#8,
  0x7d#8, 0x78#8, 0x79#8, 0x77#8, 0x21#8, 0x4f#8, 0x9d#8, 0x55#8, 0x8d#8, 0xef#8, 0x69#8, 0x64#8,
  0x8d#8, 0xee#8, 0x8a#8, 0x49#8, 0xac#8, 0x28#8, 0x42#8, 0x2d#8]
private def n05ZHmacLit : HwBytes := [
  0x90#8, 0x4c#8, 0x2b#8, 0xd7#8, 0xb7#8, 0x00#8, 0x33#8, 0xec#8, 0x95#8, 0x6c#8, 0x22#8, 0xef#8,
  0x2e#8, 0xe7#8, 0xb5#8, 0x8c#8, 0x91#8, 0x25#8, 0x3c#8, 0x04#8, 0x50#8, 0xef#8, 0x93#8, 0xdf#8,
  0x63#8, 0x05#8, 0x0d#8, 0x54#8, 0x44#8, 0xf2#8, 0x96#8, 0x81#8]
private def n05APrkLit : HwBytes := [
  0xa4#8, 0x0f#8, 0x85#8, 0xf8#8, 0x11#8, 0xff#8, 0xbd#8, 0x46#8, 0x2f#8, 0xdf#8, 0xd6#8, 0x3e#8,
  0x40#8, 0x24#8, 0x88#8, 0x78#8, 0xb2#8, 0xba#8, 0xd0#8, 0xc0#8, 0xf2#8, 0xe1#8, 0x4e#8, 0x61#8,
  0x24#8, 0x22#8, 0x8d#8, 0xea#8, 0x7b#8, 0x3a#8, 0xbc#8, 0xc6#8]
private def n05ACkLit : HwBytes := [
  0xf9#8, 0xeb#8, 0x8d#8, 0x7f#8, 0xce#8, 0x5c#8, 0xd1#8, 0x3d#8, 0x33#8, 0xd2#8, 0x0c#8, 0x69#8,
  0xb3#8, 0x9b#8, 0x08#8, 0xa9#8, 0xe7#8, 0x4b#8, 0xbb#8, 0xb1#8, 0x6d#8, 0x19#8, 0x97#8, 0x54#8,
  0xe1#8, 0xcd#8, 0xe5#8, 0xcc#8, 0x14#8, 0xf9#8, 0x54#8, 0x74#8]
private def n05AMkLit : HwBytes := [
  0x0f#8, 0xbf#8, 0xef#8, 0xae#8, 0x75#8, 0x4f#8, 0xb9#8, 0x25#8, 0xd5#8, 0x92#8, 0x83#8, 0x63#8,
  0x57#8, 0xe5#8, 0x98#8, 0x55#8, 0x9d#8, 0x6d#8, 0x1e#8, 0xd5#8, 0xc4#8, 0xc6#8, 0x53#8, 0x48#8,
  0x9f#8, 0x0d#8, 0x3d#8, 0x14#8, 0x49#8, 0x01#8, 0x7a#8, 0x16#8]
private def n05AIvLit : HwBytes := [
  0xf2#8, 0x07#8, 0xc1#8, 0x39#8, 0x19#8, 0x9d#8, 0x07#8, 0x13#8, 0xab#8, 0xca#8, 0xdd#8, 0x34#8,
  0x8b#8, 0x92#8, 0xbf#8, 0xc6#8, 0x19#8, 0x74#8, 0xdd#8, 0x50#8, 0xb8#8, 0xc7#8, 0xae#8, 0x6a#8,
  0xed#8, 0xf0#8, 0xd6#8, 0x6d#8, 0xb4#8, 0xec#8, 0x62#8, 0x68#8]
private def n05AHmacLit : HwBytes := [
  0x7b#8, 0x00#8, 0x8f#8, 0xb9#8, 0x80#8, 0xd0#8, 0x8a#8, 0x07#8, 0x27#8, 0x4b#8, 0xe6#8, 0xdb#8,
  0xad#8, 0x1c#8, 0x4b#8, 0x2e#8, 0x58#8, 0x3e#8, 0xdc#8, 0x5b#8, 0x08#8, 0xb9#8, 0x8e#8, 0x90#8,
  0x10#8, 0x33#8, 0x08#8, 0x22#8, 0xaa#8, 0x97#8, 0xfa#8, 0xa2#8]

private def n05ExtraSinglesLit : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := [0x42#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := compKyberCt0Lit ++ [0x42#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05Ikm3Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05Ikm2Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05Ikm1Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := n05IkmLit }
  , { shapeTag := 50, ai := true, isPt := false, bytes := n05PrkLit }
  , { shapeTag := 54, ai := true, isPt := false, bytes := n05ChPrkLit }
  , { shapeTag := 57, ai := true, isPt := false, bytes := n05Cks1Lit }
  , { shapeTag := 58, ai := true, isPt := false, bytes := n05SeedLit }
  , { shapeTag := 60, ai := true, isPt := false, bytes := n05ZPrkLit }
  , { shapeTag := 64, ai := true, isPt := false, bytes := n05ZHmacLit }
  , { shapeTag := 65, ai := true, isPt := false, bytes := n05ZHmacLit.take 8 }
  , { shapeTag := 70, ai := true, isPt := false, bytes := n05APrkLit }
  , { shapeTag := 74, ai := true, isPt := false, bytes := n05AHmacLit }
  , { shapeTag := 75, ai := true, isPt := false, bytes := n05AHmacLit.take 8 } ]

private def n05ExtraCandsLit : List CandEntry :=
  n05ExtraSinglesLit ++
  (hkdf123CandsOf 51 52 53 pqxdhLabelBytes n05RkLit n05CkLit n05PqrLit ++
  (hkdf12CandsOf 55 56 whisperRatchetBytes n05ChRkLit n05ChLit ++
  (hkdf123CandsOf 61 62 63 whisperMsgKeysBytes n05ZCkLit n05ZMkLit n05ZIvLit ++
   hkdf123CandsOf 71 72 73 whisperMsgKeysBytes n05ACkLit n05AMkLit n05AIvLit)))

/-! ## 2. Kernel Certificates (`rfl_kernel` / `decide +kernel`, Pure Byte Literals) -/

private def checkN05Recv38Kg (ev : RunEvent) : Bool :=
  cmdEq ev.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (ev.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire ev.input with
  | none => false
  | some p =>
    (p.version == 4) &&
    (p.signedPreKeyId == 1#32) &&
    (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) &&
    (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVal38) &&
    (p.kyberCiphertext == some (kyberKey (compKyberCt0 ++ [0x42#8]))) &&
    (p.message == encOutVal38) &&
    (preKeySpqrIndex p == (1 : UInt32))

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N05KemCiphertextPrefixSliceCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem n05_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n05KgFilesA) (filesOf n05KgFilesB) =
      true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_events_compat :
    checkEventsCompat keygenSetup setup [.run n05Ev0Kg, .run n05Ev1Kg, .run n05Ev2Kg] trace =
      true := by
  rw [n05Trace_eq_fast]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_clean_prefix :
    checkCleanPrefix38EventsKg keygenSetup setup n05Ev0Kg n05Ev1Kg = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_recv_check : checkN05Recv38Kg n05Ev2Kg = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_inner_canon_check :
    checkInnerWireCanonicalAt 0 n05Ev2Kg.input = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem adTailFast_eq_n05 : adTailFast = adTailLit := by
  unfold adTailFast peerIkFast; rw [pk5Fast_eq, sentWireInner_eq]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem adFast_eq_n05 : adFast = adLit := by
  unfold adFast myIkFast; rw [pk0Fast_eq, adTailFast_eq_n05]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem encHmacFast_eq_n05 : encHmacFast = encHmacLit := by
  unfold encHmacFast; rw [akMkFast_eq, adFast_eq_n05]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Prk : hmacSha256Fast zeroSaltBytes n05IkmLit = n05PrkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Rk : hkdfBlock1Fast n05PrkLit pqxdhLabelBytes = n05RkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Ck : hkdfBlock2Fast n05PrkLit pqxdhLabelBytes = n05CkLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05Rk]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Pqr : hkdfBlock3Fast n05PrkLit pqxdhLabelBytes = n05PqrLit := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq, eq_n05Ck]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ChPrk : hmacSha256Fast n05RkLit dh4Lit = n05ChPrkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ChRk : hkdfBlock1Fast n05ChPrkLit whisperRatchetBytes = n05ChRkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Ch : hkdfBlock2Fast n05ChPrkLit whisperRatchetBytes = n05ChLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05ChRk]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Cks1 : hmacSha256Fast n05ChLit [0x02#8] = n05Cks1Lit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Seed : hmacSha256Fast n05ChLit [0x01#8] = n05SeedLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ZPrk : hmacSha256Fast zeroSaltBytes n05SeedLit = n05ZPrkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ZCk : hkdfBlock1Fast n05ZPrkLit whisperMsgKeysBytes = n05ZCkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ZMk : hkdfBlock2Fast n05ZPrkLit whisperMsgKeysBytes = n05ZMkLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05ZCk]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ZIv : hkdfBlock3Fast n05ZPrkLit whisperMsgKeysBytes = n05ZIvLit := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq, eq_n05ZMk]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ZHmac : hmacSha256Fast n05ZMkLit adLit = n05ZHmacLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05APrk : hmacSha256Fast encSaltLit n05SeedLit = n05APrkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05ACk : hkdfBlock1Fast n05APrkLit whisperMsgKeysBytes = n05ACkLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05AMk : hkdfBlock2Fast n05APrkLit whisperMsgKeysBytes = n05AMkLit := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq, eq_n05ACk]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05AIv : hkdfBlock3Fast n05APrkLit whisperMsgKeysBytes = n05AIvLit := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq, eq_n05AMk]; exact eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05AHmac : hmacSha256Fast n05AMkLit adLit = n05AHmacLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem eq_n05Salt :
    spqrKeyBytes (spqrChainKeyFast n05PqrLit spqrA2BBytes spqrIdx1Bytes) = n05SaltLit :=
  eq_of_beq (by rfl_kernel)

set_option maxRecDepth 400000 in
private theorem n05_mac_disjoint_lit :
    ((computeTrMacFast zeroSaltBytes n05SeedLit ([0x05#8] ++ pk0Lit) ([0x05#8] ++ pk5Lit)
        sentWireInnerLit != encHmacLit.take 8) &&
     (computeTrMacFast n05SaltLit n05SeedLit ([0x05#8] ++ pk0Lit) ([0x05#8] ++ pk5Lit)
        sentWireInnerLit != encHmacLit.take 8)) = true := by
  unfold computeTrMacFast
  rw [Symbolic.BugInjection.Proofs.RealPrims.NoCollision.whisperMessageKeysBytes,
      ofByteArray_toUTF8_eq "WhisperMessageKeys"]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem allDagCands38_tag_le_42 :
    (allDagCands38.all fun c => decide (c.shapeTag ≤ 42)) = true := by
  rw [allDagCands38_eq]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_nocol_lit :
    noCandCollisionHsBool ((coreSingleCands38Lit ++ tailDagCands38Lit) ++ n05ExtraCandsLit)
      (coreSingleCands38Lit ++ tailDagCands38Lit) (anchorSfxs38Of ck0Lit) = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq_n05 :
    pqxdhSerNameBytes = [utf8HwBytes "alice", utf8HwBytes "bob"] := by
  unfold pqxdhSerNameBytes
  rw [ofByteArray_toUTF8_eq "alice", ofByteArray_toUTF8_eq "bob"]

set_option maxRecDepth 400000 in
private theorem n05_extra_lit :
    extraLeavesDisjointBool ((coreSingleCands38Lit ++ tailDagCands38Lit) ++ n05ExtraCandsLit)
      (anchorSfxs38Of ck0Lit) (extraSetupLeavesKg keygenSetup) = true := by
  unfold extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq_n05]
  rfl_kernel

/-! ## 3. Generic Structural & `InDag` Helpers -/

private theorem list_eq_three_splits_n05 {α : Type} {a b c x : α} {xs ys : List α}
    (h : [a, b, c] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b, c]) ∨
    (xs = [a] ∧ x = b ∧ ys = [c]) ∨
    (xs = [a, b] ∧ x = c ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · simp at h

private theorem extraLeavesDisjointBool_dup_left_n05 {cs extraCs : List CandEntry}
    {anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (h : extraLeavesDisjointBool (cs ++ extraCs) anchorSfxs extraLeaves = true) :
    extraLeavesDisjointBool (cs ++ (cs ++ extraCs)) anchorSfxs extraLeaves = true := by
  unfold extraLeavesDisjointBool at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨?_, h2⟩, h3⟩, h4⟩, ?_⟩
  · rw [List.all_eq_true] at h1 ⊢
    intro e he
    have h1e := List.all_eq_true.mp (h1 e he)
    rw [List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact h1e c (List.mem_append_left _ hc1)
    · exact h1e c hc2
  · rw [List.all_eq_true] at h5 ⊢
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact h5 c (List.mem_append_left _ hc1)
    · exact h5 c hc2

private theorem n05_nocol :
    noCandCollisionHsBool (allDagCands38 ++ n05ExtraCandsLit) allDagCands38 anchorSfxs38 = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq]
  exact n05_nocol_lit

private theorem n05_extra :
    extraLeavesDisjointBool (allDagCands38 ++ (allDagCands38 ++ n05ExtraCandsLit))
      anchorSfxs38 (extraSetupLeavesKg keygenSetup) = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq]
  exact extraLeavesDisjointBool_dup_left_n05 n05_extra_lit

private theorem mem_of_idx_n05 : ∀ {α : Type} {xs : List α} (i : Nat) {x : α},
    xs[i]? = some x → x ∈ xs
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, h => by injection h with h'; subst h'; exact List.mem_cons_self
  | _, _ :: _, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_idx_n05 i h)

private theorem mem_allDag_single_n05 (i : Nat) {c : CandEntry}
    (h : coreSingleCands38[i]? = some c) : c ∈ allDagCands38 :=
  List.mem_append_left _ (mem_of_idx_n05 i h)

private theorem mem_extra_single_n05 (i : Nat) {c : CandEntry}
    (h : n05ExtraSinglesLit[i]? = some c) :
    c ∈ allDagCands38 ++ n05ExtraCandsLit :=
  List.mem_append_right _ (List.mem_append_left _ (mem_of_idx_n05 i h))

private theorem listCovers_change_shapeFn {pts : List DY.Bytes} {sf₁ sf₂ : Nat → DY.Bytes}
    {cs : List CandEntry} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (heq : ∀ c ∈ cs, c.shapeTag ≠ 0 → sf₁ c.shapeTag = sf₂ c.shapeTag)
    (h : ListCovers pts sf₁ cs xs) :
    ListCovers pts sf₂ cs xs := by
  intro x hx
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := h x hx
  exact ⟨c, hc, h1, h2, fun hnz => (h3 hnz).trans (heq c hc hnz), h4⟩

private theorem inDag_change_shapeFn {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf₁ sf₂ : Nat → DY.Bytes} {cs : List CandEntry}
    {t : DY.Bytes} {bs : HwBytes}
    (heq : ∀ c ∈ cs, c.shapeTag ≠ 0 → sf₁ c.shapeTag = sf₂ c.shapeTag)
    (h : InDag interp S g pts sf₁ cs t bs) :
    InDag interp S g pts sf₂ cs t bs :=
  ⟨h.1, listCovers_change_shapeFn heq h.2⟩

private theorem hkdfBlock2Fast_of_b1_n05 (prk info : HwBytes) :
    hmacSha256Fast prk (hkdfBlock1Fast prk info ++ (info ++ [2#8])) = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq]

private theorem hkdfBlock3Fast_of_b2_n05 (prk info : HwBytes) :
    hmacSha256Fast prk (hkdfBlock2Fast prk info ++ (info ++ [3#8])) = hkdfBlock3Fast prk info := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq]

private theorem inDag_hkdf123_n05 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag1 tag2 tag3 : Nat} {tprk : DY.Bytes} {infoB : ByteArray}
    {prkBs infoBs t1 t2 t3 : HwBytes}
    (hReal : DY.Libsignal.Composed.Refinement.Cli.RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs)
    (hinfo : DY.Libsignal.Composed.Refinement.ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1)
    (ht2 : hkdfBlock2Fast prkBs infoBs = t2)
    (ht3 : hkdfBlock3Fast prkBs infoBs = t3)
    (hsh1 : tag1 ≠ 0 →
      (gamma' interp S g (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 →
      (gamma' interp S g (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag2)
    (hsh3 : tag3 ≠ 0 →
      (gamma' interp S g (hkdfBlock3 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag3)
    (hsub : hkdf123CandsOf tag1 tag2 tag3 infoBs t1 t2 t3 ⊆ cs) :
    InDag interp S g pts shapeFn cs (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock3 tprk (DY.Literal.literalToBytes infoB)) t3 := by
  have dInfo : InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes infoB) infoBs :=
    inDag_litBytes hinfo (hsub (mem_of_idx_n05 0 rfl))
  have dB1 : InDag interp S g pts shapeFn cs (litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx_n05 1 rfl))
  have dB2 : InDag interp S g pts shapeFn cs (litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx_n05 2 rfl))
  have dB3 : InDag interp S g pts shapeFn cs (litByte 3) [0x03#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx_n05 3 rfl))
  have dC1 := inDag_concat dInfo dB1 rfl (hsub (mem_of_idx_n05 4 rfl))
  have dT1 := inDag_kdf hReal hprk dC1 ht1 hsh1 (hsub (mem_of_idx_n05 9 rfl))
  have dC2a := inDag_concat dInfo dB2 rfl (hsub (mem_of_idx_n05 5 rfl))
  have dC2 := inDag_concat dT1 dC2a rfl (hsub (mem_of_idx_n05 6 rfl))
  have hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2 := by
    rw [← ht1, hkdfBlock2Fast_of_b1_n05, ht2]
  have dT2 := inDag_kdf hReal hprk dC2 hb2 hsh2 (hsub (mem_of_idx_n05 10 rfl))
  have dC3a := inDag_concat dInfo dB3 rfl (hsub (mem_of_idx_n05 7 rfl))
  have dC3 := inDag_concat dT2 dC3a rfl (hsub (mem_of_idx_n05 8 rfl))
  have hb3 : hmacSha256Fast prkBs (t2 ++ (infoBs ++ [0x03#8])) = t3 := by
    rw [← ht2, hkdfBlock3Fast_of_b2_n05, ht3]
  have dT3 := inDag_kdf hReal hprk dC3 hb3 hsh3 (hsub (mem_of_idx_n05 11 rfl))
  exact ⟨dT1, dT2, dT3⟩

private theorem inDag_hkdf12_n05 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {cs : List CandEntry}
    {tag1 tag2 : Nat} {tprk : DY.Bytes} {infoB : ByteArray}
    {prkBs infoBs t1 t2 : HwBytes}
    (hReal : DY.Libsignal.Composed.Refinement.Cli.RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs)
    (hinfo : DY.Libsignal.Composed.Refinement.ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1)
    (ht2 : hkdfBlock2Fast prkBs infoBs = t2)
    (hsh1 : tag1 ≠ 0 →
      (gamma' interp S g (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 →
      (gamma' interp S g (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag2)
    (hsub : hkdf12CandsOf tag1 tag2 infoBs t1 t2 ⊆ cs) :
    InDag interp S g pts shapeFn cs (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 := by
  have dInfo : InDag interp S g pts shapeFn cs (DY.Literal.literalToBytes infoB) infoBs :=
    inDag_litBytes hinfo (hsub (mem_of_idx_n05 0 rfl))
  have dB1 : InDag interp S g pts shapeFn cs (litByte 1) [0x01#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx_n05 1 rfl))
  have dB2 : InDag interp S g pts shapeFn cs (litByte 2) [0x02#8] :=
    inDag_litBytes (by decide) (hsub (mem_of_idx_n05 2 rfl))
  have dC1 := inDag_concat dInfo dB1 rfl (hsub (mem_of_idx_n05 3 rfl))
  have dT1 := inDag_kdf hReal hprk dC1 ht1 hsh1 (hsub (mem_of_idx_n05 6 rfl))
  have dC2a := inDag_concat dInfo dB2 rfl (hsub (mem_of_idx_n05 4 rfl))
  have dC2 := inDag_concat dT1 dC2a rfl (hsub (mem_of_idx_n05 5 rfl))
  have hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2 := by
    rw [← ht1, hkdfBlock2Fast_of_b1_n05, ht2]
  have dT2 := inDag_kdf hReal hprk dC2 hb2 hsh2 (hsub (mem_of_idx_n05 7 rfl))
  exact ⟨dT1, dT2⟩

private theorem symDec_symEnc_mem_eq_n05 {k iv k' iv' m u : DY.Bytes}
    (hu : u ∈ (DY.SymEnc.symDec k iv (DY.SymEnc.symEnc k' iv' m)).toList) : u = m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.symEnc, DY.SymEnc.CanSymEnc.symDec,
    DY.SymEnc.CanSymEnc.symEnc, DY.SymEnc.instCanSymEncBytes] at hu
  rw [DY.BytesView.view_pack] at hu
  dsimp only at hu
  split_ifs at hu
  · simp only [Option.toList_some, List.mem_singleton] at hu; exact hu
  · simp only [Option.toList_none, List.not_mem_nil] at hu

private theorem spqrRecv_initB2A_mem_salts_n05 {pqr pqRatchet : DY.Bytes} {idx : UInt32}
    (hidx : idx = 0 ∨ idx = 1) :
    ∀ k ∈ ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit pqr spqrB2A) pqRatchet idx).map (·.2)).toList,
      k ∈ [DY.Spqr.zeroKey, DY.Spqr.spqrChainKey pqr spqrA2B (DY.Spqr.spqrIdx 1)] := by
  intro k hk
  unfold DY.Spqr.spqrRecv at hk
  cases hempty : DY.Spqr.spqrEmptyMsg pqRatchet with
  | true => simp [hempty] at hk
  | false =>
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hk
    have hv : (DY.Spqr.spqrInit pqr spqrB2A).view? DY.Spqr.InitState.SubF = some ⟨pqr, spqrB2A⟩ :=
      DY.BytesView.view_pack _
    have hdir : DY.Spqr.spqrParamsDir? spqrB2A = some .b2a := by
      dsimp only [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams,
        DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral,
        DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes]
      rw [DY.BytesView.view_pack]; rfl
    rw [hv] at hk; dsimp only at hk; rw [hdir] at hk
    rcases hidx with rfl | rfl
    · simp only [↓reduceIte, Option.map_some, Option.toList_some, List.mem_singleton] at hk
      subst hk; exact List.mem_cons_self
    · simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte, DY.Spqr.Direction.flip,
        Option.map_some, Option.toList_some, List.mem_singleton] at hk
      subst hk; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem not_macTagForgeryOrCollisionKg_of_ne {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {honest : List DY.Bytes} {msg : TRSignalMsg} {ctxs : List TrialCtxKg}
    (hne : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed → ∀ k ∈ ctx.ownSalts,
      gamma interp S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) ≠
        gamma interp S g msg.mac) :
    ¬ MacTagForgeryOrCollisionKg interp S g known honest msg ctxs := by
  rintro (⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩ | ⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩)
  · exact hne ctx hctx seed hseed k hk heq
  · exact hne ctx hctx seed hseed k hk heq

/-! ## 4. Extended Shape Table (`tags 1..42` + N05 Trial Tags `50..75`) & `NoBareRand16` -/

private def ctN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  DY.Concat.concat (canonicalOut tr₁).ct (litOf [0x42#8])

private def rejN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  DY.PQKem.kemRejKey (randTerm 16 64) (ctN05Term tr₁)

private def ikmN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  pqxdhIkm
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
    (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32))
    none (rejN05Term tr₁)

private def keysN05Term (tr₁ : ExecTrace) : HandshakeKeys :=
  pqxdhKdf (ikmN05Term tr₁)

private def chN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  (createChain (keysN05Term tr₁).rk (DY.DiffieHellman.dhPk (randTerm 10 32))
    (randTerm (tr₁.length + 2) 32)).2

private def cks1N05Term (tr₁ : ExecTrace) : DY.Bytes := (kdfCk (chN05Term tr₁)).1
private def seedN05Term (tr₁ : ExecTrace) : DY.Bytes := (kdfCk (chN05Term tr₁)).2

private def termOfTagN05 (tr₁ tr₂ : ExecTrace) (cl : Nat) (tag : Nat) : DY.Bytes :=
  if tag ≤ 42 then termOfTag38 tr₁ tr₂ cl tag
  else
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    let dh4 := agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)
    let prk := DY.KdfExtract.kdfExtract DY.Libsignal.TripleRatchet.zeroSalt (ikmN05Term tr₁)
    let rk := (keysN05Term tr₁).rk
    let ck := (keysN05Term tr₁).ck
    let pqr := (keysN05Term tr₁).pqr
    let chPrk := DY.KdfExtract.kdfExtract rk dh4
    let chRk := hkdfBlock1 chPrk (lit "WhisperRatchet")
    let ch := chN05Term tr₁
    let cks1 := cks1N05Term tr₁
    let seed := seedN05Term tr₁
    let encSalt0 := DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)
    let wmkInfo := lit "WhisperMessageKeys"
    let ad := DY.Concat.concat stA.myIk
      (DY.Concat.concat stA.peerIk (encWire tr₂ stA cl pq))
    let zPrk := DY.KdfExtract.kdfExtract DY.Spqr.zeroKey seed
    let zCk := hkdfBlock1 zPrk wmkInfo
    let zMk := hkdfBlock2 zPrk wmkInfo
    let zIv := hkdfBlock3 zPrk wmkInfo
    let zHmac := DY.KdfExtract.kdfExtract zMk ad
    let zMac := DY.Trunc.trunc8 zHmac
    let aPrk := DY.KdfExtract.kdfExtract encSalt0 seed
    let aCk := hkdfBlock1 aPrk wmkInfo
    let aMk := hkdfBlock2 aPrk wmkInfo
    let aIv := hkdfBlock3 aPrk wmkInfo
    let aHmac := DY.KdfExtract.kdfExtract aMk ad
    let aMac := DY.Trunc.trunc8 aHmac
    match tag with
    | 50 => prk | 51 => rk | 52 => ck | 53 => pqr
    | 54 => chPrk | 55 => chRk | 56 => ch | 57 => cks1 | 58 => seed
    | 60 => zPrk | 61 => zCk | 62 => zMk | 63 => zIv | 64 => zHmac | 65 => zMac
    | 70 => aPrk | 71 => aCk | 72 => aMk | 73 => aIv | 74 => aHmac | 75 => aMac
    | _ => randTerm 0 0

private def shapeFnN05 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ : ExecTrace) (cl : Nat) (tag : Nat) : DY.Bytes :=
  (gamma' interp S g (termOfTagN05 tr₁ tr₂ cl tag)).shape

private theorem shapeFn38_eq_shapeFnN05_le42 (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr₁ tr₂ : ExecTrace) (cl tag : Nat)
    (hle : tag ≤ 42) :
    shapeFn38 interp S g tr₁ tr₂ cl tag = shapeFnN05 interp S g tr₁ tr₂ cl tag := by
  simp [shapeFn38, shapeFnN05, termOfTagN05, hle]

private theorem ctN05_view_encap_none (tr₁ : ExecTrace) :
    (ctN05Term tr₁).view? DY.PQKem.Encap.SubF = none := by
  dsimp only [ctN05Term, DY.Concat.concat]
  exact view_pack_none (F₁ := DY.Concat.Concat.SubF) (F₂ := DY.PQKem.Encap.SubF) _ (by decide)

private theorem errToOption_kemDecap_ctN05 (tr₁ : ExecTrace) :
    errToOption (DY.PQKem.kemDecap (randTerm 16 64) (ctN05Term tr₁)) = none := by
  unfold DY.PQKem.kemDecap DY.PQKem.instCanPQKemBytes
  dsimp only
  rw [ctN05_view_encap_none]
  rfl

private theorem noBareRand16_clean38_n05 {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    NoBareRand16 interp ks g o.ek ∧
    NoBareRand16 interp ks g o.ct ∧
    NoBareRand16 interp ks g o.keys.ck ∧
    NoBareRand16 interp ks g o.keys.pqr ∧
    NoBareRand16 interp ks g stA.myIk ∧
    NoBareRand16 interp ks g stA.peerIk ∧
    NoBareRand16 interp ks g stA.rk ∧
    NoBareRand16 interp ks g stA.dhs ∧
    NoBareRand16 interp ks g stA.cks ∧
    NoBareRand16 interp ks g stA.sid ∧
    NoBareRand16 interp ks g stA.spqr ∧
    NoBareRand16 interp ks g (encSt tr₂ stA 64).cks ∧
    NoBareRand16 interp ks g (encSt tr₂ stA 64).spqr ∧
    NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (randTerm tr₂.length 32) := by
  intro tr₁ tr₂ o stA pq
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have nr0 : NoBareRand16 interp ks g (randTerm 0 32) := .rand 0 32 (by omega)
  have nr5 : NoBareRand16 interp ks g (randTerm 5 32) := .rand 5 32 (by omega)
  have nr10 : NoBareRand16 interp ks g (randTerm 10 32) := .rand 10 32 (by omega)
  have nrEk : NoBareRand16 interp ks g (randTerm tr₁.length 32) := .rand _ 32 (by omega)
  have nrE0 : NoBareRand16 interp ks g (randTerm (tr₁.length + 1) 32) := .rand _ 32 (by omega)
  have nrDhs : NoBareRand16 interp ks g (randTerm (tr₁.length + 2) 32) := .rand _ 32 (by omega)
  have nrPt : NoBareRand16 interp ks g (randTerm tr₂.length 32) := .rand _ 32 (by omega)
  have nrC : NoBareRand16 interp ks g (randTerm (tr₂.length + 1) 64) := .rand _ 64 (by omega)
  have nEk : NoBareRand16 interp ks g o.ek := .dhPk nrEk
  have nCt : NoBareRand16 interp ks g o.ct := .kemEncap .kemPk_rand16 nrE0
  have nSs : NoBareRand16 interp ks g
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2 :=
    .kemSS .kemPk_rand16 nrE0
  have nIkm := noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
    (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk)
    (fun _ h => nomatch h) nSs
  have nRk0 : NoBareRand16 interp ks g o.keys.rk := (noBareRand16_pqxdhKdf nIkm).1
  have nCk0 : NoBareRand16 interp ks g o.keys.ck := (noBareRand16_pqxdhKdf nIkm).2.1
  have nPqr0 : NoBareRand16 interp ks g o.keys.pqr := (noBareRand16_pqxdhKdf nIkm).2.2
  have nMyIk : NoBareRand16 interp ks g stA.myIk := noBareRand16_serializedIk (.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g stA.peerIk := noBareRand16_serializedIk (.dhPk nr5)
  have nDh4 := noBareRand16_agree_dhPk nr10 nrDhs
  have nStARk : NoBareRand16 interp ks g stA.rk := (noBareRand16_kdfRk nRk0 nDh4).1
  have nCks0 : NoBareRand16 interp ks g stA.cks := (noBareRand16_kdfRk nRk0 nDh4).2
  have nSid : NoBareRand16 interp ks g stA.sid := .concat (.dhPk nrDhs) nRk0
  have nSpqr0 : NoBareRand16 interp ks g stA.spqr := .spqrInit nPqr0 (.lit _)
  have nCks1 : NoBareRand16 interp ks g (encSt tr₂ stA 64).cks := (noBareRand16_kdfCk nCks0).1
  have nSpqr1 : NoBareRand16 interp ks g (encSt tr₂ stA 64).spqr := .spqrSendState nSpqr0 nrC
  have nEncSalt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 pq) := by
    rw [encSalt_self]
    change NoBareRand16 interp ks g (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr _) _).2.1
    rw [spqrSend_spqrInit_key]
    exact .spqrChainKey nPqr0 (.lit _) (.lit _)
  have nSeed0 : NoBareRand16 interp ks g (kdfCk stA.cks).2 := (noBareRand16_kdfCk nCks0).2
  have nAkCk := (noBareRand16_trMsgKeys nEncSalt nSeed0).1
  have nAkMk := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.1
  have nAkIv := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.2
  have nWire : NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) :=
    .trWire _ _ _ _ (.dhPk nrDhs) (.sym nAkCk nAkIv nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) :=
    noBareRand16_computeMac nAkMk nMyIk nPeerIk nWire
  have nOut : NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) := .concat nWire nMac
  exact ⟨nEk, nCt, nCk0, nPqr0, nMyIk, nPeerIk, nStARk, nrDhs, nCks0, nSid, nSpqr0,
    nCks1, nSpqr1, nWire, nOut, nrPt⟩

private theorem noBareRand16_concatPrefixes_n05 {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, NoBareRand16 interp ks g p) → NoBareRand16 interp ks g tail →
      NoBareRand16 interp ks g (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by rw [concatPrefixes_nil]; exact ht
  | p :: ps, tail, hps, ht => by
    rw [concatPrefixes_cons]
    exact .concat (hps p List.mem_cons_self)
      (noBareRand16_concatPrefixes_n05 (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

private theorem noBareRand16_trStateProxyRoots_n05 {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let sts : List (DY.PersistentLocalState.LocalState TRState) :=
      [⟨"alice", canonicalStA tr₁⟩, ⟨"alice", encSt tr₂ (canonicalStA tr₁) 64⟩]
    (∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, NoBareRand16 interp ks g p) ∧
    (∀ ls ∈ sts,
      NoBareRand16 interp ks g (stateAnchorPair ls).1 ∧
      NoBareRand16 interp ks g (stateAnchorPair ls).2) := by
  intro tr₁ tr₂ sts
  obtain ⟨_, _, nCk0, _, nMyIk, nPeerIk, nStARk, nDhs, nCks0, nSid, nSpqr0, nCks1, nSpqr1, _, _, _⟩ :=
    noBareRand16_clean38_n05 (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  have hbool : ∀ b, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b,
      NoBareRand16 interp ks g p := by
    intro b p hp
    obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hp; subst hp; exact .lit ba
  have hnat : ∀ n, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n,
      NoBareRand16 interp ks g p := by
    intro n
    induction n with
    | zero => intro p hp; rw [slowNat_serialize_zero] at hp; exact hbool false p hp
    | succ n ih =>
      intro p hp; rw [slowNat_serialize_succ] at hp
      rcases List.mem_append.mp hp with hb | hn
      · exact hbool true p hb
      · exact ih p hn
  have hu32 : ∀ u : UInt32,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize u,
      NoBareRand16 interp ks g p := by
    intro u p hp
    obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton u
    rw [hser, List.mem_singleton] at hp; subst hp; exact .lit ba
  have nEmpty : NoBareRand16 interp ks g (_root_.Comparse.BytesLike.empty (Bytes := DY.Bytes)) :=
    .lit ByteArray.empty
  have nPk10 : NoBareRand16 interp ks g (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    .dhPk (.rand 10 32 (by omega))
  have nTail : NoBareRand16 interp ks g (recvTailTerm (recvChain1 tr₁)) := by
    unfold recvTailTerm
    refine noBareRand16_concatPrefixes_n05 ?_ nEmpty
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hu32 _ p h1
    · exact hnat _ p h2
  have nStr : ∀ s : String,
      ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s,
      NoBareRand16 interp ks g p := by
    intro s p hp
    rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hn | rfl
    · exact hnat _ p hn
    · exact .lit _
  constructor
  · intro ls hls p hp
    rcases List.mem_cons.mp hls with rfl | hls'
    · unfold trStateProxyRoots at hp
      dsimp only [stateAnchorPair, canonicalStA, iniAliceStartState, List.getLast?] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, or_assoc] at hp
      rcases hp with h | h | h | h | rfl | rfl | rfl | rfl | rfl | h | h | rfl | h |
        rfl | rfl | rfl | rfl | rfl | rfl | h | h
      · exact hbool true _ h
      · exact hbool false _ h
      · exact nStr _ _ h
      · exact nStr _ _ h
      · exact nMyIk
      · exact nPeerIk
      · exact nStARk
      · exact nDhs
      · exact nCks0
      · exact hu32 _ _ h
      · exact hu32 _ _ h
      · exact nSid
      · exact hnat _ _ h
      · exact nSpqr0
      · exact nEmpty
      · exact nCk0
      · exact nTail
      · exact nPk10
      · exact nCk0
      · exact hu32 _ _ h
      · exact hnat _ _ h
    · rcases List.mem_cons.mp hls' with rfl | hnil; swap; · cases hnil
      unfold trStateProxyRoots at hp
      dsimp only [stateAnchorPair, encSt, canonicalStA, iniAliceStartState, List.getLast?] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, or_assoc] at hp
      rcases hp with h | h | h | h | rfl | rfl | rfl | rfl | rfl | h | h | rfl | h |
        rfl | rfl | rfl | rfl | rfl | rfl | h | h
      · exact hbool true _ h
      · exact hbool false _ h
      · exact nStr _ _ h
      · exact nStr _ _ h
      · exact nMyIk
      · exact nPeerIk
      · exact nStARk
      · exact nDhs
      · exact nCks1
      · exact hu32 _ _ h
      · exact hu32 _ _ h
      · exact nSid
      · exact hnat _ _ h
      · exact nSpqr1
      · exact nEmpty
      · exact nCk0
      · exact nTail
      · exact nPk10
      · exact nCk0
      · exact hu32 _ _ h
      · exact hnat _ _ h
  · intro ls hls
    rcases List.mem_cons.mp hls with rfl | hls'
    · exact ⟨nCk0, nTail⟩
    · rcases List.mem_cons.mp hls' with rfl | hnil; swap; · cases hnil
      exact ⟨nCk0, nTail⟩

/-! ## 5. Main `SpecHalf` Disproof (`spec_half_keygen`) -/

/-- `N05KemCiphertextPrefixSliceCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf n05KgFilesA) (filesOf n05KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n05KgFilesA) (filesOf n05KgFilesB) elf)
      traceKg := by
  rw [n05TraceKg_eq]
  have hrecv := n05_recv_check
  unfold checkN05Recv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire n05Ev2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rw [hp] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hpm⟩, hspqrIdx⟩ := hmatch
  have hcan : InnerWireCanonical p := by
    obtain ⟨p', hp', hcan'⟩ := (innerWireCanonical_of_check n05_inner_canon_check).1
    rw [hp] at hp'; injection hp' with hpeq; subst hpeq; exact hcan'
  have hcompat := keygenCompatLegacy_of_check n05_compat
  have hpre := cleanPrefix38EventsKg_of_check n05_clean_prefix
  have hw := sameSetupAsHB_n05
  intro interp r hfit
  dsimp only [cliCompShapeKeygen] at interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol
  subst hks
  have hcompat' : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
    rw [hdirA, hdirB]; exact hcompat
  have hA : keygenSetup.alice = "alice" := rfl
  have hB : keygenSetup.bob = "bob" := rfl
  have hnA : keygenSetup.nA = 0 := rfl
  have hnB : keygenSetup.nB = 0 := rfl
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ | hcol
  · -- Branch 1: Full `ExplainsKeygen` refuted via `ForwardProj` + `not_explains_n05`
    refine not_explainsKeygen_of_legacy hc hreal hcompat' n05_events_compat ?_ gN ssN visN hexp
    intro _ r0 _ _ _ _ hpinned _
    exact not_explains_n05 hpinned.1.1.1
  · -- Branch 2: `CollisionAfterExplainedPrefixKeygen`
    rcases hcol with ⟨evs₁, ev, evs₂, gN, ssN, visN, heq, hexp, hnext⟩
    rcases list_eq_three_splits_n05 heq with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · -- Call 0 (`init`): cannot collide
      injection hev with hev'; subst ev
      exact not_nextEventCollidesKeygen_init hpre.2.1 hnext
    · -- Call 1 (`send`, 9 B < 32 B): cannot collide
      injection hev with hev'; subst ev
      have hnoSR : checkNoExit0SendRecv [CliEventKg.run n05Ev0Kg] = true := by
        unfold checkNoExit0SendRecv; rw [hpre.2.1]; rfl
      have hpt : n05Ev1Kg.input.length < 32 := by
        rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        hnoSR hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt hexp hnext
    · -- Call 2 (`recv`, 1,570-byte `kyber_ciphertext`)
      injection hev with hev'; subst ev
      have hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb := hexp.1
      have hBob := extractBobPub_of_partyPublicMatches hc hcompat' hPub.2
      have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat' hw hBob
      obtain ⟨hCleanExp, hCleanNoRC⟩ :=
        cleanPrefix38Kg_explains hc hreal hwf hPub hcompat' hw hpre
      have hbobBk : activeBobBaseKeyKg keygenSetup [.run n05Ev0Kg, .run n05Ev1Kg] = none := by
        unfold activeBobBaseKeyKg DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hpre.2.2.2.1, hpre.2.1,
          hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rfl
      have hnext' : NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
          (realOpaqueSem interp) gN ssN visN [.run n05Ev0Kg, .run n05Ev1Kg] n05Ev2Kg := hnext
      unfold NextEventCollidesKeygen at hnext'
      dsimp only at hnext'
      rw [hRecvCmd, hbobBk] at hnext'
      obtain ⟨_, hcases⟩ := hnext'
      rcases hinp : n05Ev2Kg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hp; cases hp
      rw [hinp] at hcases hRecvHead hp
      rcases hcases with ⟨htag, _⟩ | ⟨p', hp', hbranch⟩
      · exact hRecvHead (by simp [htag])
      rw [hp] at hp'; injection hp' with hp_eq; subst hp_eq
      rcases hbranch with ⟨hact, _⟩ | ⟨_, _, _, hall⟩
      · cases hact.1
      -- Construct `x₀` on the clean 2-step `keygen` prefix `(cleanGhost38Kg, ssClean38, visClean38)`
      let tr₁ := setupTraceN keygenSetup
      let tr₂ := step0Clean38.next tr₁
      let o := canonicalOut tr₁
      let stA := canonicalStA tr₁
      let g := cleanGhost38Kg keygenSetup
      let S := realOpaqueSem interp
      let Ssw := swap16Sem interp keygenSetup
      let gsw := swap16Ghost g
      have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
      have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
      have h45 : (45 : Nat) = tr₂.length + 2 := by omega
      have h16 : g.σ 16 64 = keygenLrKyberSeed keygenSetup.coinsB := by
        simp [g, cleanGhost38Kg, KeygenSetup.fresh]
      have h16_in :
          (16, 64, keygenLrKyberSeed keygenSetup.coinsB) ∈ extraSetupLeavesKg keygenSetup := by
        simp [extraSetupLeavesKg, hnB]
      have hSpqrSwap := realSpqrSemantics_swap16Sem interp keygenSetup
      have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
      obtain ⟨hNB_ek, hNB_ct, _, hNB_pqr0, hNB_myIk, hNB_peerIk, _, hNB_dhs, _, _, _, _, _,
        hNB_wire, hNB_out, hNB_pt⟩ :=
        noBareRand16_clean38_n05 (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
      obtain ⟨hnb_roots, hnb_anc⟩ :=
        noBareRand16_trStateProxyRoots_n05 (interp := interp) (ks := keygenSetup) (g := g)
          hA hB hnA hnB
      let x₀ : PreKeyRepKg := ⟨o.ek, ctN05Term tr₁, encOut tr₂ stA 64 45⟩
      have hNB_ctN05 : NoBareRand16 interp keygenSetup g (ctN05Term tr₁) :=
        .concat hNB_ct (noBareRand16_litOf [0x42#8])
      have hγ_ek : gamma interp S g o.ek = pkEkVal38 := by
        rw [gamma_swap16_eq h16 hNB_ek, (gamma_o_ek_ct_real hreal hPinsSwap).1, pkEkVal38_eq]
      have hγ_ct0 : gamma interp S g o.ct = compKyberCt0 := by
        rw [gamma_swap16_eq h16 hNB_ct]; exact (gamma_o_ek_ct_real hreal hPinsSwap).2
      have hγ_ctN05 : gamma interp S g (ctN05Term tr₁) = compKyberCt0 ++ [0x42#8] := by
        dsimp only [ctN05Term]
        rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_concat, hγ_ct0,
            Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_litOf_eq]
      have dEncOut38 :=
        hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hγ_out : gamma interp S g (encOut tr₂ stA 64 45) = encOutVal38 := by
        rw [h45, gamma_swap16_eq h16 hNB_out, dEncOut38.1, encOutVal38_eq]
      have hpubA : pubBytes interp (keygenIkSec keygenSetup.coinsA) = pk0Val38 := by
        have hikA : keygenIkSec keygenSetup.coinsA = hbAliceId :=
          hcompat'.2.2.2.2.2.2.2.2.1.trans hw.haliceId
        rw [hikA]
        unfold pubBytes
        rw [interp_x25519Pub_real hreal hbAliceId_len32]
        exact pk0Val38_eq.symm
      have hx₀_mem : x₀ ∈ preKeyRepresentationsOnKeygen interp keygenSetup S g
          (runTraceN keygenSetup ssClean38) (tag :: body) := by
        obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
        have hk_ctN05 : (ctN05Term tr₁).AttackerKnows (runTraceN keygenSetup ssClean38) :=
          DY.Concat.attacker_knows_concat _ _ _ hk_ct
            (DY.Literal.attacker_knows_literalToBytes _ _)
        refine ⟨hk_ek, hk_ctN05, hk_encOut, ?_, p, hp, ?_⟩
        · refine ⟨p, hp, hbk.trans (congrArg ecKey hγ_ek.symm),
            hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ctN05.symm),
            hpm.trans hγ_out.symm, hver, hspkId,
            ⟨1#32, hkpkId, by decide, by decide⟩,
            hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
        · exact faithfulInner_of_gamma_encOut_generic interp S g tr₂ stA 64 45 p rfl rfl
            (hγ_out.trans hpm.symm) hcan
      have hcol2 := hall g ssClean38 (visClean38 tr₁) hCleanExp hCleanNoRC x₀ hx₀_mem
      -- Refute `BobSessionStartCollidesOrImplicitRejectsOnKeygen` on `x₀`
      rcases hcol2 with hkm | hbody
      · -- `KyberMismatchOnKeygen`: `ctN05Term` is `Concat`, not `Encap.SubF`
        exact not_kyberMismatchOnKeygen_of_view_none (ctN05_view_encap_none tr₁) hkm
      · dsimp only [x₀] at hbody
        have hparse_enc : DY.Libsignal.TripleRatchet.parseTrSignalMsg (encOut tr₂ stA 64 45) =
            some (encParsedMsg tr₂ stA 64 45) := parseTrSignalMsg_encOut tr₂ stA 64 45
        rw [hparse_enc] at hbody
        dsimp only at hbody
        -- Build extended `InDag` coverage under `shapeFnN05` over `csAll := allDagCands38 ++ n05ExtraCandsLit`
        let pts := [randTerm tr₂.length 32]
        let sf38 := shapeFn38 interp Ssw gsw tr₁ tr₂ 64
        let sfN05 := shapeFnN05 interp Ssw gsw tr₁ tr₂ 64
        let csAll := allDagCands38 ++ n05ExtraCandsLit
        have hsub : allDagCands38 ⊆ csAll := List.subset_append_left _ _
        have hsf_eq : ∀ c ∈ allDagCands38, c.shapeTag ≠ 0 → sf38 c.shapeTag = sfN05 c.shapeTag := by
          intro c hc _
          have hle : c.shapeTag ≤ 42 :=
            of_decide_eq_true (List.all_eq_true.mp allDagCands38_tag_le_42 c hc)
          exact shapeFn38_eq_shapeFnN05_le42 interp Ssw gsw tr₁ tr₂ 64 c.shapeTag hle
        have hProxyAll38 := listCovers_proxyRoots38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
        have hProxyAll : ListCovers (pts ++ []) sfN05 allDagCands38
            ((proxyRoots38 tr₁ tr₂ 64).flatMap fun t => (gamma' interp Ssw gsw t).memo) :=
          listCovers_change_shapeFn hsf_eq hProxyAll38
        have hv0 := stepView_step0Clean38 hA hB hnA hnB
        have hv1 := stepView_step1Clean38 hA hB hnA hnB
        let recvE0 : VisEntry :=
          { kind := .recv
            terms := [DY.DiffieHellman.dhPk (randTerm 10 32),
              DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
                (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
              DY.PQKem.kemPk (randTerm 16 64),
              DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
                (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))]
            layout := .bundle
            anchor := none }
        have hsends_eq : ((visClean38 tr₁).filter (·.kind == .send)).flatMap (·.terms) =
            [o.ek, o.ct, encOut tr₂ stA 64 45] := by
          unfold visClean38
          rw [hv0, hv1, List.filter_append]
          have hf0 : ((recvE0 ::
              (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
                [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
              (·.kind == .send)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · decide
            · rcases List.mem_append.mp hv' with hv1' | hv2'
              · rcases List.mem_cons.mp hv1' with rfl | hkc
                · decide
                · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkc; simp
              · simp only [List.mem_singleton] at hv2'; subst hv2'; simp [rngEntry]
          change ((recvE0 :: _).filter (·.kind == .send) ++ _).flatMap _ = _
          rw [hf0, List.nil_append]; rfl
        have hpts_eq : plaintextTermsKg (visClean38 tr₁) = [randTerm tr₂.length 32] := by
          unfold plaintextTermsKg visClean38
          rw [hv0, hv1, List.filter_append]
          have hf0 : ((recvE0 ::
              (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
                [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }])).filter
              (·.kind == .pt)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · decide
            · rcases List.mem_append.mp hv' with hv1' | hv2'
              · rcases List.mem_cons.mp hv1' with rfl | hkc
                · decide
                · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkc; simp
              · simp only [List.mem_singleton] at hv2'; subst hv2'; simp [rngEntry]
          change ((recvE0 :: _).filter (·.kind == .pt) ++ _).flatMap _ = _
          rw [hf0, List.nil_append, hlen2]; rfl
        have hProxySub : ListCovers (pts ++ []) sfN05 allDagCands38
            (([o.ek, o.ct, encOut tr₂ stA 64 45] ++
              ([⟨"alice", stA⟩, ⟨"alice", encSt tr₂ stA 64⟩] :
                List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
              [randTerm tr₂.length 32]).flatMap fun t => (gamma' interp Ssw gsw t).memo) := by
          intro entry hentry
          obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp hentry
          refine hProxyAll entry (List.mem_flatMap.mpr ⟨t, ?_, hmt⟩)
          rcases List.mem_append.mp ht with ht12 | ht3
          · rcases List.mem_append.mp ht12 with ht1 | ht2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1
              rcases ht1 with rfl | rfl | rfl
              · dsimp only [proxyRoots38, o, tr₁]; simp
              · dsimp only [proxyRoots38, o, tr₁]; simp
              · rw [h45]; dsimp only [proxyRoots38, stA, tr₁, tr₂]; simp
            · obtain ⟨ls, hls, hpls⟩ := List.mem_flatMap.mp ht2
              exact trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ 64 hls t hpls
          · rw [List.mem_singleton] at ht3; subst ht3
            dsimp only [proxyRoots38, tr₁, tr₂]; simp
        have hNoMemo : ∀ (newTerms : List DY.Bytes),
            (∀ t ∈ newTerms, NoBareRand16 interp keygenSetup g t) →
            (∀ t ∈ newTerms, ListCovers (pts ++ []) sfN05 csAll
              (gamma' interp Ssw gsw t).memo) →
            ¬ DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp keygenSetup S g
                (fun u => u.AttackerKnows (runTraceN keygenSetup ssClean38))
                (runTraceN keygenSetup ssClean38) (visClean38 tr₁) newTerms [] := by
          intro newTerms hNB_new hCov_new
          refine not_memoCollisionOnKeygen_of_candHsBool_swap16 (newPts := []) (shapeFn := sfN05)
            h16 h16_in (storedStatesN_clean38 hA hB hnA hnB) hsends_eq hpts_eq
            hNB_new (listCovers_flatMap_of_forall hCov_new)
            (fun t ht => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl
              · exact hNB_ek
              · exact hNB_ct
              · rw [h45]; exact hNB_out)
            (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact hNB_pt)
            hnb_roots hnb_anc ?_ hProxySub
            (anchors_mem_anchorSfxs38 hc hreal hSpqrSwap hPinsSwap) n05_nocol n05_extra
          intro i ls hget
          rcases pqxdhState_clean38_cases hA hB hnA hnB i ls hget with
            rfl | rfl | rfl | rfl | rfl | rfl
          · refine Or.inl ⟨.rand 0 32 (by omega), fun entry hentry =>
              hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
          · refine Or.inl ⟨.rand 5 32 (by omega), fun entry hentry =>
              hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
          · refine Or.inl ⟨.rand 10 32 (by omega), fun entry hentry =>
              hProxyAll entry (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, hentry⟩)⟩
          · refine Or.inr ⟨Or.inr rfl, 16, 64, by decide, rfl, h16 ▸ h16_in⟩
          · refine Or.inr ⟨Or.inl rfl, 22, 32, by decide, rfl, ?_⟩
            have h22 : g.σ 22 32 = keygenSpkSec keygenSetup.coinsA := by
              simp [g, cleanGhost38Kg, KeygenSetup.fresh, hnB]
            rw [h22]; simp [extraSetupLeavesKg, hnB]
          · refine Or.inr ⟨Or.inl rfl, 28, 64, by decide, rfl, ?_⟩
            have h28 : g.σ 28 64 = keygenLrKyberSeed keygenSetup.coinsA := by
              simp [g, cleanGhost38Kg, KeygenSetup.fresh, hnB]
            rw [h28]; simp [extraSetupLeavesKg, hnB]
        -- Lift core `InDag` entries from `sf38` / `allDagCands38` to `sfN05` / `csAll`
        have lift38 : ∀ {t : DY.Bytes} {bs : HwBytes},
            InDag interp Ssw gsw (pts ++ []) sf38 allDagCands38 t bs →
            InDag interp Ssw gsw (pts ++ []) sfN05 csAll t bs := fun h =>
          inDag_mono hsub (inDag_change_shapeFn hsf_eq h)
        have dR0 := lift38 hCoreSwap.1
        have dR5 := lift38 hCoreSwap.2.1
        have dR10 := lift38 hCoreSwap.2.2.1
        have dR16 := lift38 hCoreSwap.2.2.2.1
        have dREk := lift38 hCoreSwap.2.2.2.2.1
        have dRDhs := lift38 hCoreSwap.2.2.2.2.2.2.1
        have dRPt := lift38 hCoreSwap.2.2.2.2.2.2.2.1
        have dPkEk := lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.1
        have dKct := lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dMyIk := lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dPeerIk := lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dEncSalt38 :=
          lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dEncWire :=
          lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dEncMac :=
          lift38 hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dEncOut := lift38 dEncOut38
        have d42 : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (litOf [0x42#8]) [0x42#8] :=
          inDag_litOf (mem_extra_single_n05 0 rfl)
        have dKctLit : InDag interp Ssw gsw (pts ++ []) sfN05 csAll o.ct compKyberCt0Lit := by
          rwa [compKyberCt0_eq] at dKct
        have dCtN05 : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (ctN05Term tr₁)
            (compKyberCt0Lit ++ [0x42#8]) :=
          inDag_concat dKctLit d42 rfl (mem_extra_single_n05 1 rfl)
        -- Unfold `bobTrialsKeygen` on `x₀`
        unfold bobTrialsKeygen at hbody
        rw [hopk, hkpkId] at hbody
        have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by
          unfold bobPqskTerm?; simp
        dsimp only [Option.bind] at hbody
        rw [hpqsk1] at hbody
        dsimp only at hbody
        split_ifs at hbody with hguard
        · -- `ctxs = []`
          rcases hbody with hmemo | hmac
          · simp only [List.flatMap_nil, List.append_nil] at hmemo
            refine hNoMemo [o.ek, ctN05Term tr₁, encOut tr₂ stA 64 45] ?_ ?_ hmemo
            · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl
              · exact hNB_ek
              · exact hNB_ctN05
              · rw [h45]; exact hNB_out
            · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl
              · exact dPkEk.2
              · exact dCtN05.2
              · rw [h45]; exact dEncOut.2
          · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'
        · -- `ctxs = [ctx]` with implicit-reject `rejN05Term tr₁`
          rw [errToOption_kemDecap_ctN05, Option.getD_none] at hbody
          have hkeys_eq : pqxdhKdf (pqxdhIkm
                (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
                (agree o.ek (randTerm 5 32))
                (agree o.ek (randTerm 10 32))
                (Option.map (agree o.ek) none)
                (DY.PQKem.kemRejKey (randTerm 16 64) (ctN05Term tr₁))) = keysN05Term tr₁ := by
            change pqxdhKdf (pqxdhIkm
              (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) (randTerm 5 32))
              (agree (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) (randTerm 10 32))
              none (rejN05Term tr₁)) = keysN05Term tr₁
            rw [agree_dhPk_comm (randTerm 0 32) (randTerm 10 32),
              agree_dhPk_comm (randTerm tr₁.length 32) (randTerm 5 32),
              agree_dhPk_comm (randTerm tr₁.length 32) (randTerm 10 32)]
            rfl
          have hck_eq : (createChain (keysN05Term tr₁).rk
              (encParsedMsg tr₂ stA 64 45).ratchetKey (randTerm 10 32)).2 = chN05Term tr₁ := by
            change (createChain (keysN05Term tr₁).rk
              (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) (randTerm 10 32)).2 = _
            rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]
            rfl
          have hcons : consumeMessageKey
              { ratchetKey := (encParsedMsg tr₂ stA 64 45).ratchetKey,
                chainKey := chN05Term tr₁, index := 0, rIdx := 2 }
              (encParsedMsg tr₂ stA 64 45).counter =
              some (seedN05Term tr₁,
                { ratchetKey := (encParsedMsg tr₂ stA 64 45).ratchetKey,
                  chainKey := cks1N05Term tr₁, index := 1, rIdx := 2 }) := rfl
          have hskip : skippedSeeds
              { ratchetKey := (encParsedMsg tr₂ stA 64 45).ratchetKey,
                chainKey := chN05Term tr₁, index := 0, rIdx := 2 }
              (encParsedMsg tr₂ stA 64 45).counter = [] := rfl
          rw [hkeys_eq, hck_eq, hcons, hskip] at hbody
          dsimp only at hbody
          -- Build `InDag` for the entire N05 implicit-reject schedule under `(Ssw, gsw)`
          have dDh1 := inDag_agreeDhPk (tag := 17) (pkTag1 := 10) (pkTag2 := 12)
            (pk1 := pk0Fast) (pk2 := pk10Fast) (bs := dh1Fast)
            hc hreal dR0 dR10 hbAliceId_len32 hbSpk_len32 rfl rfl rfl
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (hsub (mem_allDag_single_n05 16 rfl)) (hsub (mem_allDag_single_n05 9 rfl))
            (hsub (mem_allDag_single_n05 11 rfl))
          have dDh2 := inDag_agreeDhPk (tag := 18) (pkTag1 := 13) (pkTag2 := 11)
            (pk1 := pkEkFast) (pk2 := pk5Fast) (bs := dh2Fast)
            hc hreal dREk dR5 b0Bytes_len32 hbBobId_len32 rfl rfl rfl
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (hsub (mem_allDag_single_n05 17 rfl)) (hsub (mem_allDag_single_n05 12 rfl))
            (hsub (mem_allDag_single_n05 10 rfl))
          have dDh3 := inDag_agreeDhPk (tag := 19) (pkTag1 := 13) (pkTag2 := 12)
            (pk1 := pkEkFast) (pk2 := pk10Fast) (bs := dh3Fast)
            hc hreal dREk dR10 b0Bytes_len32 hbSpk_len32 rfl rfl rfl
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (hsub (mem_allDag_single_n05 18 rfl)) (hsub (mem_allDag_single_n05 12 rfl))
            (hsub (mem_allDag_single_n05 11 rfl))
          have dDh4 := inDag_agreeDhPk (tag := 20) (pkTag1 := 14) (pkTag2 := 12)
            (pk1 := pkDhsFast) (pk2 := pk10Fast) (bs := dh4Fast)
            hc hreal dRDhs dR10 dhsBytes_len32 hbSpk_len32 rfl rfl rfl
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (hsub (mem_allDag_single_n05 19 rfl)) (hsub (mem_allDag_single_n05 13 rfl))
            (hsub (mem_allDag_single_n05 11 rfl))
          rw [dh1Fast_eq] at dDh1
          rw [dh2Fast_eq] at dDh2
          rw [dh3Fast_eq] at dDh3
          rw [dh4Fast_eq] at dDh4
          have dRej : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (rejN05Term tr₁) zeroSaltBytes := by
            have hct_ne : (compKyberCt0Lit ++ [0x42#8]).length ≠ 1568 := by
              rw [← compKyberCt0_eq, List.length_append, compKyberCt0_length]; decide
            have hdecap : Ssw.kemDecap (gamma interp Ssw gsw (randTerm 16 64))
                (gamma interp Ssw gsw (ctN05Term tr₁)) = zeroSaltBytes := by
              rw [dCtN05.1]
              dsimp only [Ssw, swap16Sem]
              unfold realKemDecap
              rw [ite_eq_right hct_ne]
              rfl
            have hkr := gamma'_kemRejKey interp Ssw gsw (randTerm 16 64) (ctN05Term tr₁)
            refine ⟨by unfold gamma rejN05Term; rw [hkr]; dsimp only [node]; exact hdecap, ?_⟩
            unfold rejN05Term
            rw [hkr]
            simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            refine listCovers_mem_cons (hsub (mem_allDag_single_n05 25 rfl))
              ⟨hdecap.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
              (listCovers_union dR16.2 dCtN05.2)
            rw [assumedInjective_kemRejKey]; intro h; cases h
          have dFF : InDag interp Ssw gsw (pts ++ []) sfN05 csAll
              DY.Libsignal.PQXDH.discontinuity ff32Bytes :=
            inDag_litBytes (by decide) (hsub (mem_allDag_single_n05 20 rfl))
          have dIkm3 := inDag_concat (bs := n05Ikm3Lit) dDh3 dRej rfl (mem_extra_single_n05 2 rfl)
          have dIkm2 := inDag_concat (bs := n05Ikm2Lit) dDh2 dIkm3 rfl (mem_extra_single_n05 3 rfl)
          have dIkm1 := inDag_concat (bs := n05Ikm1Lit) dDh1 dIkm2 rfl (mem_extra_single_n05 4 rfl)
          have dIkm : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (ikmN05Term tr₁) n05IkmLit :=
            inDag_concat (bs := n05IkmLit) dFF dIkm1 rfl (mem_extra_single_n05 5 rfl)
          have dZSalt : InDag interp Ssw gsw (pts ++ []) sfN05 csAll
              DY.Libsignal.TripleRatchet.zeroSalt zeroSaltBytes :=
            inDag_litBytes (by decide) (hsub (mem_allDag_single_n05 25 rfl))
          have dN05Prk := inDag_kdf (tag := 50) hreal dZSalt dIkm eq_n05Prk (fun _ => rfl)
            (mem_extra_single_n05 6 rfl)
          have hsubPqN05 : hkdf123CandsOf 51 52 53 pqxdhLabelBytes n05RkLit n05CkLit n05PqrLit ⊆
              csAll := fun c hc =>
            List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))
          obtain ⟨dN05Rk, dN05Ck, dN05Pqr⟩ := inDag_hkdf123_n05 (tag1 := 51) (tag2 := 52) (tag3 := 53)
            (infoB := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8)
            hreal dN05Prk (ofByteArray_toUTF8_eq _) eq_n05Rk eq_n05Ck eq_n05Pqr
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsubPqN05
          have dN05ChPrk := inDag_kdf (tag := 54) hreal dN05Rk dDh4 eq_n05ChPrk (fun _ => rfl)
            (mem_extra_single_n05 7 rfl)
          have hsubChN05 : hkdf12CandsOf 55 56 whisperRatchetBytes n05ChRkLit n05ChLit ⊆
              csAll := fun c hc =>
            List.mem_append_right _ (List.mem_append_right _
              (List.mem_append_right _ (List.mem_append_left _ hc)))
          obtain ⟨_, dN05Ch⟩ := inDag_hkdf12_n05 (tag1 := 55) (tag2 := 56)
            (infoB := "WhisperRatchet".toUTF8)
            hreal dN05ChPrk (ofByteArray_toUTF8_eq _)
            eq_n05ChRk eq_n05Ch (fun _ => rfl) (fun _ => rfl) hsubChN05
          have dB1 : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (litByte 1) [0x01#8] :=
            inDag_litBytes (by decide) (hsub (mem_allDag_single_n05 47 rfl))
          have dB2 : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (litByte 2) [0x02#8] :=
            inDag_litBytes (by decide) (hsub (mem_allDag_single_n05 48 rfl))
          have dN05Cks1 : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (cks1N05Term tr₁) n05Cks1Lit :=
            inDag_kdf (tag := 57) hreal dN05Ch dB2 eq_n05Cks1 (fun _ => rfl) (mem_extra_single_n05 8 rfl)
          have dN05Seed : InDag interp Ssw gsw (pts ++ []) sfN05 csAll (seedN05Term tr₁) n05SeedLit :=
            inDag_kdf (tag := 58) hreal dN05Ch dB1 eq_n05Seed (fun _ => rfl) (mem_extra_single_n05 9 rfl)
          have dAdTail := inDag_concat (bs := adTailFast) dPeerIk dEncWire rfl
            (hsub (mem_allDag_single_n05 39 rfl))
          have dAd := inDag_concat (bs := adFast) dMyIk dAdTail rfl
            (hsub (mem_allDag_single_n05 40 rfl))
          rw [adFast_eq_n05] at dAd
          have dEncSaltLit : InDag interp Ssw gsw (pts ++ []) sfN05 csAll
              (DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)) encSaltLit := by
            rwa [encSaltFast_eq] at dEncSalt38
          have dN05ZPrk := inDag_kdf (tag := 60) hreal dZSalt dN05Seed eq_n05ZPrk (fun _ => rfl)
            (mem_extra_single_n05 10 rfl)
          have hsubZN05 : hkdf123CandsOf 61 62 63 whisperMsgKeysBytes n05ZCkLit n05ZMkLit
              n05ZIvLit ⊆ csAll := fun c hc =>
            List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_append_right _ (List.mem_append_left _ hc))))
          obtain ⟨dN05ZCk, dN05ZMk, dN05ZIv⟩ := inDag_hkdf123_n05 (tag1 := 61) (tag2 := 62) (tag3 := 63)
            (infoB := "WhisperMessageKeys".toUTF8)
            hreal dN05ZPrk (ofByteArray_toUTF8_eq _) eq_n05ZCk eq_n05ZMk eq_n05ZIv
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsubZN05
          have dN05ZHmac := inDag_kdf (tag := 64) hreal dN05ZMk dAd eq_n05ZHmac (fun _ => rfl)
            (mem_extra_single_n05 11 rfl)
          have dN05ZMac := inDag_trunc8 (tag := 65) dN05ZHmac rfl (fun _ => rfl)
            (mem_extra_single_n05 12 rfl)
          have dN05APrk := inDag_kdf (tag := 70) hreal dEncSaltLit dN05Seed eq_n05APrk (fun _ => rfl)
            (mem_extra_single_n05 13 rfl)
          have hsubAN05 : hkdf123CandsOf 71 72 73 whisperMsgKeysBytes n05ACkLit n05AMkLit
              n05AIvLit ⊆ csAll := fun c hc =>
            List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_append_right _ (List.mem_append_right _ hc))))
          obtain ⟨dN05ACk, dN05AMk, dN05AIv⟩ := inDag_hkdf123_n05 (tag1 := 71) (tag2 := 72) (tag3 := 73)
            (infoB := "WhisperMessageKeys".toUTF8)
            hreal dN05APrk (ofByteArray_toUTF8_eq _) eq_n05ACk eq_n05AMk eq_n05AIv
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hsubAN05
          have dN05AHmac := inDag_kdf (tag := 74) hreal dN05AMk dAd eq_n05AHmac (fun _ => rfl)
            (mem_extra_single_n05 14 rfl)
          have dN05AMac := inDag_trunc8 (tag := 75) dN05AHmac rfl (fun _ => rfl)
            (mem_extra_single_n05 15 rfl)
          -- Build `NoBareRand16` for all N05 trial terms
          have nr0 : NoBareRand16 interp keygenSetup g (randTerm 0 32) := .rand 0 32 (by omega)
          have nr5 : NoBareRand16 interp keygenSetup g (randTerm 5 32) := .rand 5 32 (by omega)
          have nr10 : NoBareRand16 interp keygenSetup g (randTerm 10 32) := .rand 10 32 (by omega)
          have nrEk : NoBareRand16 interp keygenSetup g (randTerm tr₁.length 32) :=
            .rand _ 32 (by omega)
          have hNB_rej : NoBareRand16 interp keygenSetup g (rejN05Term tr₁) :=
            .kemRej_rand16 hNB_ctN05
          have hNB_ikmN05 : NoBareRand16 interp keygenSetup g (ikmN05Term tr₁) :=
            noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
              (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk)
              (fun _ h => nomatch h) hNB_rej
          have hNB_n05Rk : NoBareRand16 interp keygenSetup g (keysN05Term tr₁).rk :=
            (noBareRand16_pqxdhKdf hNB_ikmN05).1
          have hNB_n05Ck : NoBareRand16 interp keygenSetup g (keysN05Term tr₁).ck :=
            (noBareRand16_pqxdhKdf hNB_ikmN05).2.1
          have hNB_n05Pqr : NoBareRand16 interp keygenSetup g (keysN05Term tr₁).pqr :=
            (noBareRand16_pqxdhKdf hNB_ikmN05).2.2
          have hNB_n05Ch : NoBareRand16 interp keygenSetup g (chN05Term tr₁) :=
            (noBareRand16_kdfRk hNB_n05Rk (noBareRand16_agree_dhPk nr10 hNB_dhs)).2
          have hNB_n05Cks1 : NoBareRand16 interp keygenSetup g (cks1N05Term tr₁) :=
            (noBareRand16_kdfCk hNB_n05Ch).1
          have hNB_n05Seed : NoBareRand16 interp keygenSetup g (seedN05Term tr₁) :=
            (noBareRand16_kdfCk hNB_n05Ch).2
          have hNB_encSalt : NoBareRand16 interp keygenSetup g
              (DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)) :=
            .spqrChainKey hNB_pqr0 (.lit _) (.lit _)
          have hNB_n05Z := noBareRand16_trMsgKeys (salt := DY.Spqr.zeroKey) (.lit _) hNB_n05Seed
          have hNB_n05A := noBareRand16_trMsgKeys hNB_encSalt hNB_n05Seed
          rcases hbody with hmemo | hmac
          · -- Subbranch 2a: `MemoCollisionOnKeygen`
            rw [honestSaltsOfKeygen_clean38 hA hB hnA hnB] at hmemo
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trialTermsKg,
              List.cons_append, List.nil_append] at hmemo
            have hmyIk_eq : DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)) =
                stA.myIk := rfl
            have hpeerIk_eq : DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)) =
                stA.peerIk := rfl
            have hwire_eq : (encParsedMsg tr₂ stA 64 45).wire = encWire tr₂ stA 64 (tr₂.length + 2) := by
              rw [← h45]; rfl
            have hcip_eq : (encParsedMsg tr₂ stA 64 45).ciphertext =
                encCiphertext tr₂ stA 64 (tr₂.length + 2) := by
              rw [← h45]; rfl
            rw [hmyIk_eq, hpeerIk_eq, hwire_eq, hcip_eq] at hmemo
            refine hNoMemo _ ?_ ?_ hmemo
            · intro t ht
              simp only [List.mem_append, List.mem_cons] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
              · exact hNB_ek
              · exact hNB_ctN05
              · rw [h45]; exact hNB_out
              · exact hNB_n05Rk
              · exact hNB_n05Ck
              · exact hNB_n05Pqr
              · exact hNB_n05Ch
              · exact hNB_n05Cks1
              · exact hNB_n05Z.1
              · exact hNB_n05Z.2.1
              · exact hNB_n05Z.2.2
              · exact noBareRand16_computeMac hNB_n05Z.2.1 hNB_myIk hNB_peerIk hNB_wire
              · rw [symDec_symEnc_mem_eq_n05 hdec0]; exact hNB_pt
              · exact hNB_n05A.1
              · exact hNB_n05A.2.1
              · exact hNB_n05A.2.2
              · exact noBareRand16_computeMac hNB_n05A.2.1 hNB_myIk hNB_peerIk hNB_wire
              · rw [symDec_symEnc_mem_eq_n05 hdec1]; exact hNB_pt
            · intro t ht
              simp only [List.mem_append, List.mem_cons] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
              · exact dPkEk.2
              · exact dCtN05.2
              · rw [h45]; exact dEncOut.2
              · exact dN05Rk.2
              · exact dN05Ck.2
              · exact dN05Pqr.2
              · exact dN05Ch.2
              · exact dN05Cks1.2
              · exact dN05ZCk.2
              · exact dN05ZMk.2
              · exact dN05ZIv.2
              · exact dN05ZMac.2
              · rw [symDec_symEnc_mem_eq_n05 hdec0]; exact dRPt.2
              · exact dN05ACk.2
              · exact dN05AMk.2
              · exact dN05AIv.2
              · exact dN05AMac.2
              · rw [symDec_symEnc_mem_eq_n05 hdec1]; exact dRPt.2
          · -- Subbranch 2b: `MacTagForgeryOrCollisionKg`
            have hmd := n05_mac_disjoint_lit
            simp only [Bool.and_eq_true, bne_iff_ne] at hmd
            refine not_macTagForgeryOrCollisionKg_of_ne (fun ctx hctx seed hseed k hk => ?_) hmac
            rw [List.mem_singleton] at hctx; subst hctx
            injection hseed with hseed'; subst hseed'
            dsimp only at hk ⊢
            have hk_sub := spqrRecv_initB2A_mem_salts_n05 (Or.inr hspqrIdx) k hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_sub
            have hγ_seed : gamma interp S g (seedN05Term tr₁) = n05SeedLit := by
              rw [gamma_swap16_eq h16 hNB_n05Seed]; exact dN05Seed.1
            have hγ_myIk : gamma interp S g
                (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))) =
                [0x05#8] ++ pk0Lit := by
              change gamma interp S g stA.myIk = _
              rw [gamma_swap16_eq h16 hNB_myIk, dMyIk.1]
              unfold myIkFast; rw [pk0Fast_eq]
            have hγ_peerIk : gamma interp S g
                (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) =
                [0x05#8] ++ pk5Lit := by
              change gamma interp S g stA.peerIk = _
              rw [gamma_swap16_eq h16 hNB_peerIk, dPeerIk.1]
              unfold peerIkFast; rw [pk5Fast_eq]
            have hγ_wire : gamma interp S g (encParsedMsg tr₂ stA 64 45).wire = sentWireInnerLit := by
              change gamma interp S g (encWire tr₂ stA 64 45) = _
              rw [h45, gamma_swap16_eq h16 hNB_wire, dEncWire.1, sentWireInner_eq]
            have hγ_mac : gamma interp S g (encParsedMsg tr₂ stA 64 45).mac = encHmacLit.take 8 := by
              change gamma interp S g (encMac tr₂ stA 64 45) = _
              have hNB_mac : NoBareRand16 interp keygenSetup g (encMac tr₂ stA 64 45) := by
                have hNB_seed0 := (noBareRand16_kdfCk
                  (noBareRand16_clean38_n05 (interp := interp) (ks := keygenSetup) (g := g)
                    hA hB hnA hnB).2.2.2.2.2.2.2.2.1).2
                have hNB_salt0 : NoBareRand16 interp keygenSetup g (encSalt tr₂ stA 64 45) := by
                  rw [h45, encSalt_self]
                  change NoBareRand16 interp keygenSetup g
                    (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr _) _).2.1
                  rw [spqrSend_spqrInit_key]
                  exact hNB_encSalt
                have hNB_akMk := (noBareRand16_trMsgKeys hNB_salt0 hNB_seed0).2.1
                exact noBareRand16_computeMac hNB_akMk hNB_myIk hNB_peerIk
                  (by rw [h45]; exact hNB_wire)
              rw [gamma_swap16_eq h16 hNB_mac, h45, dEncMac.1]
              unfold Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encMacFast
              rw [encHmacFast_eq_n05]
            rw [gamma_computeMac_trMsgKeys_real S g hreal, hγ_seed, hγ_myIk, hγ_peerIk,
                hγ_wire, hγ_mac]
            rcases hk_sub with rfl | rfl
            · have hγ_z : gamma interp S g DY.Spqr.zeroKey = zeroSaltBytes := by
                have hnz : NoBareRand16 interp keygenSetup g DY.Spqr.zeroKey := .lit _
                rw [gamma_swap16_eq h16 hnz]; exact dZSalt.1
              rw [hγ_z]
              exact hmd.1
            · have hNB_n05Salt : NoBareRand16 interp keygenSetup g
                  (DY.Spqr.spqrChainKey (keysN05Term tr₁).pqr spqrA2B (DY.Spqr.spqrIdx 1)) :=
                .spqrChainKey hNB_n05Pqr (.lit _) (.lit _)
              have hγ_salt : gamma interp S g
                  (DY.Spqr.spqrChainKey (keysN05Term tr₁).pqr spqrA2B (DY.Spqr.spqrIdx 1)) =
                  n05SaltLit := by
                have hγ_pqr : gamma interp (swap16Sem interp keygenSetup) gsw
                    (keysN05Term tr₁).pqr = n05PqrLit := dN05Pqr.1
                have ha2b : gamma interp (swap16Sem interp keygenSetup) gsw spqrA2B =
                    spqrA2BBytes := by
                  change gamma interp (swap16Sem interp keygenSetup) gsw
                    (DY.Literal.literalToBytes _) = _
                  rw [Symbolic.BugInjection.Proofs.RealPrims.NoCollision.gamma_literalToBytes_eq]
                  decide
                have hidx1 : gamma interp (swap16Sem interp keygenSetup) gsw (DY.Spqr.spqrIdx 1) =
                    spqrIdx1Bytes := by
                  change gamma interp (swap16Sem interp keygenSetup) gsw
                    (DY.Literal.literalToBytes _) = _
                  rw [Symbolic.BugInjection.Proofs.RealPrims.NoCollision.gamma_literalToBytes_eq]
                  decide
                rw [gamma_swap16_eq h16 hNB_n05Salt,
                    gamma_spqrChainKey_real interp gsw hSpqrSwap, hγ_pqr, ha2b, hidx1]
                exact eq_n05Salt
              rw [hγ_salt]
              exact hmd.2

end Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Nodes
