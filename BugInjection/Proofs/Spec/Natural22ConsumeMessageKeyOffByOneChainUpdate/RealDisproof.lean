/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Inv0to2
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQLeak
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Real-Primitive `(S)` Disproof for `natural-22-consume-message-key-off-by-one-chain-update`

Proves `not_explains_n22_real`, `not_collisionAfterExplainedPrefix_n22_real`, and
`spec_half_real_spec` under `CliSetupMatchesRealPinnedSpec` and `RealSpqrSemantics` with zero `(I)`
binary-refinement imports:

1. Peeling Calls 0 (`evInit`) and 1 (`evSend`) preserves `PkiUnchanged`, `NoSkippedKeyStored`,
   `NoPartyState "bob"`, and `NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5))`.
2. Peeling Call 2 (`evRecv sentWireBytes`) forces `Step.bobStart "bob" "alice"`. By `SpqrInv`
   (`spqrInv_of_reachable`) on the post-`bobStart` trace, `BobDone` matches the unique `AliceDone`
   from Call 0, pinning `w.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm (tr0_pre.length + 1) 32)).1`
   and refuting `KyberMismatchOn` via `not_kyberMismatchOn_compKyberRow0`.
3. Commuting `gamma interp S g` under `RealPrimsMatch interp` pins Bob's unique post-Call-2 stored
   `TRState` `stB` to concrete 32-byte keys `n22BobRk`, `n22BobDhs`, `n22BobCks`, and `[n22BobCk1]`.
4. Leak 1 (`n22LeakKey1`, `32` bytes = un-advanced `ck_0`) differs from Bob's setup keys and `stB`'s
   `32`-byte session keys (raw and `clamp`ed), forcing `Step.exposeSpqr "bob"` and pinning
   `(γ stB.spqr).length = 32`, contradicting Leak 2 (`n22LeakSpqr.length ≠ 32`).
5. `¬ CollisionAfterExplainedPrefix` reuses `RecvNoCollision23209Real` on Calls 1 and 2 and
   `nextEventCollides_AutoFalse` on Call 0 (`init`) and Call 3 (`exit = 1`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (AliceHandshakeOut KeyKind PQXDHEvent PQXDHState agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open DY.Libsignal.TripleRatchet
  (KeyComponent RecvChain TREvent TRSignalMsg TRState createChain findRecvChain
   isSkippedChainCurrent kdfCk lit messageDecrypt messageDecryptSkipped setRecvChain)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch EnvMatches Explains Ghost GhostAndSemMatchSetup
   GhostWF KyberMismatchOn MatchesEvents MatchesEventsAt ModelRunWF OpaqueSymbolSemantics
   OutputsMatch PreKeyFields ProtocolSetup ReadsFaithfully RunMatches RunRejected Step StepsWF
   VisEntry aliceVis bobOpkPk bobVis clamp exposures gamma kyberCoinEntries kyberDecapsBytes
   kyberKey nextBundleIds ofByteArray parsePreKeyWire randTerm received receivedPlaintext rngEntry
   runSteps runTrace runWrapped secretBytes setupPublic setupSecret setupTrace stepView)
open DY.Libsignal.Composed.Refinement.Cli
  (CollisionAfterExplainedPrefix ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShapeSpqr hexBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberSk compKyberSs0)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0 cliCoins0Fast cliCoins0_eq_fast)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceVis_iniAliceStartTr getEventAt_pq_iniAliceStartTr iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (hexBytes_ofList hexDigit sentWireBytes sentWireBytes_eq sentWireBytes_innerWireCanonical
   sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex sentWireBytes_kyberCiphertext)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (not_nextEventCollides_ev1_23209_real not_nextEventCollides_ev2_23209_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec discontinuityBytes hbSetup pqxdhLabelBytes utf8HwBytes
   whisperRatchetBytes zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_dhPk_real hkdfBlock1Fast hkdfBlock2Fast hmacSha256Fast hmacSha256Fast_eq_real
   interp_x25519Dh_real x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (NoPartyState NoSkippedKeyStored PQEvEntry PkiUnchanged at?_of_le_lt consumeMessageKey_zero_inv
   exposures_kind_leak noNewPartyState_runSteps_network noNewPartyState_step_other
   noPartyState_of_noNew noPartyState_setupTrace noSkippedKeyStored_append_non_tr
   noSkippedKeyStored_append_trEv noSkippedKeyStored_bobStartTr noSkippedKeyStored_iniAliceStartTr
   noSkippedKeyStored_runSteps_network noSkippedKeyStored_t4 pkiUnchanged_runSteps_network
   pkiUnchanged_step_party pkiUnchanged_t4 pki_pin_reg pki_pin_st runSteps_append
   split_vis_recv_rng step_next_bobStart step_ok_decrypt step_ok_decryptSkipped
   step_ok_encryptAbort_false t1_t2_t3_t4_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
  (clamp_length explains_append_split step_next_exposeKey step_next_exposeSpqr stepsWF_append_right)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps
  (aliceStart_ok_trOfOut run_bind_pure_snd stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (logEvent_snd_eq setupPublic_6_bridge storeLocalState_tr_snd_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (nextEventCollides_AutoFalse not_collisionAfterExplainedPrefix_of_from not_collision_nil
   not_collision_step_env not_collision_step_run)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB pqskB spkB t1_length t4)
open Symbolic.Swarm.COMPOSED.CompInv (spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace
  (CEvE NetE PQEvE PQXDHStEntry Preserves RndE TREntry TREvE TRStE TRStEntry aliceOut
   at?_append_cases eventLoggedAt_here eventLoggedAt_mono getLocalState_pq_fst
   getLocalState_pq_snd proj_inj_eq run_bind_fst run_bind_snd)
open Symbolic.Swarm.CREF
  (StOpt aliceStartTrOfOut aliceStart_next_cases b5_aliceStart_next bks_getEventAt_of_le
   bks_stored_of_getLocalState bobRatchetedChain bobStartPreSkipTr bobStartTr
   exposures_aliceStartTrOfOut length_iniAliceStartTr rpkBH_trStateStoredAt_bobStartTr
   rpkR_finalSt rpkT_bobStart_inv rpkT_getMessageSentAt_of_at?)
open Symbolic.Swarm.CREF.CliPure (newRandoms_bobStartTr receivedPlaintext_bobStartTr)
open Symbolic.Swarm.CREF.TR
  (AppendsOnlyExposure compromise_vis createChainKeyBytes dhAgreeBytes ekBytes
   exposeKey_appendsOnlyExposure exposeKey_next_eq exposeSpqr_appendsOnlyExposure exposeSpqr_next_eq
   gamma_agree gamma_createChain_snd gamma_hkdfBlock1 gamma_hmac gamma_kdfCk_fst
   gamma_kemSS_of_not_implicitReject gamma_pqxdhIkm gamma_pqxdhKdf gamma_rand gamma_setupSecret
   gamma_whisperRatchet getLocalState_fst getLocalState_fst_of_appendsOnlyExposure
   getLocalState_snd hkdfBlock1Bytes hkdfBlock2Bytes pqxdhIkmBytes pqxdhKdfBytes setupSecret_eq
   visOf_exposeKey_ckr visOf_exposeKey_cks visOf_exposeKey_dhs visOf_exposeKey_rk visOf_exposeSpqr)
open Symbolic.Swarm.CREF.TR.RecvDec (at?_eq_none_of_le getEventAt_append_non_entry)

/-! ## 1. Witness Constants, Fast Hex Decomposition, and Certified Real-Primitive Keys -/

/-- Recorded witness setup (`setup_seed = 23209`, `rng_seed = 41`). -/
@[expose] def n22Setup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli.setup

/-- Recorded witness trace (`4` CLI runs + `2` Bob `KeyInRecord` leaks). -/
@[expose] def n22Trace : List CliEvent :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli.trace

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_spec_eq_hb :
    CliSetupMatchesRealPinnedSpec n22Setup = CliSetupMatchesRealPinnedSpec hbSetup := rfl

@[expose] def n22LeakKey1Hex : String :=
  "9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc"

@[expose] def n22LeakSpqrHex : String :=
  "127208011a4a0a221220b78527c1180b9ca6ae75fcc4a4bb099b2c4799e09e0b9b94b17d3379357fe107122408011220e3db7307d29cadf1c517254c3d9cb129472f10dcff243349ee2a1f8b37dee3812220f27226f044d167035527d62e2d5b9bcc8aea54fef7a9a7773673f4746db08b3c32001ab30132b0010a48080112440a20ce261044f91f70242787edc740de8ce5c1ae5bdbb0525b177ed5a6616db7dba51220cdb14852e841dc65bc8e4ff79ad2c6102f9814a7b9233bfe3458ff052e15cb5e1264083010101a040000a5181a040000128c1a040000bc631a040000e0381a040000164b1a04000014441a040000fc001a040000f0201a04000030c11a040000ecf91a0400008b521a04000080e71a0400004c171a04000097e91a0400000fdd1a0400008c0b"

@[expose] def n22StopCoinsHex : String :=
  "b2011fea63641694285c685ead44e0b5ed8682664b9aab84dc1b1c8e933bbe93"

@[expose] def n22LeakKey1 : HwBytes := hexBytes n22LeakKey1Hex
@[expose] def n22LeakSpqr : HwBytes := hexBytes n22LeakSpqrHex
@[expose] def n22StopCoins : HwBytes := hexBytes n22StopCoinsHex

@[expose] def n22LeakKey1Fast : HwBytes := hexBytes.go hexDigit n22LeakKey1Hex.toList
@[expose] def n22LeakSpqrFast : HwBytes := hexBytes.go hexDigit n22LeakSpqrHex.toList
@[expose] def n22StopCoinsFast : HwBytes := hexBytes.go hexDigit n22StopCoinsHex.toList

theorem n22LeakKey1_eq_fast : n22LeakKey1 = n22LeakKey1Fast := by
  unfold n22LeakKey1 n22LeakKey1Fast
  conv_lhs => rw [← String.ofList_toList (s := n22LeakKey1Hex)]
  exact hexBytes_ofList _

theorem n22LeakSpqr_eq_fast : n22LeakSpqr = n22LeakSpqrFast := by
  unfold n22LeakSpqr n22LeakSpqrFast
  conv_lhs => rw [← String.ofList_toList (s := n22LeakSpqrHex)]
  exact hexBytes_ofList _

theorem n22StopCoins_eq_fast : n22StopCoins = n22StopCoinsFast := by
  unfold n22StopCoins n22StopCoinsFast
  conv_lhs => rw [← String.ofList_toList (s := n22StopCoinsHex)]
  exact hexBytes_ofList _

/-- Call 3 (`bob recv ""`, `exit = some (1, [])`). -/
@[expose] def n22StopEv : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := []
    coins := n22StopCoins
    exit := some (1, []) }

/-- Structured decomposition of `n22Trace` into its 3 honest prefix calls + 2 leaks + stop call. -/
@[expose] def n22PrefixEvents : List CliEvent :=
  [.run evInit, .run evSend, .run (evRecv sentWireBytes)]

@[expose] def n22SuffixEvents : List CliEvent :=
  [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr), .run n22StopEv]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem n22Trace_eq : n22Trace = n22PrefixEvents ++ n22SuffixEvents := by
  unfold n22Trace n22PrefixEvents n22SuffixEvents n22StopEv
    evInit evSend evRecv cliCoins0 n22LeakKey1 n22LeakSpqr n22StopCoins
    n22LeakKey1Hex n22LeakSpqrHex n22StopCoinsHex
    Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]
  rfl

@[expose] def n22EkBytes : HwBytes :=
  hexBytes.go hexDigit "abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d".toList

@[expose] def n22SenderRkBytes : HwBytes :=
  hexBytes.go hexDigit "5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f".toList

@[expose] def n22BobDhs : HwBytes :=
  hexBytes.go hexDigit "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc".toList

@[expose] def n22BobRk0 : HwBytes :=
  hexBytes.go hexDigit "c9867e503508b4317faa250aa37c459e313e499c98c85d1d2318627c4c11ee61".toList

@[expose] def n22BobRkMid : HwBytes :=
  hexBytes.go hexDigit "caae2ddc4d9aaf42a3cdf07bab027081abd97ad6d5eafc0e9583d65b489b1e18".toList

@[expose] def n22BobCk0 : HwBytes :=
  hexBytes.go hexDigit "9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc".toList

@[expose] def n22BobCk1 : HwBytes :=
  hexBytes.go hexDigit "83c22513f90874f63c938adb838fb9c1b94d83bdf5090dda0c683d2c241f6e2a".toList

@[expose] def n22BobRk : HwBytes :=
  hexBytes.go hexDigit "5e9590021ee499ad8dad40d18fc249677828dc7ea38c4ced48356fdabb2f5ea8".toList

@[expose] def n22BobCks : HwBytes :=
  hexBytes.go hexDigit "7a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da885423".toList

theorem rngMsg39_eq_n22BobDhs : rngMsg39 = n22BobDhs := by
  rw [rngMsg39_eq_hex]
  change hexBytes (String.ofList "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc".toList) = _
  exact hexBytes_ofList _

private theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

private theorem tr_pqxdhLabelBytes_eq :
    Symbolic.Swarm.CREF.TR.pqxdhLabelBytes = pqxdhLabelBytes :=
  ofByteArray_toUTF8_eq "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"

private theorem tr_whisperRatchetBytes_eq :
    Symbolic.Swarm.CREF.TR.whisperRatchetBytes = whisperRatchetBytes :=
  ofByteArray_toUTF8_eq "WhisperRatchet"

private theorem hkdfBlock1Bytes_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (prk info : HwBytes) :
    hkdfBlock1Bytes (sha256CompressFunction interp) prk info = hkdfBlock1Fast prk info := by
  unfold hkdfBlock1Bytes hkdfBlock1Fast
  exact hmacSha256Fast_eq_real hReal _ _

private theorem hkdfBlock2Bytes_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (prk info : HwBytes) :
    hkdfBlock2Bytes (sha256CompressFunction interp) prk info = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2Bytes hkdfBlock2Fast
  rw [forceListBV8_eq, hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal]

private theorem cert_n22BobRk0 :
    hkdfBlock1Fast
      (hmacSha256Fast zeroSaltBytes
        (discontinuityBytes ++
          (x25519DhBytesFast hbSetup.spk (x25519PubBytesFast hbSetup.aliceId) ++
            (x25519DhBytesFast hbSetup.bobId n22EkBytes ++
              (x25519DhBytesFast hbSetup.spk n22EkBytes ++ compKyberSs0)))))
      pqxdhLabelBytes = n22BobRk0 :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobRkMid :
    hkdfBlock1Fast
      (hmacSha256Fast n22BobRk0 (x25519DhBytesFast hbSetup.spk n22SenderRkBytes))
      whisperRatchetBytes = n22BobRkMid :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobCk0 :
    hkdfBlock2Fast
      (hmacSha256Fast n22BobRk0 (x25519DhBytesFast hbSetup.spk n22SenderRkBytes))
      whisperRatchetBytes = n22BobCk0 :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobCk1 :
    hmacSha256Fast n22BobCk0 [0x02#8] = n22BobCk1 :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobRk :
    hkdfBlock1Fast
      (hmacSha256Fast n22BobRkMid (x25519DhBytesFast n22BobDhs n22SenderRkBytes))
      whisperRatchetBytes = n22BobRk :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobCks :
    hkdfBlock2Fast
      (hmacSha256Fast n22BobRkMid (x25519DhBytesFast n22BobDhs n22SenderRkBytes))
      whisperRatchetBytes = n22BobCks :=
  eq_of_beq (by rfl_kernel)

private def neRawAndClamp (k x : HwBytes) : Bool :=
  (k != x) && (k != clamp x)

private theorem n22_key_checks :
    ((n22BobCk0 == n22LeakKey1Fast) &&
     decide (n22LeakKey1Fast.length = 32) &&
     decide (n22LeakSpqrFast.length ≠ 32) &&
     decide (hbSetup.kyberSec.length ≠ 32) &&
     decide (hbSetup.kyberSec.length ≠ n22LeakSpqrFast.length) &&
     decide (hbSetup.aliceId.length = 32) &&
     decide (hbSetup.bobId.length = 32) &&
     decide (hbSetup.spk.length = 32) &&
     decide (n22EkBytes.length = 32) &&
     decide (n22SenderRkBytes.length = 32) &&
     decide (n22BobRk.length = 32) &&
     decide (n22BobDhs.length = 32) &&
     decide (n22BobCks.length = 32) &&
     decide (n22BobCk1.length = 32) &&
     neRawAndClamp n22LeakKey1Fast hbSetup.bobId &&
     neRawAndClamp n22LeakKey1Fast hbSetup.spk &&
     neRawAndClamp n22LeakKey1Fast n22BobRk &&
     neRawAndClamp n22LeakKey1Fast n22BobDhs &&
     neRawAndClamp n22LeakKey1Fast n22BobCks &&
     neRawAndClamp n22LeakKey1Fast n22BobCk1) = true := by
  decide +kernel

private theorem unpack_neRawAndClamp {k x : HwBytes} (h : neRawAndClamp k x = true) :
    k ≠ x ∧ k ≠ clamp x := by
  unfold neRawAndClamp at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2⟩

private theorem n22LeakKey1_len : n22LeakKey1.length = 32 := by
  rw [n22LeakKey1_eq_fast]
  have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem n22LeakSpqr_len_ne32 : n22LeakSpqr.length ≠ 32 := by
  rw [n22LeakSpqr_eq_fast]
  have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem hbKyberSec_len_ne32 : hbSetup.kyberSec.length ≠ 32 := by
  have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem hbKyberSec_len_ne_spqr : hbSetup.kyberSec.length ≠ n22LeakSpqr.length := by
  rw [n22LeakSpqr_eq_fast]
  have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem n22_key_lengths :
    hbSetup.aliceId.length = 32 ∧
    hbSetup.bobId.length = 32 ∧
    hbSetup.spk.length = 32 ∧
    n22EkBytes.length = 32 ∧
    n22SenderRkBytes.length = 32 ∧
    n22BobRk.length = 32 ∧
    n22BobDhs.length = 32 ∧
    n22BobCks.length = 32 ∧
    n22BobCk1.length = 32 := by
  have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.2⟩

private theorem n22LeakKey1_ne_bobKeys :
    (n22LeakKey1 ≠ hbSetup.bobId ∧ n22LeakKey1 ≠ clamp hbSetup.bobId) ∧
    (n22LeakKey1 ≠ hbSetup.spk ∧ n22LeakKey1 ≠ clamp hbSetup.spk) ∧
    (n22LeakKey1 ≠ n22BobRk ∧ n22LeakKey1 ≠ clamp n22BobRk) ∧
    (n22LeakKey1 ≠ n22BobDhs ∧ n22LeakKey1 ≠ clamp n22BobDhs) ∧
    (n22LeakKey1 ≠ n22BobCks ∧ n22LeakKey1 ≠ clamp n22BobCks) ∧
    (n22LeakKey1 ≠ n22BobCk1 ∧ n22LeakKey1 ≠ clamp n22BobCk1) := by
  rw [n22LeakKey1_eq_fast]
  have h := n22_key_checks
  simp only [Bool.and_eq_true] at h
  exact ⟨unpack_neRawAndClamp h.1.1.1.1.1.2,
    unpack_neRawAndClamp h.1.1.1.1.2,
    unpack_neRawAndClamp h.1.1.1.2,
    unpack_neRawAndClamp h.1.1.2,
    unpack_neRawAndClamp h.1.2,
    unpack_neRawAndClamp h.2⟩

/-! ## 2. Trace-Peeling, Reachability, `NoSkippedKeyStored`, and `NoThreatOrAliceDoneExcept` -/

private theorem step_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

private theorem reachable_runSteps_of_stepsWF :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      tr.Reachable reachability →
      StepsWF (pre ++ ss) tr →
      (runSteps pre tr).Reachable reachability ∧ StepsWF ss (runSteps pre tr)
  | [], _, _, hr, hwf => ⟨hr, hwf⟩
  | s :: pre, _, _, hr, ⟨hpre, _, hwf⟩ =>
    reachable_runSteps_of_stepsWF pre (.Step s.toInput hpre hr) hwf

private theorem matchesEventsAt_run_peel {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejected ev)
    (hreach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧
      (s.next (runSteps pre tr)).Reachable reachability ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      (∀ w ∈ v, w ∈ visAll) ∧
      (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | @run0 _ _ _ _ _ _ _ _ hrej => exact False.elim (hnotRej hrej)
  | @run1 _ _ pre s ss' _ _ v vs hpre hrm hrest =>
    obtain ⟨hreach_pre, hpre_s, _, hwf'⟩ := reachable_runSteps_of_stepsWF pre hreach hwf
    exact ⟨pre, s, ss', v, vs, rfl,
      fun x hx => step_invisible_eq_network (hpre x hx),
      .Step s.toInput hpre_s hreach_pre,
      hwf', hrm,
      fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw),
      hrest⟩

private theorem setupTrace_eq_t4_of_names {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = t4 := by
  unfold setupTrace
  rw [ha, hb, hopk]
  exact Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

private theorem preserves_nskip_genRand (n : Nat) :
    Preserves NoSkippedKeyStored (DY.Random.genRand n : Traceful DY.Bytes) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.genRand tr n).2.symm ▸
    noSkippedKeyStored_append_non_tr h (RndE n) rfl

private theorem preserves_nskip_sendMessage (m : DY.Bytes) :
    Preserves NoSkippedKeyStored (DY.Network.sendMessage m) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.sendMessage tr m).2.symm ▸
    noSkippedKeyStored_append_non_tr h (NetE m) rfl

private theorem preserves_nskip_storeTR (p : Participant) (st : TRState) :
    Preserves NoSkippedKeyStored (DY.PersistentLocalState.storeLocalState p st) :=
  fun tr h => by
    rw [storeLocalState_tr_snd_eq]
    exact noSkippedKeyStored_append_non_tr h (TRStE p st) rfl

private theorem preserves_nskip_logTR (ev : TREvent)
    (hn : ∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) :
    Preserves NoSkippedKeyStored (DY.ProtocolEvent.logEvent ev) :=
  fun tr h => by
    rw [logEvent_snd_eq]
    exact noSkippedKeyStored_append_trEv h ev hn

private theorem preserves_nskip_logMKAndStore (me : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (dir : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (r par : Nat) (st : TRState) :
    Preserves NoSkippedKeyStored
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n r par st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  refine Preserves.bind (preserves_nskip_logTR _ (by intros; rintro ⟨⟩)) fun _ => ?_
  exact preserves_nskip_storeTR me st

private theorem noSkippedKeyStored_messageEncrypt (me : Participant) (stateIdx cl pq : Nat)
    {tr : ExecTrace} (h : NoSkippedKeyStored tr) :
    NoSkippedKeyStored ((Step.messageEncrypt me stateIdx cl pq).next tr) := by
  have hact : Preserves NoSkippedKeyStored
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    repeat (first
      | with_reducible apply Preserves.bind
      | with_reducible apply preserves_nskip_genRand
      | with_reducible apply preserves_nskip_sendMessage
      | with_reducible apply Preserves.getLocalState_tr
      | with_reducible apply Preserves.receiveMessage
      | with_reducible apply Preserves.guardP
      | with_reducible apply preserves_nskip_logMKAndStore
      | (apply preserves_nskip_logTR; intros; rintro ⟨⟩)
      | split
      | with_reducible intro)
  dsimp only [Step.next, Step.toInput]
  erw [stepIn_next]
  exact hact tr h

/-- No `CompromisedIK`, `CompromisedSPK`, or `BrokenDH` event appears on `tr`, and any `AliceDone`
event on `tr` occurs at `d0`. -/
private def NoThreatOrAliceDoneExcept (d0 : Option Nat) (tr : ExecTrace) : Prop :=
  (∀ i p ik, tr.getEventAt PQXDHEvent i ≠ some (.CompromisedIK p ik)) ∧
  (∀ i b spk, tr.getEventAt PQXDHEvent i ≠ some (.CompromisedSPK b spk)) ∧
  (∀ i, tr.getEventAt PQXDHEvent i ≠ some .BrokenDH) ∧
  (∀ i a b ik1 ik2 spk pq opk ek ct keys,
    tr.getEventAt PQXDHEvent i = some (.AliceDone a b ik1 ik2 spk pq opk ek ct keys) →
    d0 = some i)

private theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem getEventAt_eq_none_of_le (Ev : Type)
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) {i : Nat} (hi : tr.length ≤ i) :
    tr.getEventAt Ev i = none := by
  rw [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le tr hi]

private theorem noThreat_nil : NoThreatOrAliceDoneExcept none Trace.nil := by
  have hnone (i : Nat) : (Trace.nil : ExecTrace).getEventAt PQXDHEvent i = none :=
    getEventAt_eq_none_of_le PQXDHEvent Trace.nil
      (by rw [DY.Trace.length_eq_1]; omega)
  refine ⟨fun i _ _ => by rw [hnone]; rintro ⟨⟩,
          fun i _ _ => by rw [hnone]; rintro ⟨⟩,
          fun i => by rw [hnone]; rintro ⟨⟩,
          fun i _ _ _ _ _ _ _ _ _ _ h => by rw [hnone] at h; cases h⟩

private theorem noThreat_append_non {E : Type} [ExecTraceTypes.Has E]
    {d0 : Option Nat} {tr : ExecTrace} (h : NoThreatOrAliceDoneExcept d0 tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQEvEntry) = none) :
    NoThreatOrAliceDoneExcept d0 (tr.append e) := by
  refine ⟨fun i p ik => ?_, fun i b spk => ?_, fun i => ?_,
          fun i a b ik1 ik2 spk pq opk ek ct keys hget => ?_⟩
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.1 i p ik
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.2.1 i b spk
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i]; exact h.2.2.1 i
  · rw [getEventAt_append_non_entry PQXDHEvent tr e hnone i] at hget
    exact h.2.2.2 i a b ik1 ik2 spk pq opk ek ct keys hget

private theorem noThreat_append_pqEv {d0 : Option Nat} {tr : ExecTrace}
    (h : NoThreatOrAliceDoneExcept d0 tr) (ev : PQXDHEvent)
    (hncik : ∀ p ik, ev ≠ .CompromisedIK p ik)
    (hncspk : ∀ b spk, ev ≠ .CompromisedSPK b spk)
    (hnbdh : ev ≠ .BrokenDH)
    (hnad : ∀ a b ik1 ik2 spk pq opk ek ct keys,
      ev ≠ .AliceDone a b ik1 ik2 spk pq opk ek ct keys) :
    NoThreatOrAliceDoneExcept d0 (tr.append (PQEvE ev)) := by
  have unpack_ev : ∀ {i : Nat} {ev' : PQXDHEvent},
      (tr.append (PQEvE ev)).getEventAt PQXDHEvent i = some ev' →
      tr.getEventAt PQXDHEvent i = some ev' ∨ ev = ev' := by
    intro i ev' hget
    simp only [DY.Trace.getEventAt_eq_1] at hget ⊢
    rcases hat : ((tr.append (PQEvE ev)).at? i : Option PQEvEntry) with _ | ⟨⟨x⟩⟩
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hx; subst hx
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · rw [hat0]; exact Or.inl rfl
      · simp only [PQEvE, proj_inj_eq, Option.some.injEq] at hproj
        injection hproj with hev; exact Or.inr hev
  refine ⟨fun i p ik hg => ?_, fun i b spk hg => ?_, fun i hg => ?_,
          fun i a b ik1 ik2 spk pq opk ek ct keys hg => ?_⟩
  · rcases unpack_ev hg with hg0 | heq
    · exact h.1 i p ik hg0
    · exact hncik p ik heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.1 i b spk hg0
    · exact hncspk b spk heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.2.1 i hg0
    · exact hnbdh heq
  · rcases unpack_ev hg with hg0 | heq
    · exact h.2.2.2 i a b ik1 ik2 spk pq opk ek ct keys hg0
    · exact False.elim (hnad a b ik1 ik2 spk pq opk ek ct keys heq)

private theorem noThreat_t4 : NoThreatOrAliceDoneExcept none t4 := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := t1_t2_t3_t4_eq
  rw [ht4]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl
  rw [ht3]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl
  rw [ht2]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  refine noThreat_append_non ?_ _ rfl
  rw [ht1]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  refine noThreat_append_non (noThreat_append_non (noThreat_append_non ?_ _ rfl) _ rfl) _ rfl
  refine noThreat_append_pqEv ?_ _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
    (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
  exact noThreat_append_non noThreat_nil _ rfl

private theorem noThreat_runSteps_network {d0 : Option Nat} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      NoThreatOrAliceDoneExcept d0 tr → NoThreatOrAliceDoneExcept d0 (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hnet, h => by
    obtain ⟨m, rfl⟩ := hnet s List.mem_cons_self
    have hm : NoThreatOrAliceDoneExcept d0 ((Step.network m).next tr) := by
      rw [next_network]; exact noThreat_append_non h (NetE m) rfl
    exact noThreat_runSteps_network pre (fun x hx => hnet x (List.mem_cons_of_mem _ hx)) hm

private theorem noThreat_iniAliceStartTr {tr : ExecTrace} {a b : Participant}
    {o : AliceHandshakeOut} (h0 : NoThreatOrAliceDoneExcept none tr) :
    NoThreatOrAliceDoneExcept (some (tr.length + 5)) (iniAliceStartTr tr a b o) := by
  have hle : tr ≤ iniAliceStartTr tr a b o := by
    unfold iniAliceStartTr; dsimp only
    iterate 8 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.append_le _ _
  have hlen : (iniAliceStartTr tr a b o).length = tr.length + 9 :=
    length_iniAliceStartTr tr a b o
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := getEventAt_pq_iniAliceStartTr tr a b o
  have hcase : ∀ {i : Nat} {ev : PQXDHEvent},
      (iniAliceStartTr tr a b o).getEventAt PQXDHEvent i = some ev →
      tr.getEventAt PQXDHEvent i = some ev ∨
        (i = tr.length + 5 ∧
          ev = .AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) := by
    intro i ev hget
    by_cases hlt : i < tr.length
    · rw [bks_getEventAt_of_le PQXDHEvent hle hlt] at hget; exact Or.inl hget
    · by_cases hgt : tr.length + 9 ≤ i
      · rw [getEventAt_eq_none_of_le PQXDHEvent _ (by omega)] at hget; cases hget
      · have hi : i = tr.length + 0 ∨ i = tr.length + 1 ∨ i = tr.length + 2 ∨
            i = tr.length + 3 ∨ i = tr.length + 4 ∨ i = tr.length + 5 ∨
            i = tr.length + 6 ∨ i = tr.length + 7 ∨ i = tr.length + 8 := by omega
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hp0] at hget; cases hget
        · rw [hp1] at hget; cases hget
        · rw [hp2] at hget; cases hget
        · rw [hp3] at hget; cases hget
        · rw [hp4] at hget; cases hget
        · rw [hp5] at hget; injection hget with hev; exact Or.inr ⟨rfl, hev.symm⟩
        · rw [hp6] at hget; cases hget
        · rw [hp7] at hget; cases hget
        · rw [hp8] at hget; cases hget
  refine ⟨fun i p ik hg => ?_, fun i b' spk hg => ?_, fun i hg => ?_,
          fun i a' b' ik1 ik2 spk pq opk ek ct keys hg => ?_⟩
  · rcases hcase hg with hg0 | ⟨_, hev⟩
    · exact h0.1 i p ik hg0
    · cases hev
  · rcases hcase hg with hg0 | ⟨_, hev⟩
    · exact h0.2.1 i b' spk hg0
    · cases hev
  · rcases hcase hg with hg0 | ⟨_, hev⟩
    · exact h0.2.2.1 i hg0
    · cases hev
  · rcases hcase hg with hg0 | ⟨hi, _⟩
    · have := h0.2.2.2 i a' b' ik1 ik2 spk pq opk ek ct keys hg0; cases this
    · exact congrArg some hi.symm

private theorem noThreat_messageEncrypt {d0 : Option Nat} {tr : ExecTrace}
    {me : Participant} {stateIdx cl pq : Nat}
    (h0 : NoThreatOrAliceDoneExcept d0 tr) :
    NoThreatOrAliceDoneExcept d0 ((Step.messageEncrypt me stateIdx cl pq).next tr) := by
  have hact : Preserves (NoThreatOrAliceDoneExcept d0)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) := by
    have hlogTR : ∀ ev : TREvent,
        Preserves (NoThreatOrAliceDoneExcept d0) (DY.ProtocolEvent.logEvent ev) :=
      fun ev t h => by rw [logEvent_snd_eq]; exact noThreat_append_non h (TREvE ev) rfl
    have hstoreTR : ∀ p (st : TRState),
        Preserves (NoThreatOrAliceDoneExcept d0) (DY.PersistentLocalState.storeLocalState p st) :=
      fun p st t h => by rw [storeLocalState_tr_snd_eq]; exact noThreat_append_non h (TRStE p st) rfl
    have hgen : ∀ n, Preserves (NoThreatOrAliceDoneExcept d0) (DY.Random.genRand n : Traceful DY.Bytes) :=
      fun n t h => (Symbolic.Swarm.CREF.TR.Runs.genRand t n).2.symm ▸
        noThreat_append_non h (RndE n) rfl
    have hsend : ∀ m, Preserves (NoThreatOrAliceDoneExcept d0) (DY.Network.sendMessage m) :=
      fun m t h => (Symbolic.Swarm.CREF.TR.Runs.sendMessage t m).2.symm ▸
        noThreat_append_non h (NetE m) rfl
    have hlmk : ∀ s dir seed pqSalt n r par st,
        Preserves (NoThreatOrAliceDoneExcept d0)
          (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n r par st) :=
      fun _ _ _ _ _ _ _ st => Preserves.bind (hlogTR _) fun _ => hstoreTR me st
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    dsimp only at *
    repeat (first
      | with_reducible apply Preserves.bind
      | with_reducible apply hgen
      | with_reducible apply hsend
      | with_reducible apply hlogTR
      | with_reducible apply Preserves.getLocalState_tr
      | with_reducible apply Preserves.receiveMessage
      | with_reducible apply Preserves.guardP
      | with_reducible apply hlmk
      | with_reducible intro)
  dsimp only [Step.next, Step.toInput]
  erw [stepIn_next]; exact hact tr h0

private theorem noThreat_and_bobDone_bobStartTr {d0 : Option Nat} {tr : ExecTrace}
    {b a : Participant} {o : DY.Libsignal.PQXDH.BobHandshakeOut} {msg : TRSignalMsg}
    {c' : RecvChain} {spqr' key seed pqSalt m : DY.Bytes}
    (h0 : NoThreatOrAliceDoneExcept d0 tr)
    (hopk : o.opk = none) (hcnt : msg.counter.toNat = 0) :
    let tr' := bobStartTr tr b a o msg c' spqr' key seed pqSalt m
    NoThreatOrAliceDoneExcept d0 tr' ∧
    tr'.EventLoggedAt
      (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
      (tr.length + 2) := by
  have hpre : NoThreatOrAliceDoneExcept d0 (bobStartPreSkipTr tr b a o msg key) ∧
      (bobStartPreSkipTr tr b a o msg key).EventLoggedAt
        (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
        (tr.length + 2) := by
    unfold bobStartPreSkipTr; dsimp only
    rw [hopk]; dsimp only
    set t_send := (tr.append (RndE 32)).append (NetE key)
    have hlen_send : t_send.length = tr.length + 2 := by
      simp only [t_send, append_len]
    set t_done := t_send.append
      (PQEvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys))
    have hnt_send : NoThreatOrAliceDoneExcept d0 t_send :=
      noThreat_append_non (noThreat_append_non h0 _ rfl) _ rfl
    have hnt_done : NoThreatOrAliceDoneExcept d0 t_done :=
      noThreat_append_pqEv hnt_send _ (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
        (by rintro ⟨⟩) (by intros; rintro ⟨⟩)
    have hat_done : t_done.EventLoggedAt
        (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk none o.ek o.ct o.keys)
        (tr.length + 2) := by
      rw [← hlen_send]
      exact eventLoggedAt_here t_send _
    refine ⟨?_,
      eventLoggedAt_mono (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))) hat_done⟩
    apply noThreat_append_non _ _ rfl
    apply noThreat_append_non _ _ rfl
    exact noThreat_append_non hnt_done _ rfl
  unfold bobStartTr; dsimp only
  have hskip0 : msg.counter.toNat - (bobRatchetedChain o.keys msg.ratchetKey o.spkSk).index.toNat = 0 := by
    rw [hcnt]; rfl
  rw [hskip0]
  simp only [DY.Libsignal.TripleRatchet.logSkippedKeys, DY.Traceful.run_pure]
  refine ⟨?_,
    eventLoggedAt_mono (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))) hpre.2⟩
  apply noThreat_append_non _ _ rfl
  apply noThreat_append_non _ _ rfl
  exact noThreat_append_non hpre.1 _ rfl

/-! ## 3. Call 0 Kyber Entropy & Call 2 `bobStart` Key Commutation -/

private theorem forall₂_append_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    xs.take ys₁.length ++ xs.drop ys₁.length = xs ∧
    List.Forall₂ R (xs.take ys₁.length) ys₁ ∧
    List.Forall₂ R (xs.drop ys₁.length) ys₂ := by
  refine ⟨List.take_append_drop _ _, ?_⟩
  induction ys₁ generalizing xs with
  | nil => exact ⟨.nil, by simpa using h⟩
  | cons y ys₁ ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases h with
      | cons hx hxs =>
        obtain ⟨h1, h2⟩ := ih hxs
        exact ⟨.cons hx h1, h2⟩

private theorem flatten_len_of_all_4 :
    ∀ {xs : List HwBytes}, (∀ x ∈ xs, x.length = 4) → xs.flatten.length = 4 * xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := flatten_len_of_all_4 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hx, hxs]; omega

private theorem flatten_drop_4mul_head? {xs : List HwBytes}
    (h4 : ∀ x ∈ xs, x.length = 4) :
    ∀ {j : Nat} (hj : j < xs.length), (xs.flatten.drop (4 * j)).head? = xs[j].head? := by
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    have hx4 : x.length = 4 := h4 x List.mem_cons_self
    have hxs4 : ∀ y ∈ xs, y.length = 4 := fun y hy => h4 y (List.mem_cons_of_mem _ hy)
    cases j with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      cases x with | nil => simp at hx4 | cons _ _ => rfl
    | succ j' =>
      have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show 4 * (j' + 1) = x.length + 4 * j' by omega,
          List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
          List.nil_append, Nat.add_sub_cancel_left]
      exact ih hxs4 hj'

private theorem cliCoins0Fast_kyber_checks :
    (decide (cliCoins0Fast.length = 192) &&
     decide (compKyberE0.length = 32) &&
     ((List.range 32).all fun j =>
       (cliCoins0Fast.drop (32 + 4 * j)).head? == compKyberE0[j]?)) = true := by
  decide +kernel

private theorem ev0_kyberEnt_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} {ts0 : Nat} {anc : Option Nat}
    (hgwf : GhostWF g visAll)
    (hsub : ∀ w ∈ (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]), w ∈ visAll)
    (hdr : DrawsMatch interp r S g
      (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }])
      evInit.coins) :
    gamma interp S g (randTerm (ts0 + 1) 32) = compKyberE0 := by
  have hc_chk := cliCoins0Fast_kyber_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_chk
  obtain ⟨⟨hc_len192, he0_len32⟩, hc_idx⟩ := hc_chk
  have hcoins_fast : evInit.coins = cliCoins0Fast := cliCoins0_eq_fast
  rw [hcoins_fast] at hdr
  obtain ⟨pieces, _, hpref, hrel⟩ := hdr
  simp only [List.cons_append] at hrel hsub
  cases pieces with
  | nil => cases hrel
  | cons p0 ps1 =>
    cases hrel with
    | cons h0 hrel1 =>
      have hp0_eq : gamma interp S g (randTerm ts0 32) = p0 := by simpa [rngEntry] using h0.2
      have hp0_len : p0.length = 32 := by
        have hmem0 : rngEntry (randTerm ts0 32) ∈ visAll := hsub _ List.mem_cons_self
        have hsig := hgwf.1 _ hmem0 rfl ts0 32 (by decide) (by simp [rngEntry])
        rw [← hp0_eq]; unfold randTerm; rw [gamma_rand]; simpa using hsig
      obtain ⟨hps1_split, hrel_kem, hrel_last⟩ := forall₂_append_inv hrel1
      have hkem_len : (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = 32 := by
        simp [kyberCoinEntries]
      set ps_kem := ps1.take 32
      have hps_kem_eq : ps1.take (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = ps_kem := by
        rw [hkem_len]
      rw [hps_kem_eq] at hrel_kem hps1_split
      rw [hkem_len] at hrel_last hps1_split
      cases hdrop : ps1.drop 32 with
      | nil => rw [hdrop] at hrel_last; cases hrel_last
      | cons p33 ps_rem =>
        rw [hdrop] at hrel_last hps1_split
        cases hrel_last with
        | cons hlast hrem =>
          cases ps_rem with
          | cons _ _ => cases hrem
          | nil =>
            have hp33_eq : gamma interp S g (randTerm (ts0 + 2) 32) = p33 := by
              simpa [rngEntry] using hlast.2
            have hp33_len : p33.length = 32 := by
              have hmem33 : { rngEntry (randTerm (ts0 + 2) 32) with anchor := anc } ∈ visAll :=
                hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
              have hsig := hgwf.1 _ hmem33 rfl (ts0 + 2) 32 (by decide) (by simp [rngEntry])
              rw [← hp33_eq]; unfold randTerm; rw [gamma_rand]; simpa using hsig
            have hps_kem_len : ps_kem.length = 32 := hrel_kem.length_eq.trans hkem_len
            have hkem_item : ∀ (j : Nat) (hj : j < 32),
                (ps_kem[j]'(by omega)).length = 4 ∧
                (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 ∧
                (ps_kem[j]'(by omega)).head? =
                  (gamma interp S g (randTerm (ts0 + 1) 32))[j]? := by
              intro j hj
              have hget := (List.forall₂_iff_get.mp hrel_kem).2 j
                (by omega) (by rw [hkem_len]; exact hj)
              simp only [List.get_eq_getElem, kyberCoinEntries, List.getElem_map,
                List.getElem_range] at hget
              obtain ⟨_, hlen4, t, ht_eq, hlen32, hhead⟩ := hget
              simp only [List.cons.injEq, and_true] at ht_eq; subst ht_eq
              exact ⟨hlen4, hlen32, hhead⟩
            have hall4 : ∀ q ∈ ps_kem, q.length = 4 := by
              intro q hq; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
              exact (hkem_item j (by omega)).1
            have hflat_kem_len : ps_kem.flatten.length = 128 := by
              rw [flatten_len_of_all_4 hall4, hps_kem_len]
            have hflat_eq : (p0 :: ps1).flatten = p0 ++ (ps_kem.flatten ++ p33) := by
              rw [← hps1_split]; simp [List.flatten_cons, List.flatten_append]
            obtain ⟨tail_rem, hcoins_eq⟩ := hpref
            rw [hflat_eq] at hcoins_eq
            have htail_nil : tail_rem = [] := by
              have hlen := congrArg List.length hcoins_eq
              simp only [List.length_append, hp0_len, hflat_kem_len, hp33_len,
                hc_len192] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [htail_nil, List.append_nil] at hcoins_eq
            have hlen_e1 : (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 :=
              (hkem_item 0 (by decide)).2.1
            apply List.ext_getElem?; intro j
            by_cases hj : j < 32
            · have hhead_j := (hkem_item j hj).2.2
              have hdrop_kem := flatten_drop_4mul_head? hall4 (j := j) (by omega)
              have hcoins_drop : (cliCoins0Fast.drop (32 + 4 * j)).head? =
                  (ps_kem.flatten.drop (4 * j)).head? := by
                rw [← hcoins_eq, show 32 + 4 * j = p0.length + 4 * j by omega,
                    List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
                    List.nil_append, Nat.add_sub_cancel_left, List.drop_append]
                cases hdk : ps_kem.flatten.drop (4 * j) with
                | nil =>
                  have hlen_dk := congrArg List.length hdk
                  simp only [List.length_drop, List.length_nil, hflat_kem_len] at hlen_dk; omega
                | cons _ _ => rfl
              have he0_j := beq_iff_eq.mp (List.all_eq_true.mp hc_idx j (List.mem_range.mpr hj))
              rw [← hhead_j, ← hdrop_kem, ← hcoins_drop, he0_j]
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem drawsMatch_single_pin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll rest : List VisEntry} {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll)
    (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch interp r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma interp S g (randTerm ts 32) = coins.take 32 := by
  obtain ⟨pieces, _, hpref, hfa⟩ := hdr
  cases hfa with
  | @cons p _ ps _ hbm _ =>
    obtain ⟨_, hp_map⟩ := hbm
    dsimp only [rngEntry, List.map] at hp_map
    have hp_eq : gamma interp S g (randTerm ts 32) = p := List.singleton_inj.mp hp_map
    have hlen32 : (gamma interp S g (randTerm ts 32)).length = 32 := by
      unfold randTerm
      rw [gamma_rand]
      simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact hgwf.1 (rngEntry (randTerm ts 32)) hmem rfl ts 32 (by decide)
        (List.mem_singleton_self _)
    obtain ⟨suf, hsuf⟩ := hpref
    simp only [List.flatten_cons, List.append_assoc] at hsuf
    rw [← hsuf, ← hp_eq, List.take_left' hlen32]

private theorem recv_outputs_accept {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out))
    (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch interp r S g e outs initIds) :
    ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept := by
  obtain ⟨out, hexit⟩ := hexit
  obtain ⟨peer, hcmd⟩ := hcmd
  unfold OutputsMatch at hout
  rw [hexit, hcmd] at hout
  obtain ⟨w_out, rfl, hk, _⟩ := hout
  exact ⟨w_out, rfl, hk.symm⟩

private theorem stOpt_opk_none_of_pkiUnchanged {tr : ExecTrace} {b : Participant}
    {opkIdx : Option Nat} {opk : Option DY.Bytes}
    (hpki : PkiUnchanged tr)
    (hopk : StOpt tr b opkIdx opk) :
    opkIdx = none ∧ opk = none := by
  cases opkIdx with
  | none =>
    cases opk with
    | none => exact ⟨rfl, rfl⟩
    | some _ => cases hopk
  | some idx =>
    cases opk with
    | none => cases hopk
    | some k =>
      exfalso
      rcases pki_pin_st hpki hopk with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
      · injection h1 with hkind _; cases hkind
      · injection h2 with hkind _; cases hkind
      · injection h3 with hkind _; cases hkind
      · injection h4 with hkind _; cases hkind

private theorem sentWireBytes_counter_zero {p : PreKeyFields}
    (hp : parsePreKeyWire sentWireBytes = some p) :
    p.inner.counter.toNat = 0 ∧
    ekBytes p = n22EkBytes ∧
    p.inner.senderRatchetKey.bytes.toList = n22SenderRkBytes := by
  have hp_fast : parsePreKeyWire sentWireFast = some p := by
    unfold sentWireFast; rwa [← sentWireBytes_eq]
  have hchk : (match parsePreKeyWire sentWireFast with
      | some q =>
        decide (q.inner.counter.toNat = 0) &&
        (ekBytes q == n22EkBytes) &&
        (q.inner.senderRatchetKey.bytes.toList == n22SenderRkBytes)
      | none => false) = true := by decide +kernel
  rw [hp_fast] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩

private theorem hbSetup_kyberPk_eq : hbSetup.kyberPk = compKyberPk := by
  decide +kernel

private theorem hbSetup_kyberSec_drop1_eq : hbSetup.kyberSec.drop 1 = compKyberSk := by
  decide +kernel

private theorem kyberDecaps_compKyberCt0_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hReal : RealPrimsMatch interp)
    (hsk : r.kyberSecB.drop 1 = compKyberSk) :
    (kyberDecapsBytes interp r compKyberCt0).getD [] = compKyberSs0 := by
  have hsk_len : (r.kyberSecB.drop 1).length = 3168 := by
    rw [hsk]; decide +kernel
  have hct_len : compKyberCt0.length = 1568 := by decide +kernel
  let skV : List.Vector (BitVec 8) 3168 := ⟨r.kyberSecB.drop 1, hsk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨compKyberCt0, hct_len⟩
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  change interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol [r.kyberSecB.drop 1, compKyberCt0] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  have hdec_vec : (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList = compKyberSs0 := by
    change CryptoGames.MLKEM.kyber1024Decaps (r.kyberSecB.drop 1) compKyberCt0 = compKyberSs0
    rw [hsk]
    exact compKyberRow0_encaps_decaps.2
  unfold kyberDecapsBytes
  rw [hdec, hdec_vec]
  rfl

private theorem gamma_createChain_fst_real {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes)
    (hOur : (gamma interp S g ourSk).length = 32)
    (hTheir : (gamma interp S g theirPk).length = 32) :
    gamma interp S g (createChain rk theirPk ourSk).1 =
      hkdfBlock1Fast
        (hmacSha256Fast (gamma interp S g rk)
          (x25519DhBytesFast (gamma interp S g ourSk) (gamma interp S g theirPk)))
        whisperRatchetBytes := by
  unfold createChain DY.Libsignal.TripleRatchet.kdfRk
  dsimp only
  rw [gamma_hkdfBlock1, hkdfBlock1Bytes_eq_fast hReal, gamma_hmac,
      hmacSha256Fast_eq_real hReal, gamma_agree interp hEq,
      interp_x25519Dh_real hReal hOur hTheir, gamma_whisperRatchet,
      tr_whisperRatchetBytes_eq]

private theorem gamma_createChain_snd_real {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes)
    (hOur : (gamma interp S g ourSk).length = 32)
    (hTheir : (gamma interp S g theirPk).length = 32) :
    gamma interp S g (createChain rk theirPk ourSk).2 =
      hkdfBlock2Fast
        (hmacSha256Fast (gamma interp S g rk)
          (x25519DhBytesFast (gamma interp S g ourSk) (gamma interp S g theirPk)))
        whisperRatchetBytes := by
  rw [gamma_createChain_snd interp hEq]
  unfold createChainKeyBytes dhAgreeBytes
  rw [hkdfBlock2Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal,
      interp_x25519Dh_real hReal hOur hTheir, tr_whisperRatchetBytes_eq]

private theorem interp0_compKyberCt0_eq :
    Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compKyberCt0 = compKyberCt0 :=
  eq_of_beq (by rfl_kernel)

attribute [local irreducible]
  sentWireBytes compKyberCt0 compKyberE0 compKyberPk compKyberSk compKyberSs0
  n22EkBytes n22SenderRkBytes n22BobDhs n22BobRk0 n22BobRkMid n22BobCk0 n22BobCk1
  n22BobRk n22BobCks in
/-- Peeling `n22PrefixEvents` under `CliSetupMatchesRealPinnedSpec hbSetup` yields a unique stored
`TRState` `stB` for `"bob"` on `runTrace r ss₁` with `PkiUnchanged`, `NoSkippedKeyStored`, and
pinned `32`-byte keys. -/
private theorem prefix_bob_state_inv {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss₁ : List Step} {vis₁ : List VisEntry}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hex₁ : Explains interp r S g ss₁ vis₁ n22PrefixEvents) :
    let tr₃ := runTrace r ss₁
    ∃ stB : TRState,
      PkiUnchanged tr₃ ∧
      NoSkippedKeyStored tr₃ ∧
      (∀ stateIdx st,
        ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr₃).1 =
          some st → st = stB) ∧
      gamma interp S g stB.rk = n22BobRk ∧
      gamma interp S g stB.dhs = n22BobDhs ∧
      gamma interp S g stB.cks = n22BobCks ∧
      (∃ c1 : RecvChain, stB.recv = [c1] ∧ gamma interp S g c1.chainKey = n22BobCk1) := by
  obtain ⟨hCompat, hgwf, hmrwf, hm0⟩ := hex₁
  have ⟨⟨⟨hwf, hopk, _, _, _, _, haliceId_r, hbobId_r, hspk_r, _, hpqpk_r, _, hkyb_r,
          hEq, _, _⟩, hc, hReal⟩, _, halice, hbob⟩ := hf
  have hNe : r.alice ≠ r.bob := hwf.1
  have hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk :=
    hpqpk_r.trans hbSetup_kyberPk_eq
  have hsk : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hkyb_r]; exact hbSetup_kyberSec_drop1_eq
  have hk_lens := n22_key_lengths
  have htr_setup := setupTrace_eq_t4_of_names halice hbob hopk
  -- Peel Call 0 (`evInit`)
  obtain ⟨pre0, s0, ss_after0, v0, vs0, hss0, hnet0, hreach1, hwf1, hrm0, hsub_v0, hsub0, hm1⟩ :=
    matchesEventsAt_run_peel (fun h => h [] rfl) hmrwf.2.1 hmrwf.2.2.1 hm0 (fun _ hw => hw)
  set tr0_pre := runSteps pre0 (setupTrace r)
  have hpki0_pre : PkiUnchanged tr0_pre :=
    pkiUnchanged_runSteps_network pre0 hnet0 (htr_setup ▸ pkiUnchanged_t4)
  have hnskip0_pre : NoSkippedKeyStored tr0_pre :=
    noSkippedKeyStored_runSteps_network pre0 hnet0 (htr_setup ▸ noSkippedKeyStored_t4)
  have hnt0_pre : NoThreatOrAliceDoneExcept none tr0_pre :=
    noThreat_runSteps_network pre0 hnet0 (htr_setup ▸ noThreat_t4)
  have hnoBob0_pre : NoPartyState "bob" tr0_pre :=
    noPartyState_of_noNew (noNewPartyState_runSteps_network pre0 _ hnet0)
      (noPartyState_setupTrace "bob" r)
  have hpki0 : PkiUnchanged (s0.next tr0_pre) := pkiUnchanged_step_party hrm0.1 hpki0_pre
  have hnoBob0 : NoPartyState "bob" (s0.next tr0_pre) :=
    noPartyState_of_noNew
      (noNewPartyState_step_other tr0_pre hrm0.1 (by rw [hrm0.2.1]; decide))
      hnoBob0_pre
  have ⟨hnskip0, hnt0, he0_gam⟩ :
      NoSkippedKeyStored (s0.next tr0_pre) ∧
      NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s0.next tr0_pre) ∧
      gamma interp S g (randTerm (tr0_pre.length + 1) 32) = compKyberE0 := by
    obtain ⟨_, hparty0, hfits0, hpeer0, hok0, _, hvis0_eq,
      inp0, drs0, outs0, hv0_split, _, hdr0, hout0, _, _⟩ := hrm0
    cases hs0 : s0 with
    | aliceStart a b idIdx regB bh =>
      rw [hs0] at hparty0 hpeer0 hok0 hvis0_eq
      have ha0 : a = "alice" := Option.some.inj hparty0; subst ha0
      have hb0 : b = "bob" := by simpa [Step.MatchesSetupPeer, hbob] using hpeer0
      subst hb0
      have hnext0_mv : (Step.aliceStart "alice" "bob" idIdx regB bh).next tr0_pre =
          (DY.Libsignal.Composed.Refinement.Move.aliceStart "alice" "bob" idIdx regB bh 35).next
            tr0_pre := by
        rw [b5_aliceStart_next]
        dsimp only [Step.next, Step.toInput]
        erw [stepIn_next]
      obtain ⟨o0_ok, ho0_ok⟩ := aliceStart_ok_trOfOut hok0
      have hlen_o0 : (aliceStartTrOfOut tr0_pre "alice" "bob" o0_ok).length = tr0_pre.length + 9 :=
        length_iniAliceStartTr tr0_pre "alice" "bob" o0_ok
      rcases aliceStart_next_cases "alice" "bob" idIdx regB bh 35 tr0_pre with
        h0 | h1 | ⟨ik_a, ik_b, _, spk0, _, pqpk0, _, opk0, _,
          _, _, _, _, _, _, _, h3⟩
      · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
      · have := (append_len tr0_pre (RndE 32)).symm.trans
          ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
      · let o_gen := aliceOut tr0_pre ik_a ik_b spk0 pqpk0 opk0
        have htr0_next : (Step.aliceStart "alice" "bob" idIdx regB bh).next tr0_pre =
            iniAliceStartTr tr0_pre "alice" "bob" o_gen :=
          hnext0_mv.trans h3
        have hout0_nil : outs0 = [] := by
          unfold OutputsMatch at hout0
          dsimp only [evInit] at hout0
          exact hout0
        rw [hout0_nil, List.append_nil] at hv0_split
        have hvis0_full : v0 =
            { kind := .recv,
              terms := received tr0_pre ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
              layout := .bundle, anchor := none } ::
            rngEntry (randTerm tr0_pre.length 32) ::
            (kyberCoinEntries (randTerm (tr0_pre.length + 1) 32) ++
              [{ rngEntry (randTerm (tr0_pre.length + 2) 32) with
                   anchor := some (tr0_pre.length + 5) }]) := by
          rw [hvis0_eq]; unfold stepView
          simp only [hok0, ↓reduceIte, htr0_next]
          rw [show exposures tr0_pre (iniAliceStartTr tr0_pre "alice" "bob" o_gen) = [] from
            exposures_aliceStartTrOfOut tr0_pre "alice" "bob" o_gen, List.append_nil]
          exact aliceVis_iniAliceStartTr tr0_pre "alice" "bob" o_gen bh
        have hdrs0_eq : drs0 =
            rngEntry (randTerm tr0_pre.length 32) ::
            (kyberCoinEntries (randTerm (tr0_pre.length + 1) 32) ++
              [{ rngEntry (randTerm (tr0_pre.length + 2) 32) with
                   anchor := some (tr0_pre.length + 5) }]) :=
          (List.cons.inj (hv0_split.symm.trans hvis0_full)).2
        have hsub_drs0 : ∀ w ∈ drs0, w ∈ vis₁ :=
          fun w hw => hsub_v0 w (hv0_split ▸ List.mem_cons_of_mem _ hw)
        rw [hdrs0_eq] at hdr0 hsub_drs0
        rw [htr0_next]
        exact ⟨noSkippedKeyStored_iniAliceStartTr hnskip0_pre,
               noThreat_iniAliceStartTr hnt0_pre,
               ev0_kyberEnt_pin hgwf hsub_drs0 hdr0⟩
    | _ => rw [hs0] at hfits0; cases hfits0
  -- Peel Call 1 (`evSend`)
  obtain ⟨pre1, s1, ss_after1, v1, vs1, hss1, hnet1, hreach2, hwf2, hrm1, _, hsub1, hm2⟩ :=
    matchesEventsAt_run_peel (fun h => h sentWireBytes rfl) hreach1 hwf1 hm1 hsub0
  set tr1_pre := runSteps pre1 (s0.next tr0_pre)
  have hpki1_pre : PkiUnchanged tr1_pre := pkiUnchanged_runSteps_network pre1 hnet1 hpki0
  have hnskip1_pre : NoSkippedKeyStored tr1_pre :=
    noSkippedKeyStored_runSteps_network pre1 hnet1 hnskip0
  have hnt1_pre : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) tr1_pre :=
    noThreat_runSteps_network pre1 hnet1 hnt0
  have hnoBob1_pre : NoPartyState "bob" tr1_pre :=
    noPartyState_of_noNew (noNewPartyState_runSteps_network pre1 _ hnet1) hnoBob0
  have hpki1 : PkiUnchanged (s1.next tr1_pre) := pkiUnchanged_step_party hrm1.1 hpki1_pre
  have hnoBob1 : NoPartyState "bob" (s1.next tr1_pre) :=
    noPartyState_of_noNew
      (noNewPartyState_step_other tr1_pre hrm1.1 (by rw [hrm1.2.1]; decide))
      hnoBob1_pre
  have ⟨hnskip1, hnt1⟩ :
      NoSkippedKeyStored (s1.next tr1_pre) ∧
      NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s1.next tr1_pre) := by
    have hfits1_cmd := hrm1.2.2.1
    have hok1 := hrm1.2.2.2.2.1
    cases s1 with
    | messageEncrypt me stateIdx cl pq =>
      exact ⟨noSkippedKeyStored_messageEncrypt me stateIdx cl pq hnskip1_pre,
             noThreat_messageEncrypt hnt1_pre⟩
    | messageEncryptAbort me stateIdx =>
      rw [step_ok_encryptAbort_false] at hok1; cases hok1
    | _ => cases hfits1_cmd
  -- Peel Call 2 (`evRecv sentWireBytes`)
  obtain ⟨pre2, s2, tail, v2, vs2, hss2, hnet2, hreach3, _, hrm2, hsub_v2, _, hm_nil⟩ :=
    matchesEventsAt_run_peel (fun h => h acceptMsg40 rfl) hreach2 hwf2 hm2 hsub1
  cases hm_nil with
  | nil htail_inv =>
    have hnet_tail : ∀ x ∈ tail, ∃ msg, x = .network msg :=
      fun x hx => step_invisible_eq_network (htail_inv x hx)
    set tr2_pre := runSteps pre2 (s1.next tr1_pre)
    have hpki2_pre : PkiUnchanged tr2_pre := pkiUnchanged_runSteps_network pre2 hnet2 hpki1
    have hnskip2_pre : NoSkippedKeyStored tr2_pre :=
      noSkippedKeyStored_runSteps_network pre2 hnet2 hnskip1
    have hnt2_pre : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) tr2_pre :=
      noThreat_runSteps_network pre2 hnet2 hnt1
    have hnoBob2_pre : NoPartyState "bob" tr2_pre :=
      noPartyState_of_noNew (noNewPartyState_runSteps_network pre2 _ hnet2) hnoBob1
    obtain ⟨hcls2, hparty2, hfits2, hpeer2, hok2, hexit2, hvis2_eq,
      inp2, drs2, outs2, hv2_split, _, hdr2, hout2, hrf2, _⟩ := hrm2
    obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_accept hexit2 ⟨_, rfl⟩ hout2
    cases hs2 : s2 with
    | messageDecrypt me stateIdx msgIdx pq spqr =>
      exfalso
      rw [hs2] at hparty2 hok2
      have hme : me = "bob" := Option.some.inj hparty2; subst hme
      rw [step_ok_decrypt] at hok2
      unfold messageDecrypt at hok2
      rw [run_bind_fst] at hok2
      rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr2_pre).1 with _ | st
      · rw [hst] at hok2; cases hok2
      · exact hnoBob2_pre stateIdx st (bks_stored_of_getLocalState hst)
    | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
      exfalso
      rw [hs2] at hparty2 hok2
      have hme : me = "bob" := Option.some.inj hparty2; subst hme
      rw [step_ok_decryptSkipped] at hok2
      unfold messageDecryptSkipped at hok2
      rw [run_bind_fst] at hok2
      rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr2_pre).1 with _ | st
      · rw [hst] at hok2; cases hok2
      · exact hnoBob2_pre stateIdx st (bks_stored_of_getLocalState hst)
    | bobStart b a kh regA mh pqIdx spqr =>
      rw [hs2] at hparty2 hpeer2 hok2 hvis2_eq hreach3
      have hb_eq : b = "bob" := Option.some.inj hparty2; subst hb_eq
      have ha_eq : a = "alice" := by simpa [Step.MatchesSetupPeer, halice] using hpeer2
      subst ha_eq
      have hnext_mv := step_next_bobStart "bob" "alice" kh regA mh pqIdx spqr tr2_pre
      have hview : stepView (.bobStart "bob" "alice" kh regA mh pqIdx spqr) tr2_pre
          (runWrapped (evRecv sentWireBytes)) =
          bobVis tr2_pre ((DY.Libsignal.Composed.Refinement.Move.bobStart "bob" "alice" kh regA
            mh pqIdx spqr 0).next tr2_pre) mh (bobOpkPk "bob" kh tr2_pre) ++
          exposures tr2_pre ((DY.Libsignal.Composed.Refinement.Move.bobStart "bob" "alice" kh regA
            mh pqIdx spqr 0).next tr2_pre) := by
        unfold stepView; simp only [hok2, ↓reduceIte]; rw [hnext_mv]
      have hpt_some : ∃ pt,
          receivedPlaintext tr2_pre
            ((DY.Libsignal.Composed.Refinement.Move.bobStart "bob" "alice" kh regA mh pqIdx
              spqr 0).next tr2_pre) = some pt := by
        rcases hpt : receivedPlaintext tr2_pre
            ((DY.Libsignal.Composed.Refinement.Move.bobStart "bob" "alice" kh regA mh pqIdx
              spqr 0).next tr2_pre) with _ | pt
        · exfalso
          have hw_mem : w_out ∈ v2 := by rw [hv2_split]; simp
          rw [hvis2_eq, hview, List.mem_append] at hw_mem
          rcases hw_mem with hw_bob | hw_exp
          · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil,
              List.mem_cons, List.mem_map] at hw_bob
            rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry] at hw_accept
          · have := exposures_kind_leak hw_exp
            rw [hw_accept] at this; cases this
        · exact ⟨pt, rfl⟩
      obtain ⟨pt, hpt⟩ := hpt_some
      obtain ⟨w⟩ := rpkT_bobStart_inv hpt
      have htr2_next : (Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre =
          bobStartTr tr2_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m :=
        hnext_mv.trans (w.next_eq 0)
      have hrec_terms : received tr2_pre [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
        simp only [received, List.filterMap_cons, List.filterMap_nil,
          rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
          rpkT_getMessageSentAt_of_at? w.hmsg]
      have hvis2_full : v2 =
          ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk "bob" kh tr2_pre).toList, .preKeyRecv, none⟩ ::
          rngEntry (randTerm tr2_pre.length 32) ::
          ⟨.accept, [w.m], .single,
            DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone
              tr2_pre (bobStartTr tr2_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed
                w.pqSalt w.m)⟩ ::
          exposures tr2_pre (bobStartTr tr2_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed
            w.pqSalt w.m) := by
        rw [hvis2_eq, hview, w.next_eq 0]
        unfold bobVis
        rw [hrec_terms, newRandoms_bobStartTr, receivedPlaintext_bobStartTr]
        rfl
      obtain ⟨hinp2_eq, _, hdrs2_eq⟩ :=
        split_vis_recv_rng (hv2_split.symm.trans hvis2_full) hw_accept
      have hrng_mem : rngEntry (randTerm tr2_pre.length 32) ∈ vis₁ := by
        apply hsub_v2; rw [hv2_split, hdrs2_eq]; simp
      rw [hdrs2_eq] at hdr2
      have hdhs_gam : gamma interp S g (randTerm tr2_pre.length 32) = n22BobDhs := by
        have h := drawsMatch_single_pin hgwf hrng_mem hdr2
        dsimp only [evRecv] at h
        rw [rngMsg39_eq_n22BobDhs, List.take_of_length_le (by rw [hk_lens.2.2.2.2.2.2.1])] at h
        exact h
      -- Pin PKI keys of `w`
      have hw_ikB : w.ikB = ikB := by
        rcases pki_pin_st hpki2_pre w.hik with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
        · exact absurd hp (by decide)
        · injection hk
        · injection hk with hkind _; cases hkind
        · injection hk with hkind _; cases hkind
      have hw_spk : w.spk = spkB := by
        rcases pki_pin_st hpki2_pre w.hspk with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
        · exact absurd hp (by decide)
        · injection hk with hkind _; cases hkind
        · injection hk
        · injection hk with hkind _; cases hkind
      have hw_pq : w.pqsk = pqskB := by
        rcases pki_pin_st hpki2_pre w.hpq with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
        · exact absurd hp (by decide)
        · injection hk with hkind _; cases hkind
        · injection hk with hkind _; cases hkind
        · injection hk
      have hw_opk : w.opk = none := (stOpt_opk_none_of_pkiUnchanged hpki2_pre w.hopk).2
      have hw_ikA : w.ikAPk = dhPk ikA := by
        rcases pki_pin_reg hpki2_pre w.hreg with ⟨_, hk, _⟩ | ⟨hp, _, _⟩
        · exact hk
        · exact absurd hp (by decide)
      -- Pin wire fields from `ReadsFaithfully`
      obtain ⟨p₂, hp₂, -⟩ := sentWireBytes_innerWireCanonical.1
      obtain ⟨hcnt_p₂, hek_p₂, hrk_p₂⟩ := sentWireBytes_counter_zero hp₂
      have hct_p₂ : p₂.kyberCiphertext = some (kyberKey compKyberCt0) :=
        interp0_compKyberCt0_eq ▸ sentWireBytes_kyberCiphertext hp₂
      rw [hinp2_eq] at hrf2
      dsimp only [ReadsFaithfully, evRecv, List.cons_append] at hrf2
      rcases hrf2 with ⟨_, _, _, ⟨p₁, hp₁, hbk₁, hct₁, _⟩, p₂', hp₂', hFaith⟩
      cases hp₂.symm.trans hp₁
      cases hp₂.symm.trans hp₂'
      have hek_gam : gamma interp S g w.ek = n22EkBytes := by
        have hdrop := congrArg (List.drop 1) hbk₁
        rw [List.drop_take] at hdrop
        exact hdrop.symm.trans hek_p₂
      have hct_gam : gamma interp S g w.ct = compKyberCt0 := by
        rw [hct_p₂] at hct₁
        unfold kyberKey at hct₁
        exact (List.cons.inj (Option.some.inj hct₁)).2.symm
      rcases hFaith with ⟨msg_f, hparse_f, _, _, _, _, hrk_w_p, _, hctr_w_p, _⟩
      rw [w.hparse] at hparse_f
      injection hparse_f with hmsg_eq; subst hmsg_eq
      have hcnt0 : w.msg.counter.toNat = 0 := hctr_w_p.trans hcnt_p₂
      have hrk_msg_gam : gamma interp S g w.msg.ratchetKey = n22SenderRkBytes :=
        hrk_w_p.trans hrk_p₂
      -- Pin `w.ct` via `SpqrInv` (`BobDone` -> unique `AliceDone` at `tr0_pre.length + 5`)
      have hw_out_opk : w.out.opk = none := by
        show w.opk.map dhPk = none; rw [hw_opk]; rfl
      have ⟨hnt_b, hBobDone⟩ := noThreat_and_bobDone_bobStartTr
        (b := "bob") (a := "alice") (c' := w.c') (spqr' := w.spqr')
        (key := w.key) (seed := w.seed) (pqSalt := w.pqSalt) (m := w.m)
        hnt2_pre hw_out_opk hcnt0
      have hreach_b : (bobStartTr tr2_pre "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed
          w.pqSalt w.m).Reachable reachability := htr2_next ▸ hreach3
      have hinv_b := spqrInv_of_reachable _ hreach_b
      have hw_ct_eq : w.ct = (DY.PQKem.kemEncap r.pqpkPubTerm
          (randTerm (tr0_pre.length + 1) 32)).1 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbd_or⟩ :=
          hinv_b.bobDone "bob" "alice" w.out.ikB w.out.ikA w.out.spk w.out.pqpk none
            w.out.ek w.out.ct w.out.keys (tr2_pre.length + 2) hBobDone
        rcases hbd_or with ⟨j, a', b', spk', opk', _, hAliceAt⟩ | ⟨k, hkc, _⟩ | ⟨k, hks, _⟩ | ⟨k, hkb, _⟩
        · have hj_some : some (tr0_pre.length + 5) = some j := by
            apply hnt_b.2.2.2 j a' b' w.out.ikA w.out.ikB spk' w.out.pqpk opk' w.out.ek w.out.ct w.out.keys
            rw [DY.Trace.getEventAt_eq_1]
            rw [DY.Trace.EventLoggedAt_eq_1] at hAliceAt
            rw [hAliceAt]
          injection hj_some with hj_eq; subst hj_eq
          obtain ⟨t0, sA, ht0_eq, _, _, _, _, hAliceAgr, _⟩ :=
            hinv_b.aliceDone a' b' w.out.ikA w.out.ikB spk' w.out.pqpk opk' w.out.ek w.out.ct
              w.out.keys (tr0_pre.length + 5) hAliceAt
          have ht0 : t0 = tr0_pre.length := by omega
          subst ht0
          have hct_fst := congrArg Prod.fst hAliceAgr
          dsimp only [DY.Libsignal.PQXDH.aliceAgreement] at hct_fst
          have hout_ct : w.out.ct = w.ct := rfl
          have hout_pq : w.out.pqpk = DY.PQKem.kemPk pqskB := by
            show DY.PQKem.kemPk w.pqsk = _; rw [hw_pq]
          have hpq_term : r.pqpkPubTerm = DY.PQKem.kemPk pqskB := by
            dsimp only [ProtocolSetup.pqpkPubTerm]
            rw [setupPublic_6_bridge r hNe]
            rfl
          rw [hout_ct, hout_pq, ← hpq_term] at hct_fst
          exact hct_fst
        · exfalso
          apply hnt_b.1 k "alice" w.out.ikA
          rw [DY.Trace.getEventAt_eq_1]
          rw [DY.Trace.EventLoggedAt_eq_1] at hkc
          rw [hkc]
        · exfalso
          apply hnt_b.2.1 k "bob" w.out.spk
          rw [DY.Trace.getEventAt_eq_1]
          rw [DY.Trace.EventLoggedAt_eq_1] at hks
          rw [hks]
        · exfalso
          apply hnt_b.2.2.1 k
          rw [DY.Trace.getEventAt_eq_1]
          rw [DY.Trace.EventLoggedAt_eq_1] at hkb
          rw [hkb]
      have hnot_km : ¬ KyberMismatchOn interp r S g p₂ ⟨w.ek, w.ct, w.raw⟩ :=
        not_kyberMismatchOn_compKyberRow0 hReal hw_ct_eq hpk hsk he0_gam
      -- Pin KEM shared secret & `w.keys.rk`
      have hsec_eq := setupSecret_eq r hNe
      have hs0_eq : setupSecret r 0 = ikA := hsec_eq.1
      have hs1_eq : setupSecret r 1 = ikB := hsec_eq.2.1
      have hs2_eq : setupSecret r 2 = spkB := hsec_eq.2.2.1
      have hs4_eq : setupSecret r 4 = pqskB := hsec_eq.2.2.2.1
      have hgam_sec := gamma_setupSecret interp r S g hCompat hNe
      have hikA_sk_gam : gamma interp S g ikA = hbSetup.aliceId := by
        rw [← hs0_eq, hgam_sec.1, haliceId_r]
      have hikA_gam : gamma interp S g (dhPk ikA) = x25519PubBytesFast hbSetup.aliceId := by
        rw [gamma_dhPk_real S g hReal (by rw [hikA_sk_gam]; exact hk_lens.1), hikA_sk_gam]
      have hikB_gam : gamma interp S g ikB = hbSetup.bobId := by
        rw [← hs1_eq, hgam_sec.2.1, hbobId_r]
      have hspk_gam : gamma interp S g spkB = hbSetup.spk := by
        rw [← hs2_eq, hgam_sec.2.2.1, hspk_r]
      obtain ⟨ss_w, hdec_w, hss_w_gam⟩ :=
        gamma_kemSS_of_not_implicitReject interp r S g p₂ ⟨w.ek, w.ct, w.raw⟩ compKyberCt0
          hCompat hNe hnot_km hct_p₂ compKyberCt0_length hct_gam
      rw [kyberDecaps_compKyberCt0_real hReal hsk] at hss_w_gam
      rw [hs4_eq] at hdec_w
      have hagree_w := w.hagree
      rw [hw_ikB, hw_spk, hw_pq, hw_opk, hw_ikA] at hagree_w
      have hkeys_w : w.keys = pqxdhKdf (pqxdhIkm (agree (dhPk ikA) spkB)
          (agree w.ek ikB) (agree w.ek spkB) none ss_w) := by
        unfold DY.Libsignal.PQXDH.bobAgreement at hagree_w
        dsimp only [Pure.pure] at hagree_w
        rw [hdec_w] at hagree_w
        injection hagree_w with hk_eq
        exact hk_eq.symm
      have hrk0_gam : gamma interp S g w.keys.rk = n22BobRk0 := by
        rw [hkeys_w, (gamma_pqxdhKdf interp S g _).1, gamma_pqxdhIkm]
        simp only [Option.map_none, gamma_agree interp hEq, hikA_gam, hikB_gam, hspk_gam,
          hek_gam, hss_w_gam]
        rw [interp_x25519Dh_real hReal hk_lens.2.2.1 (x25519PubBytesFast_length _),
            interp_x25519Dh_real hReal hk_lens.2.1 hk_lens.2.2.2.1,
            interp_x25519Dh_real hReal hk_lens.2.2.1 hk_lens.2.2.2.1]
        unfold pqxdhIkmBytes Symbolic.Swarm.CREF.TR.discontinuityBytes
        dsimp only
        rw [hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal, tr_pqxdhLabelBytes_eq]
        exact cert_n22BobRk0
      -- Pin `w.c'` and `rpkR_finalSt w`
      obtain ⟨_, hc'_eq⟩ := consumeMessageKey_zero_inv rfl hcnt0 w.hcons
      have hc'Rk : w.c'.ratchetKey = w.msg.ratchetKey := by rw [hc'_eq]; rfl
      have hc'Ck_gam : gamma interp S g w.c'.chainKey = n22BobCk1 := by
        have hck : w.c'.chainKey =
            (kdfCk (createChain w.keys.rk w.msg.ratchetKey spkB).2).1 := by
          rw [hc'_eq]; dsimp only [bobRatchetedChain]; rw [hw_spk]
        rw [hck, gamma_kdfCk_fst, hmacSha256Fast_eq_real hReal,
            gamma_createChain_snd_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
              (by rw [hspk_gam]; exact hk_lens.2.2.1)
              (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
            hrk0_gam, hrk_msg_gam, hspk_gam, cert_n22BobCk0]
        exact cert_n22BobCk1
      let stB := rpkR_finalSt w
      have hstB_rk : gamma interp S g stB.rk = n22BobRk := by
        show gamma interp S g
          (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
            w.msg.ratchetKey (randTerm tr2_pre.length 32)).1 = n22BobRk
        have hout_rk : w.out.keys = w.keys := rfl
        have hout_spk : w.out.spkSk = w.spk := rfl
        rw [hout_rk, hout_spk, hw_spk,
            gamma_createChain_fst_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr2_pre.length 32)
              (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.1)
              (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
            gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
              (by rw [hspk_gam]; exact hk_lens.2.2.1)
              (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
            hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, cert_n22BobRkMid]
        exact cert_n22BobRk
      have hstB_dhs : gamma interp S g stB.dhs = n22BobDhs := hdhs_gam
      have hstB_cks : gamma interp S g stB.cks = n22BobCks := by
        show gamma interp S g
          (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
            w.msg.ratchetKey (randTerm tr2_pre.length 32)).2 = n22BobCks
        have hout_rk : w.out.keys = w.keys := rfl
        have hout_spk : w.out.spkSk = w.spk := rfl
        rw [hout_rk, hout_spk, hw_spk,
            gamma_createChain_snd_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr2_pre.length 32)
              (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.1)
              (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
            gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
              (by rw [hspk_gam]; exact hk_lens.2.2.1)
              (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
            hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, cert_n22BobRkMid]
        exact cert_n22BobCks
      have hstB_recv : stB.recv = [w.c'] := by
        show setRecvChain [bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk] w.c' = [w.c']
        unfold setRecvChain bobRatchetedChain
        dsimp only [List.map]
        rw [hc'Rk, beq_self_eq_true]
        rfl
      -- Assemble trace invariants on `runTrace r ss₁`
      have hrt : runTrace r ss₁ =
          runSteps tail ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre) := by
        unfold runTrace
        rw [hss0, hss1, hss2, hs2]
        simp only [runSteps_append, runSteps, tr0_pre, tr1_pre, tr2_pre]
      have hpki2 : PkiUnchanged
          ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre) :=
        pkiUnchanged_step_party rfl hpki2_pre
      have hnskip2 : NoSkippedKeyStored
          ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre) := by
        rw [htr2_next]; exact noSkippedKeyStored_bobStartTr hnskip2_pre hcnt0
      have huniq_bob2 : ∀ idx st,
          (((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre).at? idx :
            Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB := by
        intro idx st hat
        rw [htr2_next] at hat
        rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, h0⟩ | ⟨_, _, hst_eq⟩
        · exact False.elim (hnoBob2_pre idx st h0)
        · exact hst_eq
      have hnoNew_tail := noNewPartyState_runSteps_network (party := "bob") tail
        ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre) hnet_tail
      refine ⟨stB,
        hrt ▸ pkiUnchanged_runSteps_network tail hnet_tail hpki2,
        hrt ▸ noSkippedKeyStored_runSteps_network tail hnet_tail hnskip2,
        ?_, hstB_rk, hstB_dhs, hstB_cks, ⟨w.c', hstB_recv, hc'Ck_gam⟩⟩
      intro stateIdx st hget
      rw [hrt, getLocalState_fst] at hget
      rcases hat : ((runSteps tail
          ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre)).at? stateIdx :
          Option TRStEntry) with _ | ⟨⟨p, st0⟩⟩
      · rw [hat] at hget; cases hget
      · rw [hat] at hget
        by_cases hp : p = "bob"
        · subst hp
          simp only [↓reduceIte, Option.some.injEq] at hget
          subst st0
          by_cases hlt : stateIdx <
              ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre).length
          · rw [at?_of_le_lt hnoNew_tail.1 hlt] at hat
            exact huniq_bob2 stateIdx st hat
          · exact False.elim (hnoNew_tail.2 stateIdx st (Nat.le_of_not_lt hlt) hat)
        · simp [hp] at hget
    | _ => rw [hs2] at hfits2; cases hfits2

/-! ## 4. `BobLeakInv` & Exhaustive 7-Constructor Bob Leak Inversion -/

private structure BobLeakInv (r : ProtocolSetup) (stB : TRState) (tr : ExecTrace) : Prop where
  onlyBobPq : ∀ idx kst, (tr.at? idx : Option PQXDHStEntry) = some ⟨⟨"bob", kst⟩⟩ →
    kst = { kind := .identity, sk := setupSecret r 1 } ∨
    kst = { kind := .signedPrekey, sk := setupSecret r 2 } ∨
    kst = { kind := .pqPrekey, sk := setupSecret r 4 }
  noSkipped : NoSkippedKeyStored tr
  uniqueBob : ∀ stateIdx st,
    ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr).1 =
      some st → st = stB

private theorem noSkipped_of_appendsOnlyExposure {t t' : ExecTrace}
    (hexp : AppendsOnlyExposure t t') (hno : NoSkippedKeyStored t) :
    NoSkippedKeyStored t' := by
  intro idx s pk n seed rIdx src hev
  rw [DY.Trace.getEventAt_eq_1] at hev
  rcases hat' : (t'.at? idx : Option TREntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat'] at hev; cases hev
  · rw [hat'] at hev
    injection hev with hev_eq
    subst hev_eq
    by_cases hi : idx < t.length
    · have hi' : idx < t'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le t t' hexp.1)
      have hat₀ : (t.at? idx : Option TREntry) =
          some ⟨.SkippedKeyStored s pk n seed rIdx src⟩ := by
        simp only [DY.Trace.at?, hi, hi', ↓reduceDIte] at hat' ⊢
        rwa [DY.Trace.at_le t t' idx hi hexp.1]
      refine hno idx s pk n seed rIdx src ?_
      rw [DY.Trace.getEventAt_eq_1, hat₀]
    · by_cases hi' : idx < t'.length
      · simp only [DY.Trace.at?, hi', ↓reduceDIte] at hat'
        exact (hexp.2 idx hi' (Nat.le_of_not_lt hi)).2 _ hat'
      · simp [DY.Trace.at?, hi'] at hat'

private theorem bobLeakInv_append_net {r : ProtocolSetup} {stB : TRState} {tr : ExecTrace}
    (msg : DY.Bytes) (hinv : BobLeakInv r stB tr) :
    BobLeakInv r stB (tr.append (NetE msg)) := by
  have hexp : AppendsOnlyExposure tr (tr.append (NetE msg)) := by
    refine ⟨DY.Trace.append_le tr (NetE msg), fun i hi hge => ?_⟩
    have hlen : (tr.append (NetE msg)).length = tr.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hi_eq : i = tr.length := by omega
    subst hi_eq
    have hat : (tr.append (NetE msg)).at tr.length hi = DY.TraceEntryHas.inj (NetE msg) := by
      simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
    rw [hat]
    exact ⟨rfl, fun _ h => by cases h⟩
  refine ⟨?_, noSkipped_of_appendsOnlyExposure hexp hinv.noSkipped, fun stateIdx st hget => ?_⟩
  · intro idx kst hat
    rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
    · exact hinv.onlyBobPq idx kst hat0
    · cases hproj
  · rw [getLocalState_fst_of_appendsOnlyExposure hexp] at hget
    exact hinv.uniqueBob stateIdx st hget

private theorem bobLeakInv_runSteps_invisible {r : ProtocolSetup} {stB : TRState} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      BobLeakInv r stB tr → BobLeakInv r stB (runSteps pre tr)
  | [], _, _, hinv => hinv
  | s :: pre, tr, hpre, hinv => by
    obtain ⟨m, rfl⟩ := step_invisible_eq_network (hpre s List.mem_cons_self)
    have hstep : (Step.network m).next tr = tr.append (NetE m) := by
      dsimp only [Step.next, Step.toInput]
      erw [stepIn_next]
      exact (Symbolic.Swarm.CREF.TR.Runs.sendMessage tr m).2
    rw [runSteps, hstep]
    exact bobLeakInv_runSteps_invisible pre
      (fun x hx => hpre x (List.mem_cons_of_mem _ hx))
      (bobLeakInv_append_net m hinv)

private theorem onlyBobPq_exposeSpqr {r : ProtocolSetup} {stB : TRState} {stateIdx : Nat}
    {tr : ExecTrace} (hinv : BobLeakInv r stB tr) :
    ∀ idx kst,
      (((DY.Libsignal.TripleRatchet.exposeSpqr "bob" stateIdx).run tr).2.val.at? idx :
        Option PQXDHStEntry) = some ⟨⟨"bob", kst⟩⟩ →
      kst = { kind := .identity, sk := setupSecret r 1 } ∨
      kst = { kind := .signedPrekey, sk := setupSecret r 2 } ∨
      kst = { kind := .pqPrekey, sk := setupSecret r 4 } := by
  have hact : Preserves (fun t => ∀ idx kst,
      (t.at? idx : Option PQXDHStEntry) = some ⟨⟨"bob", kst⟩⟩ →
      kst = { kind := .identity, sk := setupSecret r 1 } ∨
      kst = { kind := .signedPrekey, sk := setupSecret r 2 } ∨
      kst = { kind := .pqPrekey, sk := setupSecret r 4 })
      (DY.Libsignal.TripleRatchet.exposeSpqr "bob" stateIdx) := by
    unfold DY.Libsignal.TripleRatchet.exposeSpqr
    refine Preserves.bind (Preserves.getLocalState_tr "bob" stateIdx) fun st => ?_
    refine Preserves.bind ?_ fun _ => ?_
    · intro t ht idx kst hat
      rw [logEvent_snd_eq] at hat
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · exact ht idx kst hat0
      · cases hproj
    · intro t ht idx kst hat
      rw [(Symbolic.Swarm.CREF.TR.Runs.sendMessage t st.spqr).2] at hat
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · exact ht idx kst hat0
      · cases hproj
  exact hact tr hinv.onlyBobPq

private theorem bobLeakInv_exposeSpqr {r : ProtocolSetup} {stB : TRState} {stateIdx : Nat}
    {tr : ExecTrace} (hinv : BobLeakInv r stB tr) :
    BobLeakInv r stB ((Step.exposeSpqr "bob" stateIdx).next tr) := by
  rw [step_next_exposeSpqr]
  have hexp := exposeSpqr_appendsOnlyExposure "bob" stateIdx tr
  refine ⟨onlyBobPq_exposeSpqr hinv, noSkipped_of_appendsOnlyExposure hexp hinv.noSkipped, ?_⟩
  intro idx st hget
  rw [getLocalState_fst_of_appendsOnlyExposure hexp] at hget
  exact hinv.uniqueBob idx st hget

private theorem exposures_refl (tr : ExecTrace) : exposures tr tr = [] := by
  simp [exposures, DY.Libsignal.Composed.Refinement.newIndices]

private theorem stepView_leak_eq_exposures {s : Step} (hleak : s.IsLeak) (tr : ExecTrace) :
    stepView s tr false = exposures tr (s.next tr) := by
  cases s <;> cases hleak <;> (unfold stepView; dsimp only; split <;> rfl)

private theorem getKey_bob_snd {tr : ExecTrace} (stateIdx : Nat) (kind : KeyKind) :
    ((DY.Libsignal.PQXDH.getKey "bob" stateIdx kind).run tr).2.val = tr := by
  have hact : Preserves (fun t => t = tr) (DY.Libsignal.PQXDH.getKey "bob" stateIdx kind) := by
    unfold DY.Libsignal.PQXDH.getKey
    exact Preserves.bind (Preserves.getLocalState_pq "bob" stateIdx) fun _ =>
      Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  exact hact tr rfl

private theorem bob_leak_forces_spqr {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {stB : TRState} {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {k : HwBytes} {evs : List CliEvent} {vis : List VisEntry}
    (hinv : BobLeakInv r stB tr)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.env (.leak "bob" k) :: evs) vis)
    (hgs : GhostAndSemMatchSetup interp r S g)
    (hNe : r.alice ≠ r.bob)
    (hIkB : k ≠ secretBytes r 1)
    (hSpk : k ≠ secretBytes r 2)
    (hPq : k ≠ r.kyberSecB)
    (hRk : k ≠ gamma interp S g stB.rk ∧ k ≠ clamp (gamma interp S g stB.rk))
    (hDhs : k ≠ gamma interp S g stB.dhs ∧ k ≠ clamp (gamma interp S g stB.dhs))
    (hCks : k ≠ gamma interp S g stB.cks ∧ k ≠ clamp (gamma interp S g stB.cks))
    (hCkr : ∀ c ∈ stB.recv,
      k ≠ gamma interp S g c.chainKey ∧ k ≠ clamp (gamma interp S g c.chainKey)) :
    (k = gamma interp S g stB.spqr ∨ k = clamp (gamma interp S g stB.spqr)) ∧
    ∃ tr' ss' vs',
      BobLeakInv r stB tr' ∧
      StepsWF ss' tr' ∧
      MatchesEventsAt interp r S g initIds tr' ss' evs vs' := by
  cases hm with
  | @env _ _ pre s ss' _ _ v vs' hpre_inv hem hrest =>
    have hwf5 := stepsWF_append_right pre hwf
    obtain ⟨_, hloc, hwf_after⟩ := hwf5
    set tr₅ := runSteps pre tr
    have hinv5 : BobLeakInv r stB tr₅ := bobLeakInv_runSteps_invisible pre hpre_inv hinv
    obtain ⟨_, hleak, hparty, hvis_eq, w, hw_single, hbm⟩ := hem
    rw [stepView_leak_eq_exposures hleak tr₅] at hvis_eq
    have hexp_eq : exposures tr₅ (s.next tr₅) = [w] := hvis_eq.symm.trans hw_single
    cases s with
    | compromiseIK p stateIdx =>
      have hp : p = "bob" := hparty p rfl; subst hp
      have hnext_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseIK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability ("bob", stateIdx) tr₅
      rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
          unfold DY.Libsignal.PQXDH.getKey
          rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
        have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · by_cases hp' : p' = "bob"
        · subst hp'
          rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl
          · have hmove_next :
                (DY.Libsignal.Composed.Refinement.Move.compromiseIK "bob" stateIdx).next tr₅ =
                  (Step.compromiseIK "bob" stateIdx).next tr₅ := by
              rw [hnext_eq]
              dsimp only [DY.Libsignal.Composed.Refinement.Move.next,
                DY.Libsignal.Composed.Refinement.Move.act]
              exact run_bind_pure_snd _ tr₅
            have hvis_c := compromise_vis
              (m := .compromiseIK "bob" stateIdx) (pq := false) rfl hat rfl
            unfold DY.Libsignal.Composed.Refinement.Move.vis at hvis_c
            dsimp only [List.nil_append] at hvis_c
            rw [hmove_next, hexp_eq] at hvis_c
            cases List.singleton_inj.mp hvis_c.symm
            unfold BytesMatchEntry at hbm
            dsimp only [List.map] at hbm
            have hk_eq : gamma interp S g (setupSecret r 1) = k := List.singleton_inj.mp hbm.2
            rw [(gamma_setupSecret interp r S g hgs hNe).2.1] at hk_eq
            exact absurd hk_eq.symm hIkB
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
        · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .identity).run tr₅).1 = none := by
            unfold DY.Libsignal.PQXDH.getKey
            rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]; simp [hp']
          have htr_eq : (Step.compromiseIK "bob" stateIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseIK
            rw [run_bind_snd, hnone, getKey_bob_snd]
          rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | compromiseSPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseSPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability ("bob", stateIdx) tr₅
      rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
          unfold DY.Libsignal.PQXDH.getKey
          rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
        have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · by_cases hp' : p' = "bob"
        · subst hp'
          rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
          · have hmove_next :
                (DY.Libsignal.Composed.Refinement.Move.compromiseSPK "bob" stateIdx).next tr₅ =
                  (Step.compromiseSPK "bob" stateIdx).next tr₅ := by
              rw [hnext_eq]
              dsimp only [DY.Libsignal.Composed.Refinement.Move.next,
                DY.Libsignal.Composed.Refinement.Move.act]
              exact run_bind_pure_snd _ tr₅
            have hvis_c := compromise_vis
              (m := .compromiseSPK "bob" stateIdx) (pq := false) rfl hat rfl
            unfold DY.Libsignal.Composed.Refinement.Move.vis at hvis_c
            dsimp only [List.nil_append] at hvis_c
            rw [hmove_next, hexp_eq] at hvis_c
            cases List.singleton_inj.mp hvis_c.symm
            unfold BytesMatchEntry at hbm
            dsimp only [List.map] at hbm
            have hk_eq : gamma interp S g (setupSecret r 2) = k := List.singleton_inj.mp hbm.2
            rw [(gamma_setupSecret interp r S g hgs hNe).2.2.1] at hk_eq
            exact absurd hk_eq.symm hSpk
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
        · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .signedPrekey).run tr₅).1 = none := by
            unfold DY.Libsignal.PQXDH.getKey
            rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]; simp [hp']
          have htr_eq : (Step.compromiseSPK "bob" stateIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseSPK
            rw [run_bind_snd, hnone, getKey_bob_snd]
          rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | compromisePQSPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromisePQSPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability ("bob", stateIdx) tr₅
      rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
      · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
          unfold DY.Libsignal.PQXDH.getKey
          rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
        have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
          rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
          rw [run_bind_snd, hnone, getKey_bob_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · by_cases hp' : p' = "bob"
        · subst hp'
          rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
          · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
              unfold DY.Libsignal.PQXDH.getKey
              rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
            have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
              rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
              rw [run_bind_snd, hnone, getKey_bob_snd]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
          · have hmove_next :
                (DY.Libsignal.Composed.Refinement.Move.compromisePQSPK "bob" stateIdx).next tr₅ =
                  (Step.compromisePQSPK "bob" stateIdx).next tr₅ := by
              rw [hnext_eq]
              dsimp only [DY.Libsignal.Composed.Refinement.Move.next,
                DY.Libsignal.Composed.Refinement.Move.act]
              exact run_bind_pure_snd _ tr₅
            have hvis_c := compromise_vis
              (m := .compromisePQSPK "bob" stateIdx) (pq := true) rfl hat rfl
            unfold DY.Libsignal.Composed.Refinement.Move.vis at hvis_c
            dsimp only [List.nil_append] at hvis_c
            rw [hmove_next, hexp_eq] at hvis_c
            cases List.singleton_inj.mp hvis_c.symm
            unfold BytesMatchEntry at hbm
            dsimp only [↓reduceIte] at hbm
            exact absurd hbm.2 hPq
        · have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .pqPrekey).run tr₅).1 = none := by
            unfold DY.Libsignal.PQXDH.getKey
            rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd, hat]; simp [hp']
          have htr_eq : (Step.compromisePQSPK "bob" stateIdx).next tr₅ = tr₅ := by
            rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromisePQSPK
            rw [run_bind_snd, hnone, getKey_bob_snd]
          rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | compromiseOPK b stateIdx =>
      have hb : b = "bob" := hparty b rfl; subst hb
      have hnext_eq : (Step.compromiseOPK "bob" stateIdx).next tr₅ =
          ((DY.Libsignal.PQXDH.compromiseOPK "bob" stateIdx).run tr₅).2.val :=
        stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability ("bob", stateIdx) tr₅
      have hnone : ((DY.Libsignal.PQXDH.getKey "bob" stateIdx .oneTimePrekey).run tr₅).1 = none := by
        unfold DY.Libsignal.PQXDH.getKey
        rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd]
        rcases hat : (tr₅.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨p', st⟩⟩
        · rfl
        · by_cases hp' : p' = "bob"
          · subst hp'
            rcases hinv5.onlyBobPq stateIdx st hat with rfl | rfl | rfl <;>
              simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_failure]
          · simp [hp']
      have htr_eq : (Step.compromiseOPK "bob" stateIdx).next tr₅ = tr₅ := by
        rw [hnext_eq]; unfold DY.Libsignal.PQXDH.compromiseOPK
        rw [run_bind_snd, hnone, getKey_bob_snd]
      rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
    | exposeSkipped skIdx =>
      dsimp only [Step.LocalOk] at hloc
      unfold isSkippedChainCurrent at hloc
      rcases hev : tr₅.getEventAt TREvent skIdx with _ | ev
      · rw [hev] at hloc; cases hloc
      · rw [hev] at hloc
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          exact absurd hev (hinv5.noSkipped skIdx s pk n seed rIdx src)
        | _ => cases hloc
    | exposeKey me stateIdx kc =>
      have hme : me = "bob" := hparty me rfl; subst hme
      rcases hget : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr₅).1 with _ | st
      · have htr_eq : (Step.exposeKey "bob" stateIdx kc).next tr₅ = tr₅ := by
          rw [step_next_exposeKey]; unfold DY.Libsignal.TripleRatchet.exposeKey
          rw [run_bind_snd, hget, getLocalState_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · have hst_eq := hinv5.uniqueBob stateIdx st hget
        subst st
        have hmove_eq : exposures tr₅ ((Step.exposeKey "bob" stateIdx kc).next tr₅) =
            DY.Libsignal.Composed.Refinement.Move.vis (.exposeKey "bob" stateIdx kc) tr₅ := by
          unfold DY.Libsignal.Composed.Refinement.Move.vis
          rw [List.nil_append, exposeKey_next_eq, step_next_exposeKey]
        cases kc with
        | rk =>
          rw [hmove_eq, visOf_exposeKey_rk hget] at hexp_eq
          cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
          cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hRk.1 h; exact hRk.2 h)
        | dhs =>
          rw [hmove_eq, visOf_exposeKey_dhs hget] at hexp_eq
          cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
          cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hDhs.1 h; exact hDhs.2 h)
        | cks =>
          rw [hmove_eq, visOf_exposeKey_cks hget] at hexp_eq
          cases List.singleton_inj.mp hexp_eq.symm
          obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
          cases List.singleton_inj.mp ht_eq.symm
          exact absurd hkb (by rintro (h | h); exact hCks.1 h; exact hCks.2 h)
        | ckr pk =>
          rcases hf : findRecvChain stB.recv pk with _ | c
          · have htr_eq : (Step.exposeKey "bob" stateIdx (.ckr pk)).next tr₅ = tr₅ := by
              rw [step_next_exposeKey]; unfold DY.Libsignal.TripleRatchet.exposeKey
              rw [run_bind_snd, hget, getLocalState_snd]
              simp [hf, DY.Traceful.run_failure]
            rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
          · have hc_mem : c ∈ stB.recv := List.mem_of_find?_eq_some hf
            rw [hmove_eq, visOf_exposeKey_ckr hget hf] at hexp_eq
            cases List.singleton_inj.mp hexp_eq.symm
            obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
            cases List.singleton_inj.mp ht_eq.symm
            exact absurd hkb (by
              rintro (h | h)
              · exact (hCkr c hc_mem).1 h
              · exact (hCkr c hc_mem).2 h)
    | exposeSpqr me stateIdx =>
      have hme : me = "bob" := hparty me rfl; subst hme
      rcases hget : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
          Traceful TRState).run tr₅).1 with _ | st
      · have htr_eq : (Step.exposeSpqr "bob" stateIdx).next tr₅ = tr₅ := by
          rw [step_next_exposeSpqr]; unfold DY.Libsignal.TripleRatchet.exposeSpqr
          rw [run_bind_snd, hget, getLocalState_snd]
        rw [htr_eq, exposures_refl] at hexp_eq; cases hexp_eq
      · have hst_eq := hinv5.uniqueBob stateIdx st hget
        subst st
        have hmove_eq : exposures tr₅ ((Step.exposeSpqr "bob" stateIdx).next tr₅) =
            DY.Libsignal.Composed.Refinement.Move.vis (.exposeSpqr "bob" stateIdx) tr₅ := by
          unfold DY.Libsignal.Composed.Refinement.Move.vis
          rw [List.nil_append, exposeSpqr_next_eq, step_next_exposeSpqr]
        rw [hmove_eq, visOf_exposeSpqr hget] at hexp_eq
        cases List.singleton_inj.mp hexp_eq.symm
        obtain ⟨_, ⟨t, ht_eq, hkb⟩⟩ := hbm
        cases List.singleton_inj.mp ht_eq.symm
        exact ⟨hkb, _, ss', vs', bobLeakInv_exposeSpqr hinv5, hwf_after, hrest⟩
    | _ => cases hleak

private theorem ne_and_ne_clamp_of_len {k y : HwBytes}
    (hk : k.length ≠ 32) (hy : y.length = 32) :
    k ≠ y ∧ k ≠ clamp y :=
  ⟨fun h => hk (h ▸ hy), fun h => hk ((congrArg List.length h).trans ((clamp_length y).trans hy))⟩

/-! ## 5. Top-Level `¬ Explains`, `¬ CollisionAfterExplainedPrefix`, and `SpecHalf` -/

/-- No symbolic execution `(g, ss, vis)` explains `n22Trace` under `CliSetupMatchesRealPinnedSpec`. -/
theorem not_explains_n22_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinnedSpec n22Setup (interp, W) r) :
    ¬ Explains interp r S g ss vis n22Trace := by
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r := fits_spec_eq_hb ▸ hf
  rw [n22Trace_eq]
  intro hex
  have hCompat := hex.1
  have ⟨⟨⟨hwf, _, _, _, _, _, _, hbobId_r, hspk_r, _, _, _, hkyb_r, _, _, _⟩, _, _⟩, _, _, _⟩ :=
    hf_hb
  have hNe : r.alice ≠ r.bob := hwf.1
  have hsec_eq := setupSecret_eq r hNe
  obtain ⟨ss₁, ss₂, vis₁, vis₂, initIds₁, _, _, hex₁, hwf₂, hm₂⟩ := explains_append_split hex
  obtain ⟨stB, hpki₃, hnskip₃, huniq₃, hrk₃, hdhs₃, hcks₃, c1, hrecv₃, hck1₃⟩ :=
    prefix_bob_state_inv hf_hb hex₁
  have hinv₃ : BobLeakInv r stB (runTrace r ss₁) := by
    refine ⟨?_, hnskip₃, huniq₃⟩
    intro idx kst hat
    rcases pki_pin_st hpki₃ hat with ⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
    · exact absurd hp (by decide)
    · rw [hsec_eq.2.1]; exact Or.inl hk
    · rw [hsec_eq.2.2.1]; exact Or.inr (Or.inl hk)
    · rw [hsec_eq.2.2.2.1]; exact Or.inr (Or.inr hk)
  have hk_ne := n22LeakKey1_ne_bobKeys
  have hk_lens := n22_key_lengths
  obtain ⟨hspqr1, tr₄, ss₄, vs₄, hinv₄, hwf₄, hm₄⟩ :=
    bob_leak_forces_spqr hinv₃ hwf₂ hm₂ hCompat hNe
      (by rw [hbobId_r]; exact hk_ne.1.1)
      (by rw [hspk_r]; exact hk_ne.2.1.1)
      (fun h => hbKyberSec_len_ne32 (by rw [← hkyb_r, ← h]; exact n22LeakKey1_len))
      (by rw [hrk₃]; exact hk_ne.2.2.1)
      (by rw [hdhs₃]; exact hk_ne.2.2.2.1)
      (by rw [hcks₃]; exact hk_ne.2.2.2.2.1)
      (fun c hc => by
        rw [hrecv₃, List.mem_singleton] at hc; subst hc
        rw [hck1₃]; exact hk_ne.2.2.2.2.2)
  have hspqr_len32 : (gamma interp S g stB.spqr).length = 32 := by
    rcases hspqr1 with h | h
    · exact (congrArg List.length h).symm.trans n22LeakKey1_len
    · rw [← clamp_length]
      exact (congrArg List.length h).symm.trans n22LeakKey1_len
  have hlen2_ne := n22LeakSpqr_len_ne32
  obtain ⟨hspqr2, _⟩ :=
    bob_leak_forces_spqr hinv₄ hwf₄ hm₄ hCompat hNe
      (ne_and_ne_clamp_of_len hlen2_ne (by rw [hbobId_r]; exact hk_lens.2.1)).1
      (ne_and_ne_clamp_of_len hlen2_ne (by rw [hspk_r]; exact hk_lens.2.2.1)).1
      (fun h => hbKyberSec_len_ne_spqr (by rw [← hkyb_r, h]))
      (ne_and_ne_clamp_of_len hlen2_ne (by rw [hrk₃]; exact hk_lens.2.2.2.2.2.1))
      (ne_and_ne_clamp_of_len hlen2_ne (by rw [hdhs₃]; exact hk_lens.2.2.2.2.2.2.1))
      (ne_and_ne_clamp_of_len hlen2_ne (by rw [hcks₃]; exact hk_lens.2.2.2.2.2.2.2.1))
      (fun c hc => by
        rw [hrecv₃, List.mem_singleton] at hc; subst hc
        exact ne_and_ne_clamp_of_len hlen2_ne (by rw [hck1₃]; exact hk_lens.2.2.2.2.2.2.2.2))
  rcases hspqr2 with h | h
  · exact hlen2_ne ((congrArg List.length h).trans hspqr_len32)
  · exact hlen2_ne ((congrArg List.length h).trans ((clamp_length _).trans hspqr_len32))

/-- No prefix of `n22Trace` triggers `CollisionAfterExplainedPrefix` under
`CliSetupMatchesRealPinnedSpec` and `RealSpqrSemantics`. -/
theorem not_collisionAfterExplainedPrefix_n22_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec n22Setup (interp, W) r)
    (hSpqr : RealSpqrSemantics S) :
    ¬ CollisionAfterExplainedPrefix interp r S n22Trace := by
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r := fits_spec_eq_hb ▸ hf
  rw [n22Trace_eq]
  unfold n22PrefixEvents n22SuffixEvents
  dsimp only [List.cons_append, List.nil_append]
  apply not_collisionAfterExplainedPrefix_of_from
  refine not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse) ?_
  refine not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev1_23209_real hf_hb.1.2.1 hf_hb.1.2.2 hf_hb.1.1.1 hex) ?_
  refine not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev2_23209_real hf_hb hSpqr hex) ?_
  refine not_collision_step_env ?_
  refine not_collision_step_env ?_
  refine not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse) ?_
  exact not_collision_nil

/-- Pure `(S)` specification half for `natural-22-consume-message-key-off-by-one-chain-update` at
`CliSetupMatchesRealPinnedSpec n22Setup`. -/
theorem spec_half_real_spec :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinnedSpec n22Setup) n22Trace := by
  intro ⟨interp, W⟩ r hf
  refine ⟨hf.1.1.1, fun S hSpqr hdisj => ?_⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_n22_real hf hex
  · exact not_collisionAfterExplainedPrefix_n22_real hf hSpqr hcol

end Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
