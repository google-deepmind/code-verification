/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug10.Witness
public import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.ImplTrace
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompMemoInjGtDraws
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRX0Gamma
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PtDead
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Real-Primitive Spec Half and Direct-ELF `ImplHalf` for `synthetic-pqxdh-kem-ss-omitted`

Upgrades the `PqxdhKemSsOmittedCli` disproof to `SignalSessionSecureLegacy` (`CliSetupMatchesRealPinned`,
`RealSpqrMatch`, and `elfRel`, with zero `compI0` pinning and zero `RealHooksAgreeOnInput`
guards) while keeping `ImplTrace.lean` untouched so prebuilt `Call0..Call2` checkpoints remain
cache-valid:

1. `coinsFresh_real_pqxdhKemSsOmittedCli`: coin freshness under `CliSetupMatchesRealPinned`.
2. `not_explains_prefix2_real`: refutes `Explains interp r S g ss vis (.run pqEv0 :: .run pqEv1 :: tail)`
   under `CliSetupMatchesRealPinned` and `RealSpqrMatch` by evaluating Alice's hybrid PQXDH + SPQR V1 +
   Triple Ratchet Call 1 message ciphertext prefix under real primitives (`KyberEval`, `CryptoEval`,
   and real SPQR epoch-0 chain-key derivation) and comparing against Call 1's recorded classical-only
   mutant stdout.
3. `spec_half_real`: refutes both full-trace `Explains` and `CollisionAfterExplainedPrefix` across
   all three prefix splits of `PqxdhKemSsOmittedCli.trace`.
4. `impl_half_real_of_three_calls_elf`: assembles `(cliCompShapeReal addrs).ImplHalf` directly from
   `ValidPqCall0Files` and three `cliRunElf` executions.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession
  (CliElfAddrs CliHooks PqParty cliRunElf filesOf)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut agree aliceAgreement discontinuity pqxdhIkm pqxdhKdf pqxdhLabel)
open DY.Libsignal.TripleRatchet
  (TRState createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte
   messageVersion spqrA2B trHonestWireMsg trMsgKeys zeroSalt)
open DY.Libsignal.Refinement
  (FieldItem PbValue WireFields canonicalVariation encodeField honestTrItems trFields
   trItemEncode trWireBytes)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds Explains Ghost GhostWF MatchesEventsAt ModelRunWF OpaqueSymbolSemantics
   PreKeyFields ProtocolSetup ProtocolSetupWF RunMatches RunRejected Step StepsStateFaithful
   StepsWF VisEntry aliceVis concretizeAll concretizeKemSS ecKey eventKind
   gamma gamma' kyberKey nextBundleIds node ofByteArray parsePreKeyWire preKeyWire pubBytes
   randTerm received rngEntry runMoves runSteps runTrace secretBytes sentBody setupPublic
   setupRandomsAt setupSecret setupTrace spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliTraces CliTurn CoinsFresh ExternContractsHoldCli FilesBounded HonestBundleDir
   InputsFor NextEventCollides RealPrimsMatch RealSpqrMatch StdinBounded ValidCall aliceUuid
   bobUuid bobPreKeyFiles bundleBlob commonFiles initDirs realCliHooks runEventOf scrub)
open Symbolic.BugInjection
  (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal cliCompShapeSpqr fillFresh)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real bobFiles_real_eq
   cliSetupMatchesRealPinned_of_plausible commonFiles_alice_real_eq compRecordsReal
   compRecordsReal_wf_of_plausible honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn
   realAliceBaseFiles_eq_ssAliceBaseFiles realBobBaseFiles_eq_ssBobBaseFiles
   realBundle_eq_ssBundle realPubKeysMatchTable_hb validRealCall0Files_alice_records_ne_none
   validRealCall0Files_cliFilePath validRealCall0Files_scrub_bounded
   validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
  (bundleBytes call0RngEvents call0RngEvents_drop_33_eq call0RngEvents_take_1_eq
   rngDhsBytes rngEkBytes trace_take_35_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (canonicalPreKey_head_ne_whisper canonicalPreKey_of_check checkCanonicalPreKey
   checkRecvStdinBounded invertsGuarded_of_noInverts mkInp mkTurn scrubList
   scrub_filesOf_eq_filesOf_scrubList ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins
   ssC1Coins ssC2Coins ssCall0 ssCall2 stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0_length init_draws_cliCoins0_eq_hb initiateDrawsOfCoins_cliCoins0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplit
  (encVis_of_coinSplit_send explainsCli_init_send_decomp
   matchedPrefix_ini_send_bundle_legacy_split sendMatches_of_encVis_split)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_readCollisionCliClassical_of_no_recv xlate_inv_with_noBrk)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (setupPublic_2 setupPublic_4 setupPublic_6 setupSecret_0 setupSecret_1 setupSecret_2)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceVis_iniAliceStartTr at?_trSt_iniAliceStartTr_of_noTRState iniAliceOut iniAliceStartState
   iniAliceStartTr netMsgAt_ct_iniAliceStartTr netMsgAt_ek_iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encWire pia_enc_inv)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
  (noTRState_of_movesFrom_invisibleNoEffect noTRState_setupTrace)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.Common443.CompRX0Gamma (aliceVis_rng_coins coinHeads)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (b0Bytes bunBytes bunBytes_eq bunBytes_getElem4_ne rsT rsT_coinHeads_eq rsT_kind rsT_len)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_trWireMsg gamma_agree_dhPk_real gamma_concat gamma_dhPk_real
   gamma_hmac_real gamma_randTerm_nz gamma_symEnc_real hkdfBlock1Fast
   hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (gamma_hkdfBlock1_real gamma_hkdfBlock2_real gamma_hkdfBlock3_real gamma_litByte_eq
   gamma_literalToBytes_eq whisperMessageKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma_spqrChainKey_real spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace
  (ValidPqCall0Files pqC1Out pqC1Pt pqC1Pt_eq_hex pqC2Msg pqC2Out pqCall0 pqCall1 pqCall2
   pqEv0 pqEv1 pqEv1Out pqEv1Out_eq_pqC1Out pqEv2 pqInp0 pqInp1 pqInp2 pqOut0 pqOut1 pqOut2)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
   commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)

/-! ## 1. `CliSetupMatchesRealPinned` and Coin Freshness -/

/-- Re-export of `RealPrimsImplHalf.CliSetupMatchesRealPinned`. -/
abbrev CliSetupMatchesRealPinned :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned

/-- Coin freshness for `PqxdhKemSsOmittedCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real_pqxdhKemSsOmittedCli :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup iw r →
      CoinsFresh r Witnesses.PqxdhKemSsOmittedCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-! ## 2. Prefix-2 `Explains` Refutation Under Real Primitives (`not_explains_prefix2_real`) -/

/-- Canonical fields 1–4 prefix of a v4 `SignalMessage` protobuf body before `honestTrItems`. -/
private def canonicalPrefix4 (rk ct : HwBytes) : HwBytes :=
  0x44#8 ::
    (encodeField 1 0 0 (.bytes (0x05#8 :: rk)) ++
     encodeField 2 0 0 (.varint 0) ++
     encodeField 3 0 0 (.varint 0) ++
     encodeField 4 0 0 (.bytes ct))

private def utf8HwBytes (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map UInt8.toBitVec

private theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

private def pqxdhLabelBytes : HwBytes :=
  utf8HwBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"

private def whisperRatchetBytes : HwBytes :=
  utf8HwBytes "WhisperRatchet"

private def localWhisperMessageKeysBytes : HwBytes :=
  utf8HwBytes "WhisperMessageKeys"

private def discontinuityBytes : HwBytes :=
  ofByteArray ⟨Array.replicate 32 0xFF⟩

private def zeroSaltBytes : HwBytes :=
  ofByteArray ⟨Array.replicate 32 0⟩

private def spqrA2BBytes : HwBytes :=
  ofByteArray ⟨#[0]⟩

private def spqrIdx1Bytes : HwBytes :=
  ofByteArray ⟨#[1, 0, 0, 0]⟩

private def rngEkFast : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexDigit
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkChars

private def rngDhsFast : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexDigit
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsChars

private theorem rngEkBytes_eq_fast : rngEkBytes = rngEkFast := by
  unfold rngEkFast
  rw [Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkBytes_eq_hex,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkStr_eq,
      Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexBytes_ofList]

private theorem rngDhsBytes_eq_fast : rngDhsBytes = rngDhsFast := by
  unfold rngDhsFast
  rw [Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsBytes_eq_hex,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsStr_eq,
      Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexBytes_ofList]

private theorem gamma_kemEncap_snd_row0 {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (hReal : RealPrimsMatch interp)
    {pk e : DY.Bytes}
    (hpk : gamma interp S g pk = compKyberPk)
    (he : gamma interp S g e = compKyberE0) :
    gamma interp S g (DY.PQKem.kemEncap pk e).2 = compKyberSs0 := by
  have hpk_len : compKyberPk.length = 1568 := by decide +kernel
  have he_len : compKyberE0.length = 32 := by decide +kernel
  have hct_len : compKyberCt0.length = 1568 := by decide +kernel
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, he_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.fst compKyberRow0_encaps_decaps.1
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.snd compKyberRow0_encaps_decaps.1
  rw [h1, h2] at henc
  unfold gamma gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)]
  dsimp only [concretizeKemSS]
  have he32 : (gamma interp S g e).length = 32 := he ▸ he_len
  change DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
    (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he32, ↓reduceIte, node]
  change ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568 = _
  rw [hpk, he, henc, Option.getD_some, List.drop_left' hct_len]

private def candPrkMsg (ikABytes : HwBytes) : HwBytes :=
  let w := Witnesses.PqxdhKemSsOmittedCli.setup
  let bobPub := x25519PubBytesFast w.bobId
  let spkPub := x25519PubBytesFast w.spk
  let dh1 := x25519DhBytesFast ikABytes spkPub
  let dh2 := x25519DhBytesFast rngEkFast bobPub
  let dh3 := x25519DhBytesFast rngEkFast spkPub
  let ikm := discontinuityBytes ++ (dh1 ++ (dh2 ++ (dh3 ++ compKyberSs0)))
  let prk0 := hmacSha256Fast zeroSaltBytes ikm
  let rk0 := hkdfBlock1Fast prk0 pqxdhLabelBytes
  let pqr := hkdfBlock3Fast prk0 pqxdhLabelBytes
  let dhRatchet := x25519DhBytesFast rngDhsFast spkPub
  let cks := hkdfBlock2Fast (hmacSha256Fast rk0 dhRatchet) whisperRatchetBytes
  let seed := hmacSha256Fast cks [0x01#8]
  let pqSalt := spqrKeyBytes (spqrChainKeyFast pqr spqrA2BBytes spqrIdx1Bytes)
  hmacSha256Fast pqSalt seed

private def candCipherKey (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock1Fast (candPrkMsg ikABytes) localWhisperMessageKeysBytes

private def candIv (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock3Fast (candPrkMsg ikABytes) localWhisperMessageKeysBytes

/-- Computable real-primitive evaluation of Alice's Call 1 `SignalMessage` fields 1–4 prefix for
identity secret `ikABytes`. -/
private def candPrefix4 (ikABytes : HwBytes) : HwBytes :=
  let rkBytes := x25519PubBytesFast rngDhsFast
  let ctBytes := aesCbcEncryptFast (candCipherKey ikABytes) (candIv ikABytes) pqC1Pt
  canonicalPrefix4 rkBytes ctBytes

private def pqC1InnerMsg : HwBytes :=
  ((parsePreKeyWire pqC1Out).map (·.message)).getD []

private theorem pqC1Out_parse_some :
    ∃ p1 : PreKeyFields, parsePreKeyWire pqC1Out = some p1 ∧ p1.message = pqC1InnerMsg := by
  have h : (parsePreKeyWire pqC1Out).isSome = true := by decide +kernel
  rcases hp : parsePreKeyWire pqC1Out with _ | p1
  · rw [hp] at h; cases h
  · exact ⟨p1, rfl, by simp [pqC1InnerMsg, hp]⟩

private theorem pqC1Out_lt_2pow63 : pqC1Out.length < 2 ^ 63 := by decide +kernel

private theorem pqC1Out_head_ne_whisper :
    pqC1Out.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
  decide +kernel

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]
  exact length_hmacWith_32 _ _ _

private theorem candCipherKey_alice_len :
    (candCipherKey Witnesses.PqxdhKemSsOmittedCli.setup.aliceId).length = 32 :=
  hmacSha256Fast_length _ _

private theorem candCipherKey_bob_len :
    (candCipherKey Witnesses.PqxdhKemSsOmittedCli.setup.bobId).length = 32 :=
  hmacSha256Fast_length _ _

private theorem candIv_alice_ge16 :
    16 ≤ (candIv Witnesses.PqxdhKemSsOmittedCli.setup.aliceId).length := by
  unfold candIv hkdfBlock3Fast
  simp only [forceListBV8_eq]
  rw [hmacSha256Fast_length]
  omega

private theorem candIv_bob_ge16 :
    16 ≤ (candIv Witnesses.PqxdhKemSsOmittedCli.setup.bobId).length := by
  unfold candIv hkdfBlock3Fast
  simp only [forceListBV8_eq]
  rw [hmacSha256Fast_length]
  omega

private theorem pqC1InnerMsg_ne_candPrefix4_alice :
    pqC1InnerMsg.take (candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.aliceId).length ≠
      candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.aliceId := by
  apply of_decide_eq_true; rfl_kernel

private theorem pqC1InnerMsg_ne_candPrefix4_bob :
    pqC1InnerMsg.take (candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.bobId).length ≠
      candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.bobId := by
  apply of_decide_eq_true; rfl_kernel

private theorem w_aliceId_len :
    Witnesses.PqxdhKemSsOmittedCli.setup.aliceId.length = 32 := by decide +kernel

private theorem w_bobId_len :
    Witnesses.PqxdhKemSsOmittedCli.setup.bobId.length = 32 := by decide +kernel

private theorem w_spk_len :
    Witnesses.PqxdhKemSsOmittedCli.setup.spk.length = 32 := by decide +kernel

private theorem w_kyberPk_eq_compKyberPk :
    Witnesses.PqxdhKemSsOmittedCli.setup.kyberPk = compKyberPk := by decide +kernel

private theorem interp0_compKyberE0_eq :
    Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compKyberE0 = compKyberE0 := by
  decide +kernel

private theorem b0Bytes_eq_rngEkBytes : b0Bytes = rngEkBytes := by
  have h1 : (.recv bundleBytes :: call0RngEvents).drop 1 = call0RngEvents := rfl
  have h2 := congrArg (List.drop 1) (init_draws_cliCoins0_eq_hb.trans trace_take_35_eq)
  rw [List.drop_succ_cons, List.drop_zero, initiateDrawsOfCoins_cliCoins0_eq, h1] at h2
  have h3 := congrArg (List.take 1) h2
  rw [call0RngEvents_take_1_eq, List.take_succ_cons, List.take_zero] at h3
  injection h3 with h4
  injection h4

private theorem rsT_drop_32_eq_rngDhsBytes : rsT.drop 32 = [.rng rngDhsBytes] := by
  have h1 : (.recv bundleBytes :: call0RngEvents).drop 1 = call0RngEvents := rfl
  have h2 := congrArg (List.drop 1) (init_draws_cliCoins0_eq_hb.trans trace_take_35_eq)
  rw [List.drop_succ_cons, List.drop_zero, initiateDrawsOfCoins_cliCoins0_eq, h1] at h2
  have h3 := congrArg (List.drop 33) h2
  rw [List.drop_succ_cons, call0RngEvents_drop_33_eq] at h3
  exact h3

private theorem stepsWF_append_left :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | _ :: ss₁, ss₂, _, ⟨hp, hl, hrest⟩ => ⟨hp, hl, stepsWF_append_left ss₁ ss₂ _ hrest⟩

private theorem stepsStateFaithful_append_left {r : ProtocolSetup} {ss₁ ss₂ : List Step}
    (h : StepsStateFaithful r (ss₁ ++ ss₂)) : StepsStateFaithful r ss₁ := by
  intro i j si sj p k b hij hsi hsj hld₁ hok₁ hld₂
  obtain ⟨hi_lt, _⟩ := List.getElem?_eq_some_iff.mp hsi
  obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hsj
  have hsi' : (ss₁ ++ ss₂)[i]? = some si := (List.getElem?_append_left hi_lt).trans hsi
  have hsj' : (ss₁ ++ ss₂)[j]? = some sj := (List.getElem?_append_left hj_lt).trans hsj
  have htake : (ss₁ ++ ss₂).take i = ss₁.take i :=
    List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  exact h i j si sj p k b hij hsi' hsj' hld₁ (by rwa [htake]) hld₂

private theorem pqEv0_not_rej : ¬ RunRejected pqEv0 :=
  fun h => h (Symbolic.BugInjection.hexBytes "") rfl

private theorem pqEv1_not_rej : ¬ RunRejected pqEv1 :=
  fun h => h pqEv1Out rfl

private theorem explains_prefix2_of_tail
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {tail : List CliEvent}
    (hex : Explains interp r S g ss vis (.run pqEv0 :: .run pqEv1 :: tail)) :
    ∃ ss' vis', Explains interp r S g ss' vis' [.run pqEv0, .run pqEv1] := by
  obtain ⟨hgs, hgwf, ⟨hsr, hreach, hwf_ss, hsf_ss⟩, hme⟩ := hex
  cases hme with
  | run0 _ hrej _ => exact False.elim (pqEv0_not_rej hrej)
  | @run1 _ _ pre₀ s₀ ss₁ _ _ v₀ vs₁ hinv₀ hrm₀ hme₁ =>
    cases hme₁ with
    | run0 _ hrej _ => exact False.elim (pqEv1_not_rej hrej)
    | @run1 _ _ pre₁ s₁ ss₂ _ _ v₁ vs₂ hinv₁ hrm₁ _ =>
      let ss' : List Step := pre₀ ++ s₀ :: (pre₁ ++ [s₁])
      let vis' : List VisEntry := v₀ ++ (v₁ ++ [])
      have hss_eq : ss' ++ ss₂ = pre₀ ++ s₀ :: (pre₁ ++ s₁ :: ss₂) := by
        simp [ss', List.append_assoc]
      have hvis_sub : ∀ w ∈ vis', w ∈ v₀ ++ (v₁ ++ vs₂) := by
        intro w hw
        simp only [vis', List.append_nil, List.mem_append] at hw ⊢
        exact hw.imp id Or.inl
      have hgwf' : GhostWF g vis' :=
        ⟨fun v hv => hgwf.1 v (hvis_sub v hv),
         hgwf.2.1,
         fun v hv => hgwf.2.2 v (hvis_sub v hv)⟩
      have hwf_ss' : StepsWF ss' (setupTrace r) :=
        stepsWF_append_left ss' ss₂ (setupTrace r) (by rwa [hss_eq])
      have hsf_ss' : StepsStateFaithful r ss' :=
        stepsStateFaithful_append_left (ss₂ := ss₂) (by rwa [hss_eq])
      have hme' : MatchesEventsAt interp r S g none (setupTrace r) ss'
          [.run pqEv0, .run pqEv1] vis' :=
        MatchesEventsAt.run1 hinv₀ hrm₀
          (MatchesEventsAt.run1 hinv₁ hrm₁ (MatchesEventsAt.nil fun _ h => nomatch h))
      exact ⟨ss', vis', hgs, hgwf', ⟨hsr, hreach, hwf_ss', hsf_ss'⟩, hme'⟩

private theorem trWireBytes_canonical_prefix4 (addr rk ct pq : HwBytes) :
    ∃ rest,
      trWireBytes addr canonicalVariation
        { version := 4, ratchetKey := rk, counter := 0, previousCounter := 0, ciphertext := ct }
        pq =
      canonicalPrefix4 rk ct ++ rest := by
  refine ⟨(honestTrItems addr pq).flatMap
    (trItemEncode addr canonicalVariation
      { version := 4, ratchetKey := rk, counter := 0, previousCounter := 0, ciphertext := ct } pq),
    ?_⟩
  unfold trWireBytes trFields canonicalPrefix4
  simp only [↓reduceIte, List.flatMap_append]
  simp only [canonicalVariation, List.flatMap_cons, List.flatMap_nil, trItemEncode,
    DY.TrWire.FieldItem.encode, DY.Libsignal.Refinement.knownValue?, Option.map_some,
    Option.getD_some, Nat.add_zero, Nat.mul_zero, List.append_nil,
    List.cons_append, List.append_assoc]
  rfl

private theorem gamma_encOut_candPrefix4
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {r : ProtocolSetup} {tr₁ tr₂ : ExecTrace} {ikA : DY.Bytes} {cl : Nat}
    {ikABytes : HwBytes}
    (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrMatch S)
    (hNe : r.alice ≠ r.bob)
    (hikA : gamma interp S g ikA = ikABytes)
    (hikA_len : ikABytes.length = 32)
    (hsec1 : gamma interp S g (randTerm 5 32) = Witnesses.PqxdhKemSsOmittedCli.setup.bobId)
    (hsec2 : gamma interp S g (randTerm 10 32) = Witnesses.PqxdhKemSsOmittedCli.setup.spk)
    (hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk)
    (hek : gamma interp S g (randTerm tr₁.length 32) = rngEkBytes)
    (he0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0)
    (hdhs : gamma interp S g (randTerm (tr₁.length + 2) 32) = rngDhsBytes)
    (hpt : gamma interp S g (randTerm tr₂.length 32) = pqC1Pt)
    (hck_len : (candCipherKey ikABytes).length = 32)
    (hiv_len : 16 ≤ (candIv ikABytes).length) :
    let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    let stA := iniAliceStartState tr₁ r.bob o
    ∃ rest,
      gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) =
        candPrefix4 ikABytes ++ rest := by
  intro o stA
  have hikA_γlen : (gamma interp S g ikA).length = 32 := hikA ▸ hikA_len
  have hsec1_len : (gamma interp S g (randTerm 5 32)).length = 32 := hsec1 ▸ w_bobId_len
  have hsec2_len : (gamma interp S g (randTerm 10 32)).length = 32 := hsec2 ▸ w_spk_len
  have hek_len : (gamma interp S g (randTerm tr₁.length 32)).length = 32 :=
    hek ▸ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkBytes_length
  have hdhs_len : (gamma interp S g (randTerm (tr₁.length + 2) 32)).length = 32 :=
    hdhs ▸ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsBytes_length
  have hdh1 : gamma interp S g (agree (setupPublic r 4) ikA) =
      x25519DhBytesFast ikABytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) := by
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hikA_γlen hsec2_len, hikA, hsec2]
  have hdh2 : gamma interp S g (agree (setupPublic r 2) (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes
        (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.bobId) := by
    rw [setupPublic_2 hNe, gamma_agree_dhPk_real S g hc hReal hek_len hsec1_len, hek, hsec1]
  have hdh3 : gamma interp S g (agree (setupPublic r 4) (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes
        (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) := by
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hek_len hsec2_len, hek, hsec2]
  have hss : gamma interp S g (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2 =
      compKyberSs0 :=
    gamma_kemEncap_snd_row0 S g hReal hpqpk he0
  have hikm : gamma interp S g
      (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        none
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2) =
      discontinuityBytes ++
        (x25519DhBytesFast ikABytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) ++
          (x25519DhBytesFast rngEkBytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.bobId) ++
            (x25519DhBytesFast rngEkBytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) ++
              compKyberSs0))) := by
    unfold pqxdhIkm discontinuity discontinuityBytes
    rw [gamma_concat, gamma_literalToBytes_eq, gamma_concat, hdh1, gamma_concat, hdh2,
      gamma_concat, hdh3, hss]
  have hprk0 : gamma interp S g (hmac zeroSalt (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        none
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2)) =
      hmacSha256Fast zeroSaltBytes
        (discontinuityBytes ++
          (x25519DhBytesFast ikABytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) ++
            (x25519DhBytesFast rngEkBytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.bobId) ++
              (x25519DhBytesFast rngEkBytes (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) ++
                compKyberSs0)))) := by
    rw [gamma_hmac_real S g hReal, hikm]
    have hz : gamma interp S g zeroSalt = zeroSaltBytes := gamma_literalToBytes_eq interp S g _
    rw [hz]
  have hlbl : gamma interp S g pqxdhLabel = pqxdhLabelBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwrat : gamma interp S g (lit "WhisperRatchet") = whisperRatchetBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwmk : gamma interp S g (lit "WhisperMessageKeys") = localWhisperMessageKeysBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hrk0 : gamma interp S g o.keys.rk =
      hkdfBlock1Fast (gamma interp S g (hmac zeroSalt (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        none
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2))) pqxdhLabelBytes := by
    change gamma interp S g (hkdfBlock1 _ pqxdhLabel) = _
    rw [gamma_hkdfBlock1_real S g hReal, hlbl]
    rfl
  have hpqr : gamma interp S g o.keys.pqr =
      hkdfBlock3Fast (gamma interp S g (hmac zeroSalt (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        none
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2))) pqxdhLabelBytes := by
    change gamma interp S g (hkdfBlock3 _ pqxdhLabel) = _
    rw [gamma_hkdfBlock3_real S g hReal, hlbl]
    rfl
  have hdhR : gamma interp S g (agree o.spk (randTerm (tr₁.length + 2) 32)) =
      x25519DhBytesFast rngDhsBytes
        (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk) := by
    change gamma interp S g (agree (setupPublic r 4) (randTerm (tr₁.length + 2) 32)) = _
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hdhs_len hsec2_len, hdhs, hsec2]
  have hcks : gamma interp S g stA.cks =
      hkdfBlock2Fast (hmacSha256Fast (gamma interp S g o.keys.rk)
        (x25519DhBytesFast rngDhsBytes
          (x25519PubBytesFast Witnesses.PqxdhKemSsOmittedCli.setup.spk))) whisperRatchetBytes := by
    change gamma interp S g (hkdfBlock2 (hmac o.keys.rk (agree o.spk (randTerm (tr₁.length + 2) 32)))
      (lit "WhisperRatchet")) = _
    rw [gamma_hkdfBlock2_real S g hReal, gamma_hmac_real S g hReal, hdhR, hwrat]
  have hseed : gamma interp S g (kdfCk stA.cks).2 =
      hmacSha256Fast (gamma interp S g stA.cks) [0x01#8] := by
    change gamma interp S g (hmac stA.cks (litByte 0x01)) = _
    rw [gamma_hmac_real S g hReal, gamma_litByte_eq]; rfl
  have hsalt_eq : encSalt tr₂ stA cl (tr₂.length + 2) =
      DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    rw [encSalt_self]
    change (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr spqrA2B) _).2.1 = _
    simp [DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.BytesView.view_pack]
  have ha2b : gamma interp S g spqrA2B = spqrA2BBytes :=
    gamma_literalToBytes_eq interp S g _
  have hidx1 : gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 1) = spqrIdx1Bytes :=
    gamma_literalToBytes_eq interp S g _
  have hsalt : gamma interp S g (encSalt tr₂ stA cl (tr₂.length + 2)) =
      spqrKeyBytes (spqrChainKeyFast (gamma interp S g o.keys.pqr) spqrA2BBytes spqrIdx1Bytes) := by
    rw [hsalt_eq, gamma_spqrChainKey_real interp g hSpqr, ha2b, hidx1]
  have hprkMsg : gamma interp S g (hmac (encSalt tr₂ stA cl (tr₂.length + 2)) (kdfCk stA.cks).2) =
      candPrkMsg ikABytes := by
    rw [gamma_hmac_real S g hReal, hsalt, hseed, hcks, hrk0, hpqr, hprk0,
      rngEkBytes_eq_fast, rngDhsBytes_eq_fast]
    rfl
  let keys := trMsgKeys (encSalt tr₂ stA cl (tr₂.length + 2)) (kdfCk stA.cks).2
  have hck : gamma interp S g keys.cipherKey = candCipherKey ikABytes := by
    change gamma interp S g (hkdfBlock1 _ (lit "WhisperMessageKeys")) = _
    rw [gamma_hkdfBlock1_real S g hReal, hprkMsg, hwmk]
    rfl
  have hiv : gamma interp S g keys.iv = candIv ikABytes := by
    change gamma interp S g (hkdfBlock3 _ (lit "WhisperMessageKeys")) = _
    rw [gamma_hkdfBlock3_real S g hReal, hprkMsg, hwmk]
    rfl
  have hct_enc : gamma interp S g (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₂.length 32)) =
      aesCbcEncryptFast (candCipherKey ikABytes) (candIv ikABytes) pqC1Pt := by
    rw [gamma_symEnc_real S g hReal (hck ▸ hck_len) (hiv ▸ hiv_len), hck, hiv, hpt]
  have hrk_pub : gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) =
      x25519PubBytesFast rngDhsFast := by
    change gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) = _
    rw [gamma_dhPk_real S g hReal hdhs_len, hdhs, rngDhsBytes_eq_fast]
  let wireT := encWire tr₂ stA cl (tr₂.length + 2)
  have hwire : ∃ restW, gamma interp S g wireT = candPrefix4 ikABytes ++ restW := by
    unfold wireT encWire trHonestWireMsg
    dsimp only
    unfold gamma
    rw [gamma'_trWireMsg]
    dsimp only [node]
    change ∃ restW,
      trWireBytes _ canonicalVariation
        { version := 4,
          ratchetKey := gamma interp S g (DY.DiffieHellman.dhPk stA.dhs),
          counter := 0,
          previousCounter := 0,
          ciphertext := gamma interp S g
            (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₂.length 32)) } _ =
      candPrefix4 ikABytes ++ restW
    rw [hrk_pub, hct_enc]
    exact trWireBytes_canonical_prefix4 _ _ _ _
  obtain ⟨restW, hwire_eq⟩ := hwire
  refine ⟨restW ++ gamma interp S g (encMac tr₂ stA cl (tr₂.length + 2)), ?_⟩
  unfold encOut
  rw [gamma_concat, hwire_eq, List.append_assoc]

private theorem setup_secret_gamma
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hwf : ProtocolSetupWF r)
    (hgs : DY.Libsignal.Composed.Refinement.GhostAndSemMatchSetup interp r S g) :
    gamma interp S g (randTerm 0 32) = secretBytes r 0 ∧
    gamma interp S g (randTerm 5 32) = secretBytes r 1 ∧
    gamma interp S g (randTerm 10 32) = secretBytes r 2 := by
  have hrat := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1
  have h0 : g.σ 0 32 = r.fresh 0 32 := hgs.1 (0, 32) (by rw [hrat]; simp)
  have h5 : g.σ 5 32 = r.fresh 5 32 := hgs.1 (5, 32) (by rw [hrat]; simp)
  have h10 : g.σ 10 32 = r.fresh 10 32 := hgs.1 (10, 32) (by rw [hrat]; simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [gamma_randTerm_nz interp S g (by decide), h0, secretBytes, hrat]; cases r.withOpk <;> rfl
  · rw [gamma_randTerm_nz interp S g (by decide), h5, secretBytes, hrat]; cases r.withOpk <;> rfl
  · rw [gamma_randTerm_nz interp S g (by decide), h10, secretBytes, hrat]; cases r.withOpk <;> rfl

section Ev0InitEq
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem pqEv0_eq_evInit : pqEv0 = evInit := by
  unfold pqEv0 Witnesses.PqxdhKemSsOmittedCli.trace evInit
    Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

private theorem callsOf_evInit_pqEv1 :
    callsOf [.run evInit, .run pqEv1] = [("alice", true), ("alice", true)] :=
  rfl

private theorem flatEvents_evInit_pqEv1 :
    flatEvents [.run evInit, .run pqEv1] =
      [MachineEvent.recv bunBytes,
       MachineEvent.rng Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0,
       MachineEvent.pt pqC1Pt, MachineEvent.rng pqEv1.coins, MachineEvent.send pqC1Out] := by
  have hpt_in : pqEv1.input = pqC1Pt := pqC1Pt_eq_hex.symm
  have hexit1 : pqEv1.exit = some (0, pqEv1Out) := rfl
  have hcmd1 : pqEv1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
  unfold flatEvents Symbolic.Proofs.Swarm.UA.Defs.flatEvent Symbolic.Proofs.Swarm.UA.Defs.failedSend
    Symbolic.Proofs.Swarm.UA.Defs.runOk Symbolic.Proofs.Swarm.UA.Defs.flatEntry
    Symbolic.Proofs.Swarm.UA.Defs.flatExit evInit
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [hexit1, hcmd1, hpt_in, pqEv1Out_eq_pqC1Out]
  rfl

end Ev0InitEq

theorem not_explains_prefix2_real
    {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {tail : List CliEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis (.run pqEv0 :: .run pqEv1 :: tail)) :
    False := by
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  obtain ⟨hwf, _hopk, _hregA, _hregB, _hspkId, _hkpkId,
    hsec0_eq, hsec1_eq, hsec2_eq, _hspkSig, hkyberPk_eq, _hkyberPkSig, _hkyberSec, _⟩ := hfit.1.1
  obtain ⟨ss', vis', hex2⟩ := explains_prefix2_of_tail hex
  have hgs := hex2.1
  obtain ⟨hγ0, hγ5, hγ10⟩ := setup_secret_gamma hwf hgs
  rw [hsec0_eq] at hγ0
  rw [hsec1_eq] at hγ5
  rw [hsec2_eq] at hγ10
  have hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk := by
    have hp := hgs.2.1 (setupPublic r 6) (by simp [ProtocolSetup.pqpkPubTerm])
    exact hp.trans (hkyberPk_eq.trans w_kyberPk_eq_compKyberPk)
  rw [pqEv0_eq_evInit] at hex2
  have hbf : Symbolic.Proofs.Swarm.UA.ClassicalBridge.BreakFree [.run evInit, .run pqEv1] :=
    breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
  have hex_cl := explainsClassical_of hex2 hbf
  have hnrc := not_readCollisionCliClassical_of_no_recv
    (interp := interp) (r := r) (S := S) (g := g) (ss := ss')
    (evs := [.run evInit, .run pqEv1]) (by
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
      rcases hev' with h1 | h2
      · injection h1 with h1'; subst h1'; cases hcmd'
      · injection h2 with h2'; subst h2'; cases hcmd')
  have hsched : SchedFits (callsOf [.run evInit, .run pqEv1]) ["alice", "alice"]
      (fun _ => true) := by
    rw [callsOf_evInit_pqEv1]
    refine ⟨by decide, fun k p b hget => ?_⟩
    rcases k with _ | _ | k <;> simp at hget <;> obtain ⟨rfl, rfl⟩ := hget <;> rfl
  obtain ⟨τ, ms, hex_cli, _, hnb, _, _, _, _⟩ := xlate_inv_with_noBrk hwf hsched hex_cl hnrc
  rw [flatEvents_evInit_pqEv1] at hex_cli
  obtain ⟨blk₂, hτ, hcs₂, hex_moves⟩ :=
    explainsCli_init_send_decomp (rfl : (fun _ : Nat => true) 0 = true) cliCoins0_length hex_cli
  rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      ((.recv bunBytes :: .rng b0Bytes :: rsT) ++ blk₂) :=
    hτ ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex_moves.1
  have hrs_len : (MachineEvent.rng b0Bytes :: rsT).length = 34 := by
    simp [rsT_len]
  obtain ⟨pre, a, idS, hb, shown, mid, me, sIdx, cl, pq, wr, post, ikA, _spkSig, _pqpkSig,
    hms, hrest⟩ :=
    matchedPrefix_ini_send_bundle_legacy_split hwf.1 hnb hcs₂ hmp' hrs_len rsT_kind
      bunBytes_getElem4_ne pqC1Out_head_ne_whisper
  dsimp only at hrest
  obtain ⟨hpre, hmid, hpost, _hshown, _hopk, _hbun0, hdisj, _hspk, _hspkSig, _hpqpk, _hpqpkSig,
    _hcore, hm₀, hls, hvis₀, hvis₁⟩ := hrest
  rcases wr with ⟨e, c'⟩
  have hown := hmp'.2.1.2.2.2.2.1
  let tr₁ := (runMoves pre (setupTrace r)).1
  let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let m₀ := DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := iniAliceStartState tr₁ r.bob o
  have hntr := noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre
  have hek₁ : Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt o.ek (tr₁.length + 3) (m₀.next tr₁) := by
    rw [hm₀]; exact netMsgAt_ek_iniAliceStartTr _ _ _ _
  have hct₁ : Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt o.ct (tr₁.length + 4) (m₀.next tr₁) := by
    rw [hm₀]; exact netMsgAt_ct_iniAliceStartTr _ _ _ _
  have hst₁ : ∀ j : Nat,
      ((m₀.next tr₁).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      if j = tr₁.length + 8 then
        some (Symbolic.Swarm.COMPOSED.CompTrace.TRStE a stA)
      else none := by
    rw [hm₀]; exact at?_trSt_iniAliceStartTr_of_noTRState hntr _ _ _
  obtain ⟨_hE1, rfl, rfl, rfl, _hns, hnext, hlastSent, _⟩ :=
    pia_enc_inv (stA := stA) hms hpre hmid hpost hown hek₁ hct₁ hst₁ hls
  have hvis₀' : List.Forall₂ (DY.Libsignal.Composed.Refinement.EventMatchesEntry
      interp r S g) (.recv bunBytes :: .rng b0Bytes :: rsT)
      (aliceVis tr₁ (iniAliceStartTr tr₁ me r.bob o) hb) := by
    rw [hm₀] at hvis₀; exact hvis₀
  obtain ⟨hek_singleton, he0_heads⟩ := aliceVis_rng_coins hvis₀'
  have hek_γ : gamma interp S g (randTerm tr₁.length 32) = rngEkBytes :=
    (List.cons.inj hek_singleton).1.trans b0Bytes_eq_rngEkBytes
  have he0_γ : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 :=
    he0_heads.trans (rsT_coinHeads_eq.trans interp0_compKyberE0_eq)
  have hdhs_drop := List.forall₂_drop 34 hvis₀'
  have hdhs_lhs : (MachineEvent.recv bunBytes :: MachineEvent.rng b0Bytes :: rsT).drop 34 =
      [.rng rngDhsBytes] := by
    change rsT.drop 32 = _; exact rsT_drop_32_eq_rngDhsBytes
  have hdhs_rhs : (aliceVis tr₁ (iniAliceStartTr tr₁ me r.bob o) hb).drop 34 =
      [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }] := by
    rw [aliceVis_iniAliceStartTr]; simp [DY.Libsignal.Composed.Refinement.kyberCoinEntries]
  rw [hdhs_lhs, hdhs_rhs] at hdhs_drop
  cases hdhs_drop with
  | cons hdhs_em _ =>
    have hdhs_γ : gamma interp S g (randTerm (tr₁.length + 2) 32) = rngDhsBytes :=
      (List.cons.inj hdhs_em.2).1
    have hpt_match := (encVis_of_coinSplit_send hcs₂ (hnext ▸ hvis₁)).1
    have hpt_γ : gamma interp S g (randTerm tr₂.length 32) = pqC1Pt :=
      (List.cons.inj hpt_match.2).1
    have hsm := sendMatches_of_encVis_split hcs₂ hlastSent hvis₁
    have hrec_len : (received tr₂ [e, c']).length ≤ 2 := by
      simpa [received] using List.length_filterMap_le (fun i => tr₂.getMessageSentAt i) [e, c']
    have hout_msg : pqC1InnerMsg = gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) := by
      obtain ⟨ids, hsm'⟩ := hsm
      rcases hts : received tr₂ [e, c'] with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩ <;> rw [hts] at hsm' hrec_len
      · cases hsm'
      · cases hsm'
      · obtain ⟨preKeyId, spkId, kpkId, _, hb_wire⟩ := hsm'
        obtain ⟨p1, hp1, hp1_msg⟩ := pqC1Out_parse_some
        have hinv := parsePreKeyWire_preKeyWire_inv hb_wire pqC1Out_lt_2pow63 hp1
        exact hp1_msg.symm.trans hinv.2.2.2
      · simp at hrec_len
    rcases hdisj with ⟨_, _, hikA_eq⟩ | ⟨_, _, hikA_eq⟩
    · have hikA_γ : gamma interp S g ikA = Witnesses.PqxdhKemSsOmittedCli.setup.aliceId := by
        rw [hikA_eq, setupSecret_0 hwf.1, hγ0]
      obtain ⟨rest, henc_eq⟩ := gamma_encOut_candPrefix4 hc hReal hSpqr hwf.1 hikA_γ w_aliceId_len
        hγ5 hγ10 hpqpk hek_γ he0_γ hdhs_γ hpt_γ candCipherKey_alice_len candIv_alice_ge16
      have hmsg_eq : pqC1InnerMsg =
          candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.aliceId ++ rest :=
        hout_msg.trans henc_eq
      have htake : pqC1InnerMsg.take
          (candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.aliceId).length =
          candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.aliceId := by
        rw [hmsg_eq, List.take_left]
      exact pqC1InnerMsg_ne_candPrefix4_alice htake
    · have hikA_γ : gamma interp S g ikA = Witnesses.PqxdhKemSsOmittedCli.setup.bobId := by
        rw [hikA_eq, setupSecret_1 hwf.1, hγ5]
      obtain ⟨rest, henc_eq⟩ := gamma_encOut_candPrefix4 hc hReal hSpqr hwf.1 hikA_γ w_bobId_len
        hγ5 hγ10 hpqpk hek_γ he0_γ hdhs_γ hpt_γ candCipherKey_bob_len candIv_bob_ge16
      have hmsg_eq : pqC1InnerMsg =
          candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.bobId ++ rest :=
        hout_msg.trans henc_eq
      have htake : pqC1InnerMsg.take
          (candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.bobId).length =
          candPrefix4 Witnesses.PqxdhKemSsOmittedCli.setup.bobId := by
        rw [hmsg_eq, List.take_left]
      exact pqC1InnerMsg_ne_candPrefix4_bob htake

/-! ## 3. Real-Primitive Spec Half (`spec_half_real`) -/

private theorem trace_eq_three :
    Witnesses.PqxdhKemSsOmittedCli.trace = [.run pqEv0, .run pqEv1, .run pqEv2] :=
  rfl

private theorem pqEv1_input_lt32 : pqEv1.input.length < 32 := by
  have h : pqEv1.input = pqC1Pt := pqC1Pt_eq_hex.symm
  rw [h]
  decide +kernel

/-- Real-primitive spec-half disproof (`cliCompShapeSpqr.SpecHalf`) on `PqxdhKemSsOmittedCli.trace`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup)
      Witnesses.PqxdhKemSsOmittedCli.trace := by
  intro ⟨interp, W⟩ r hfit
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  refine ⟨hwf, fun S hSpqr hor => ?_⟩
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · rw [trace_eq_three] at hex
    exact not_explains_prefix2_real hfit hSpqr hex
  · have hsp := trace_eq_three.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      have hcmd0 : pqEv0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
      unfold NextEventCollides at hcol
      rw [hcmd0] at hcol
      exact hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      have hcmd1 : pqEv1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
      exact not_collisionAfterExplainedPrefix_init_send_lt32_real hfit.1.2.1 hfit.1.2.2 hwf
        pqEv0_eq_evInit hcmd1 pqEv1_input_lt32
        ⟨[.run pqEv0], pqEv1, [], g, ss, vis, rfl, hex, hcol⟩
    · rcases rest with _ | ⟨x2, rest'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, _⟩
        exact not_explains_prefix2_real hfit hSpqr hex
      · have hlen := congrArg List.length hsp
        simp at hlen

/-! ## 4. Direct-ELF Real-Primitive `ImplHalf` (`impl_half_real_of_three_calls_elf`) -/

private theorem validRealCall0Files_of_validPqCall0Files
    {st₀ : PqParty} {files0 : List (String × HwBytes)}
    (h : ValidPqCall0Files st₀ files0 = true) :
    ValidRealCall0Files files0 = true := by
  unfold ValidPqCall0Files at h
  unfold ValidRealCall0Files
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem pqInp0_eq_mkInp :
    pqInp0 = mkInp pqCall0 (ssAliceBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup) := by
  simp [pqInp0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssInp0,
    mkInp, pqCall0, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem pqInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    pqInp1 files0 = mkInp pqCall1 (scrubList files0) := by
  simp [pqInp1, mkInp, pqCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem pqInp2_eq_mkInp :
    pqInp2 = mkInp pqCall2 (ssBobBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup) := by
  simp [pqInp2, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssInp2,
    mkInp, pqCall2, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem pqBundle_blob_eq :
    bundleBlob (ssBundle Witnesses.PqxdhKemSsOmittedCli.setup) = bundleFast :=
  Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.hbBundle_blob_eq

private theorem realPubKeysMatchTable_pq :
    RealPubKeysMatchTable Witnesses.PqxdhKemSsOmittedCli.setup :=
  realPubKeysMatchTable_hb

private theorem pqPqRatchet_ok :
    (match sentBody pqC1Out, parsePreKeyWire pqC2Msg with
     | some b0, some q =>
       match CryptoGames.LibsignalSession.SignalMessage.tryFrom
               CryptoVerification.LibsignalProtoCodec.protoSignalCodec b0,
             CryptoGames.LibsignalSession.SignalMessage.tryFrom
               CryptoVerification.LibsignalProtoCodec.protoSignalCodec q.message with
       | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
       | _, _ => false
     | _, _ => false) = true := by
  decide +kernel

private theorem pq_pqFromHonest :
    ∀ q, parsePreKeyWire pqC2Msg = some q →
      DY.Libsignal.Composed.Refinement.PqFromHonest (sentBody pqC1Out).toList q.message := by
  intro q hq
  have hok := pqPqRatchet_ok
  rw [hq] at hok
  cases hsb : sentBody pqC1Out with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok; dsimp only at hok
    cases hm0 : CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : CryptoGames.LibsignalSession.SignalMessage.tryFrom
          CryptoVerification.LibsignalProtoCodec.protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm
        rw [hm1] at hm; injection hm with hm_eq; subst hm_eq
        exact ⟨b0, List.mem_singleton_self b0, m0, hm0, hpq⟩

private theorem pq_ev1_eq :
    runEventOf pqCall1 (some (0, pqC1Out)) = pqEv1 := by
  unfold runEventOf DY.Libsignal.Composed.Refinement.Cli.runInput pqCall1
  dsimp only
  rw [pqC1Pt_eq_hex, ← pqEv1Out_eq_pqC1Out]
  rfl

private theorem pq_ev2_eq :
    runEventOf pqCall2 (some (0, pqC2Out)) = pqEv2 := by
  unfold runEventOf DY.Libsignal.Composed.Refinement.Cli.runInput pqCall2 ssCall2 pqC2Msg pqC2Out
  dsimp only
  rw [pqC1Pt_eq_hex, ← pqEv1Out_eq_pqC1Out]
  rfl

/-- Direct-ELF real-primitive `ImplHalf` for `PqxdhKemSsOmittedCli` from three concrete CLI runs
with zero `RealHooksAgreeOnInput` obligations. -/
theorem impl_half_real_of_three_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (st₀ : PqParty)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidPqCall0Files st₀ files0 = true)
    (hRun0 : cliRunElf H addrs pqInp0 = some (pqOut0 files0))
    (hRun1 : cliRunElf H addrs (pqInp1 files0) = some (pqOut1 files1))
    (hRun2 : cliRunElf H addrs pqInp2 = some (pqOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup)
      H Witnesses.PqxdhKemSsOmittedCli.trace := by
  let w := Witnesses.PqxdhKemSsOmittedCli.setup
  have hPlaus : w.Plausible := by decide +kernel
  have hPub : RealPubKeysMatchTable w := realPubKeysMatchTable_pq
  have hv0 : ValidRealCall0Files files0 = true := validRealCall0Files_of_validPqCall0Files hValid0
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp w
  have hFits : CliSetupMatchesRealPinned w (interp, realCliHooks) r :=
    cliSetupMatchesRealPinned_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · have hHonBun : HonestBundleDir interp r (ssBundle w) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles w :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles w :=
      (bobFiles_real_eq hPlaus hReal rfl rfl rfl).trans (realBobBaseFiles_eq_ssBobBaseFiles hPub)
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      exact (List.mem_append.mp hx).elim
        (commonFiles_bob_cliFilePath hwf.1 x)
        (bobPreKeyFiles_cliFilePath rfl rfl rfl x)
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← hBobEq]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        exact (List.mem_append.mp hx).elim
          (commonFiles_bob_cliFilePath hwf.1 x)
          (bobPreKeyFiles_cliFilePath rfl rfl rfl x)
      · intro x hx
        exact (List.mem_append.mp hx).elim
          (commonFiles_bob_bounded hc.1 hwf x)
          (bobPreKeyFiles_bounded hc.1 hwf rfl x)
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [trace_eq_three, initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
    have hVal0 : ValidCall interp r t0 pqCall0 := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, pqCall0, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor pqCall0 (t0.dirs "alice") pqInp0 := by
      rw [pqInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths pqCall0 (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
            dsimp only [pqCall0, ssCall0]; omega)
    have hEv0 : runEventOf pqCall0 (some (0, [])) = pqEv0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      unfold runEventOf DY.Libsignal.Composed.Refinement.Cli.runInput pqCall0 ssCall0
      rw [pqEv0_eq_evInit]
      unfold evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, pqBundle_blob_eq, ← hbunEq,
        Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after r pqCall0 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hv0)]
      rfl
    have hVal1 : ValidCall interp r t1 pqCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : pqC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, pqCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen, validRealCall0Files_scrub_bounded hv0, (fun h => nomatch h),
        Or.inl rfl, rfl, rfl, by decide,
        validRealCall0Files_alice_records_ne_none hv0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor pqCall1 (t1.dirs "alice") (pqInp1 files0) := by
      rw [pqInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths pqCall1 (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hv0)
        (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hv0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles w))
      (sentBody pqC1Out).toList false
    have hAfter1 : t1.after r pqCall1 0 pqC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn_real rfl rfl
    have hCanon : checkCanonicalPreKey pqC2Msg = true := by decide +kernel
    have hStdin2 : checkRecvStdinBounded pqC2Msg = true := by decide +kernel
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 pqCall2 := by
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      have hHeadNe := canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon)
      dsimp only [ValidCall, BobCallAllowed, pqCall2, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, pq_pqFromHonest⟩⟩
    have hInp2 : InputsFor pqCall2 (t2.dirs "bob") pqInp2 := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [pqInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths pqCall2 (ssBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← hEv0, ← pq_ev1_eq, ← pq_ev2_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    exact CliTraces.done _
  · rw [trace_eq_three]
    exact invertsGuarded_of_noInverts rfl

end Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof
