/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompPrefixInvBundle
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRX0Gamma
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.UA.ClassicalBridge
import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Real-Primitive Refutation of Full 2-Call `Explains` for `natural-31-pqxdh-otpk-identity-key-dh-cli`

Proves `not_explains_n31_real` under `CliSetupMatchesRealPinned n31Setup` and `RealSpqrMatch`:
in any symbolic execution explaining `[.run n31Ev0, .run n31Ev1]`, `aliceStart` parses Bob's
one-time EC pre-key bundle (`hasOpkByte = 1`, `opkPub = ecKey (x25519PubBytesFast n31Setup.opk)`)
and computes `dh4 = agree opk ek` with Alice's ephemeral secret `ek` (`rngEkFast`), whereas the
mutant computes `DH(IK_A, OTPK_B)`, causing `candMatchesInnerMsgOpk` to evaluate to `false` on
`n31C1Out` for both `n31Setup.aliceId` and `n31Setup.bobId`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.NoFullExplainsReal

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent)
open DY.Libsignal.PQXDH
  (agree discontinuity ecKeyType encodeEC pqxdhIkm pqxdhLabel serializedIk)
open DY.Libsignal.TripleRatchet
  (hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte spqrA2B trHonestWireMsg trMsgKeys
   zeroSalt)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement
  (canonicalVariation encodeField honestTrItems trFields trItemEncode trWireBytes)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MovesAnchored OpaqueSymbolSemantics PreKeyBundleLayoutMatches PreKeyFields
   ProtocolSetup ProtocolSetupWF Step VisEntry aliceVis concretizeAll concretizeKemSS ecKey
   gamma gamma' node ofByteArray parsePreKeyWire randTerm received rngEntry runMoves
   secretBytes setupPublic setupSecret setupTrace spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
  (bundleBytes call0RngEvents call0RngEvents_drop_33_eq call0RngEvents_take_1_eq
   rngDhsBytes rngEkBytes trace_take_35_eq)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplit
  (encVis_of_coinSplit_send explainsCli_init_send_decomp
   matchedPrefix_ini_send_struct_split sendMatches_of_encVis_split)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0 cliCoins0_length init_draws_cliCoins0_eq_hb initiateDrawsOfCoins_cliCoins0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_readCollisionCliClassical_of_no_recv xlate_inv_with_noBrk)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (setupPublic_2 setupPublic_4 setupSecret_0 setupSecret_1)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceStart_inv_of_isAliceDone aliceVis_iniAliceStartTr at?_trSt_iniAliceStartTr_of_noTRState
   getMessageSentAt_of_netMsgAt iniAliceOut iniAliceStartState iniAliceStartTr
   netMsgAt_ct_iniAliceStartTr netMsgAt_ek_iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
  (ecKey_inj eventLoggedAt_of_movesFrom_invisibleNoEffect pqxdhStoredAt_of_movesFrom_invisible
   setupTrace_eventLoggedAt_identityRegistered setupTrace_pqxdhStoredAt_identity)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encWire pia_enc_inv)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
  (matchedPrefix6_prefix_reachable noTRState_of_movesFrom_invisibleNoEffect noTRState_setupTrace
   runMoves_append_fst)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.Common443.CompRX0Gamma (aliceVis_rng_coins)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (b0Bytes rsT rsT_coinHeads_eq rsT_kind rsT_len)
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy (setupTrace_eventLoggedAt_cases)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_trWireMsg gamma_agree_dhPk_real gamma_concat gamma_dhPk_real
   gamma_hmac_real gamma_randTerm_nz gamma_symEnc_real hkdfBlock1Fast hkdfBlock2Fast
   hkdfBlock3Fast hmacSha256Fast interp_x25519Dh_real x25519DhBytesFast x25519PubBytesFast
   x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (computeTrMacFast gamma_computeMac_trMsgKeys_real gamma_hkdfBlock1_real gamma_hkdfBlock2_real
   gamma_hkdfBlock3_real gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma_spqrChainKey_real spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
  (n31BundleFast n31C0CoinsFast n31C1CoinsFast n31C1Out n31C1PtFast n31Ev0 n31Ev1
   n31Setup n31Trace n31Trace_eq)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)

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

/-- Computable real-primitive PQXDH `prk` with `dh4 = DH(EK_A, OTPK_B)` (`withOpk = true`). -/
private def candPrk0Opk (ikABytes : HwBytes) : HwBytes :=
  let bobPub := x25519PubBytesFast n31Setup.bobId
  let spkPub := x25519PubBytesFast n31Setup.spk
  let opkPub := x25519PubBytesFast n31Setup.opk
  let dh1 := x25519DhBytesFast ikABytes spkPub
  let dh2 := x25519DhBytesFast rngEkFast bobPub
  let dh3 := x25519DhBytesFast rngEkFast spkPub
  let dh4 := x25519DhBytesFast rngEkFast opkPub
  let ikm := discontinuityBytes ++ (dh1 ++ (dh2 ++ (dh3 ++ (dh4 ++ compKyberSs0))))
  hmacSha256Fast zeroSaltBytes ikm

private def candSeedOpk (ikABytes : HwBytes) : HwBytes :=
  let spkPub := x25519PubBytesFast n31Setup.spk
  let rk0 := hkdfBlock1Fast (candPrk0Opk ikABytes) pqxdhLabelBytes
  let dhRatchet := x25519DhBytesFast rngDhsFast spkPub
  let cks := hkdfBlock2Fast (hmacSha256Fast rk0 dhRatchet) whisperRatchetBytes
  hmacSha256Fast cks [0x01#8]

private def candSaltOpk (ikABytes : HwBytes) : HwBytes :=
  let pqr := hkdfBlock3Fast (candPrk0Opk ikABytes) pqxdhLabelBytes
  spqrKeyBytes (spqrChainKeyFast pqr spqrA2BBytes spqrIdx1Bytes)

private def candPrkMsgOpk (ikABytes : HwBytes) : HwBytes :=
  hmacSha256Fast (candSaltOpk ikABytes) (candSeedOpk ikABytes)

private def candCipherKeyOpk (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock1Fast (candPrkMsgOpk ikABytes) localWhisperMessageKeysBytes

private def candIvOpk (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock3Fast (candPrkMsgOpk ikABytes) localWhisperMessageKeysBytes

private def candPrefix4Opk (ikABytes : HwBytes) : HwBytes :=
  let rkBytes := x25519PubBytesFast rngDhsFast
  let ctBytes := aesCbcEncryptFast (candCipherKeyOpk ikABytes) (candIvOpk ikABytes) n31C1PtFast
  canonicalPrefix4 rkBytes ctBytes

private def candMatchesInnerMsgOpk (ikABytes innerMsg : HwBytes) : Bool :=
  (innerMsg.take (candPrefix4Opk ikABytes).length == candPrefix4Opk ikABytes) &&
  (innerMsg.drop (innerMsg.length - 8) ==
    computeTrMacFast (candSaltOpk ikABytes) (candSeedOpk ikABytes)
      (0x05#8 :: x25519PubBytesFast ikABytes)
      (0x05#8 :: x25519PubBytesFast n31Setup.bobId)
      (innerMsg.take (innerMsg.length - 8)))

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]
  exact length_hmacWith_32 _ _ _

private theorem computeTrMacFast_length (salt seed senderIk receiverIk wire : HwBytes) :
    (computeTrMacFast salt seed senderIk receiverIk wire).length = 8 := by
  unfold computeTrMacFast
  simp only [forceListBV8_eq]
  rw [List.length_take, hmacSha256Fast_length]
  decide

private theorem candCipherKeyOpk_len (ikABytes : HwBytes) :
    (candCipherKeyOpk ikABytes).length = 32 :=
  hmacSha256Fast_length _ _

private theorem candIvOpk_ge16 (ikABytes : HwBytes) :
    16 ≤ (candIvOpk ikABytes).length := by
  unfold candIvOpk hkdfBlock3Fast
  simp only [forceListBV8_eq]
  rw [hmacSha256Fast_length]
  omega

private theorem n31_aliceId_len : n31Setup.aliceId.length = 32 := by decide +kernel
private theorem n31_bobId_len : n31Setup.bobId.length = 32 := by decide +kernel
private theorem n31_spk_len : n31Setup.spk.length = 32 := by decide +kernel

private theorem n31_kyberPk_eq_compKyberPk : n31Setup.kyberPk = compKyberPk := by
  decide +kernel

private theorem interp0_compKyberE0_eq :
    Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compKyberE0 = compKyberE0 := by
  decide +kernel

private theorem n31C0CoinsFast_eq_cliCoins0 : n31C0CoinsFast = cliCoins0 := by
  decide +kernel

private theorem n31Bundle_hasOpkByte :
    DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte n31BundleFast = some 1#8 := by
  decide +kernel

private theorem n31Bundle_opkPub_eq :
    DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub n31BundleFast =
      ecKey (x25519PubBytesFast n31Setup.opk) := by
  decide +kernel

private theorem n31C1Out_head_ne : n31C1Out.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem n31C1Out_lt : n31C1Out.length < 2 ^ 63 := by
  decide +kernel

private theorem n31C1Out_parse_isSome : (parsePreKeyWire n31C1Out).isSome = true := by
  decide +kernel

private theorem candMatches_n31_alice_false :
    candMatchesInnerMsgOpk n31Setup.aliceId
      (((parsePreKeyWire n31C1Out).map (·.message)).getD []) = false := by
  decide +kernel

private theorem candMatches_n31_bob_false :
    candMatchesInnerMsgOpk n31Setup.bobId
      (((parsePreKeyWire n31C1Out).map (·.message)).getD []) = false := by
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

private theorem gamma_serializedIk_eq {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (pk : DY.Bytes) :
    gamma interp S g (serializedIk pk) = 0x05#8 :: gamma interp S g pk := by
  unfold serializedIk encodeEC ecKeyType
  rw [gamma_concat, gamma_litByte_eq]
  rfl

private theorem gamma_encOut_candMatchesOpk
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {r : ProtocolSetup} {tr₁ tr₂ : ExecTrace} {ikA u : DY.Bytes} {cl : Nat}
    {ikABytes : HwBytes}
    (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrMatch S)
    (hNe : r.alice ≠ r.bob)
    (hikA : gamma interp S g ikA = ikABytes)
    (hikA_len : ikABytes.length = 32)
    (hsec1 : gamma interp S g (randTerm 5 32) = n31Setup.bobId)
    (hsec2 : gamma interp S g (randTerm 10 32) = n31Setup.spk)
    (hopk : gamma interp S g u = x25519PubBytesFast n31Setup.opk)
    (hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk)
    (hek : gamma interp S g (randTerm tr₁.length 32) = rngEkBytes)
    (he0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0)
    (hdhs : gamma interp S g (randTerm (tr₁.length + 2) 32) = rngDhsBytes)
    (hpt : gamma interp S g (randTerm tr₂.length 32) = n31C1PtFast) :
    let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) (some u)
    let stA := iniAliceStartState tr₁ r.bob o
    candMatchesInnerMsgOpk ikABytes (gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2))) = true := by
  intro o stA
  have hikA_γlen : (gamma interp S g ikA).length = 32 := hikA ▸ hikA_len
  have hsec1_len : (gamma interp S g (randTerm 5 32)).length = 32 := hsec1 ▸ n31_bobId_len
  have hsec2_len : (gamma interp S g (randTerm 10 32)).length = 32 := hsec2 ▸ n31_spk_len
  have hu_len : (gamma interp S g u).length = 32 := hopk ▸ x25519PubBytesFast_length _
  have hek_len : (gamma interp S g (randTerm tr₁.length 32)).length = 32 :=
    hek ▸ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkBytes_length
  have hdhs_len : (gamma interp S g (randTerm (tr₁.length + 2) 32)).length = 32 :=
    hdhs ▸ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsBytes_length
  have hdh1 : gamma interp S g (agree (setupPublic r 4) ikA) =
      x25519DhBytesFast ikABytes (x25519PubBytesFast n31Setup.spk) := by
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hikA_γlen hsec2_len, hikA, hsec2]
  have hdh2 : gamma interp S g (agree (setupPublic r 2) (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes (x25519PubBytesFast n31Setup.bobId) := by
    rw [setupPublic_2 hNe, gamma_agree_dhPk_real S g hc hReal hek_len hsec1_len, hek, hsec1]
  have hdh3 : gamma interp S g (agree (setupPublic r 4) (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes (x25519PubBytesFast n31Setup.spk) := by
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hek_len hsec2_len, hek, hsec2]
  have hdh4 : gamma interp S g (agree u (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes (x25519PubBytesFast n31Setup.opk) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_agree interp hc.1 S g u (randTerm tr₁.length 32),
        interp_x25519Dh_real hReal hek_len hu_len, hek, hopk]
  have hss : gamma interp S g (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2 =
      compKyberSs0 :=
    gamma_kemEncap_snd_row0 S g hReal hpqpk he0
  have hikm : gamma interp S g
      (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        (some (agree u (randTerm tr₁.length 32)))
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2) =
      discontinuityBytes ++
        (x25519DhBytesFast ikABytes (x25519PubBytesFast n31Setup.spk) ++
          (x25519DhBytesFast rngEkBytes (x25519PubBytesFast n31Setup.bobId) ++
            (x25519DhBytesFast rngEkBytes (x25519PubBytesFast n31Setup.spk) ++
              (x25519DhBytesFast rngEkBytes (x25519PubBytesFast n31Setup.opk) ++
                compKyberSs0)))) := by
    unfold pqxdhIkm discontinuity discontinuityBytes
    rw [gamma_concat, gamma_literalToBytes_eq, gamma_concat, hdh1, gamma_concat, hdh2,
      gamma_concat, hdh3, gamma_concat, hdh4, hss]
  have hprk0 : gamma interp S g (hmac zeroSalt (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        (some (agree u (randTerm tr₁.length 32)))
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2)) =
      candPrk0Opk ikABytes := by
    rw [gamma_hmac_real S g hReal, hikm, rngEkBytes_eq_fast]
    have hz : gamma interp S g zeroSalt = zeroSaltBytes := gamma_literalToBytes_eq interp S g _
    rw [hz]
    rfl
  have hlbl : gamma interp S g pqxdhLabel = pqxdhLabelBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwrat : gamma interp S g (lit "WhisperRatchet") = whisperRatchetBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwmk : gamma interp S g (lit "WhisperMessageKeys") = localWhisperMessageKeysBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hrk0 : gamma interp S g o.keys.rk = hkdfBlock1Fast (candPrk0Opk ikABytes) pqxdhLabelBytes := by
    change gamma interp S g (hkdfBlock1 _ pqxdhLabel) = _
    rw [gamma_hkdfBlock1_real S g hReal, hlbl]
    exact congrArg (fun x => hkdfBlock1Fast x pqxdhLabelBytes) hprk0
  have hpqr : gamma interp S g o.keys.pqr = hkdfBlock3Fast (candPrk0Opk ikABytes) pqxdhLabelBytes := by
    change gamma interp S g (hkdfBlock3 _ pqxdhLabel) = _
    rw [gamma_hkdfBlock3_real S g hReal, hlbl]
    exact congrArg (fun x => hkdfBlock3Fast x pqxdhLabelBytes) hprk0
  have hdhR : gamma interp S g (agree o.spk (randTerm (tr₁.length + 2) 32)) =
      x25519DhBytesFast rngDhsFast (x25519PubBytesFast n31Setup.spk) := by
    change gamma interp S g (agree (setupPublic r 4) (randTerm (tr₁.length + 2) 32)) = _
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hdhs_len hsec2_len, hdhs, hsec2,
      rngDhsBytes_eq_fast]
  have hcks : gamma interp S g stA.cks =
      hkdfBlock2Fast (hmacSha256Fast (hkdfBlock1Fast (candPrk0Opk ikABytes) pqxdhLabelBytes)
        (x25519DhBytesFast rngDhsFast (x25519PubBytesFast n31Setup.spk))) whisperRatchetBytes := by
    change gamma interp S g (hkdfBlock2 (hmac o.keys.rk (agree o.spk (randTerm (tr₁.length + 2) 32)))
      (lit "WhisperRatchet")) = _
    rw [gamma_hkdfBlock2_real S g hReal, gamma_hmac_real S g hReal, hrk0, hdhR, hwrat]
  have hseed : gamma interp S g (kdfCk stA.cks).2 = candSeedOpk ikABytes := by
    change gamma interp S g (hmac stA.cks (litByte 0x01)) = _
    rw [gamma_hmac_real S g hReal, hcks, gamma_litByte_eq]; rfl
  have hsalt_eq : encSalt tr₂ stA cl (tr₂.length + 2) =
      DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    rw [encSalt_self]
    change (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr spqrA2B) _).2.1 = _
    simp [DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.BytesView.view_pack]
  have ha2b : gamma interp S g spqrA2B = spqrA2BBytes :=
    gamma_literalToBytes_eq interp S g _
  have hidx1 : gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 1) = spqrIdx1Bytes :=
    gamma_literalToBytes_eq interp S g _
  have hsalt : gamma interp S g (encSalt tr₂ stA cl (tr₂.length + 2)) = candSaltOpk ikABytes := by
    rw [hsalt_eq, gamma_spqrChainKey_real interp g hSpqr, hpqr, ha2b, hidx1]
    rfl
  have hprkMsg : gamma interp S g (hmac (encSalt tr₂ stA cl (tr₂.length + 2)) (kdfCk stA.cks).2) =
      candPrkMsgOpk ikABytes := by
    rw [gamma_hmac_real S g hReal, hsalt, hseed]
    rfl
  let keys := trMsgKeys (encSalt tr₂ stA cl (tr₂.length + 2)) (kdfCk stA.cks).2
  have hck : gamma interp S g keys.cipherKey = candCipherKeyOpk ikABytes := by
    change gamma interp S g (hkdfBlock1 _ (lit "WhisperMessageKeys")) = _
    rw [gamma_hkdfBlock1_real S g hReal, hprkMsg, hwmk]
    rfl
  have hiv : gamma interp S g keys.iv = candIvOpk ikABytes := by
    change gamma interp S g (hkdfBlock3 _ (lit "WhisperMessageKeys")) = _
    rw [gamma_hkdfBlock3_real S g hReal, hprkMsg, hwmk]
    rfl
  have hct_enc : gamma interp S g (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₂.length 32)) =
      aesCbcEncryptFast (candCipherKeyOpk ikABytes) (candIvOpk ikABytes) n31C1PtFast := by
    rw [gamma_symEnc_real S g hReal (hck ▸ candCipherKeyOpk_len ikABytes)
      (hiv ▸ candIvOpk_ge16 ikABytes), hck, hiv, hpt]
  have hrk_pub : gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) =
      x25519PubBytesFast rngDhsFast := by
    change gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) = _
    rw [gamma_dhPk_real S g hReal hdhs_len, hdhs, rngDhsBytes_eq_fast]
  let wireT := encWire tr₂ stA cl (tr₂.length + 2)
  have hwire : ∃ restW, gamma interp S g wireT = candPrefix4Opk ikABytes ++ restW := by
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
      candPrefix4Opk ikABytes ++ restW
    rw [hrk_pub, hct_enc]
    exact trWireBytes_canonical_prefix4 _ _ _ _
  have hmyIk : gamma interp S g stA.myIk = 0x05#8 :: x25519PubBytesFast ikABytes := by
    change gamma interp S g (serializedIk (DY.DiffieHellman.dhPk ikA)) = _
    rw [gamma_serializedIk_eq, gamma_dhPk_real S g hReal hikA_γlen, hikA]
  have hpeerIk : gamma interp S g stA.peerIk = 0x05#8 :: x25519PubBytesFast n31Setup.bobId := by
    change gamma interp S g (serializedIk (setupPublic r 2)) = _
    rw [gamma_serializedIk_eq, setupPublic_2 hNe, gamma_dhPk_real S g hReal hsec1_len, hsec1]
  have hmac_eq : gamma interp S g (encMac tr₂ stA cl (tr₂.length + 2)) =
      computeTrMacFast (candSaltOpk ikABytes) (candSeedOpk ikABytes)
        (0x05#8 :: x25519PubBytesFast ikABytes)
        (0x05#8 :: x25519PubBytesFast n31Setup.bobId)
        (gamma interp S g wireT) := by
    unfold encMac
    dsimp only
    rw [gamma_computeMac_trMsgKeys_real S g hReal, hsalt, hseed, hmyIk, hpeerIk]
  obtain ⟨restW, hwire_eq⟩ := hwire
  let wireBytes := gamma interp S g wireT
  let macBytes := computeTrMacFast (candSaltOpk ikABytes) (candSeedOpk ikABytes)
    (0x05#8 :: x25519PubBytesFast ikABytes)
    (0x05#8 :: x25519PubBytesFast n31Setup.bobId) wireBytes
  have hout_eq : gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) = wireBytes ++ macBytes := by
    unfold encOut
    rw [gamma_concat, hmac_eq]
  have hmac_len : macBytes.length = 8 := computeTrMacFast_length _ _ _ _ _
  have hlen8 : (wireBytes ++ macBytes).length - 8 = wireBytes.length := by
    rw [List.length_append, hmac_len]; omega
  have htake_pfx : (wireBytes ++ macBytes).take (candPrefix4Opk ikABytes).length =
      candPrefix4Opk ikABytes := by
    change (gamma interp S g wireT ++ macBytes).take (candPrefix4Opk ikABytes).length = _
    rw [hwire_eq, List.append_assoc, List.take_left]
  have htake_wire : (wireBytes ++ macBytes).take ((wireBytes ++ macBytes).length - 8) =
      wireBytes := by
    rw [hlen8, List.take_left]
  have hdrop_mac : (wireBytes ++ macBytes).drop ((wireBytes ++ macBytes).length - 8) =
      macBytes := by
    rw [hlen8, List.drop_left' rfl]
  rw [hout_eq]
  unfold candMatchesInnerMsgOpk
  rw [htake_pfx, htake_wire, hdrop_mac]
  simp only [Bool.and_eq_true, beq_self_eq_true, true_and, beq_iff_eq]
  rfl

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

private theorem movesAnchored_append_left :
    ∀ (ms₁ ms₂ : List DY.Libsignal.Composed.Refinement.Move) (tr : ExecTrace),
      MovesAnchored (ms₁ ++ ms₂) tr → MovesAnchored ms₁ tr
  | [], _, _, _ => trivial
  | m :: ms₁, ms₂, tr, ⟨hm, hrest⟩ => ⟨hm, movesAnchored_append_left ms₁ ms₂ (m.next tr) hrest⟩

/-- Refutes `Explains` on `n31Trace` under `CliSetupMatchesRealPinned n31Setup` and `RealSpqrMatch`. -/
theorem not_explains_n31_real
    {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned n31Setup (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis n31Trace) :
    False := by
  rw [n31Trace_eq] at hex
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  obtain ⟨hwf, _hopk, _hregA, _hregB, _hspkId, _hkpkId,
    hsec0_eq, hsec1_eq, hsec2_eq, _hspkSig, hkyberPk_eq, _hkyberPkSig, _hkyberSec, _⟩ := hfit.1.1
  have hgs := hex.1
  obtain ⟨hγ0, hγ5, hγ10⟩ := setup_secret_gamma hwf hgs
  rw [hsec0_eq] at hγ0
  rw [hsec1_eq] at hγ5
  rw [hsec2_eq] at hγ10
  have hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk := by
    have hp := hgs.2.1 (setupPublic r 6) (by simp [ProtocolSetup.pqpkPubTerm])
    exact hp.trans (hkyberPk_eq.trans n31_kyberPk_eq_compKyberPk)
  have hbf : Symbolic.Proofs.Swarm.UA.ClassicalBridge.BreakFree [.run n31Ev0, .run n31Ev1] :=
    breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
  have hex_cl := explainsClassical_of hex hbf
  have hnrc := not_readCollisionCliClassical_of_no_recv
    (interp := interp) (r := r) (S := S) (g := g) (ss := ss)
    (evs := [.run n31Ev0, .run n31Ev1]) (by
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
      rcases hev' with h1 | h2
      · injection h1 with h1'; subst h1'; cases hcmd'
      · injection h2 with h2'; subst h2'; cases hcmd')
  have hcalls : callsOf [.run n31Ev0, .run n31Ev1] = [("alice", true), ("alice", true)] := rfl
  have hsched : SchedFits (callsOf [.run n31Ev0, .run n31Ev1]) ["alice", "alice"]
      (fun _ => true) := by
    rw [hcalls]
    refine ⟨by decide, fun k p b hget => ?_⟩
    rcases k with _ | _ | k <;> simp at hget <;> obtain ⟨rfl, rfl⟩ := hget <;> rfl
  have hflat : flatEvents [.run n31Ev0, .run n31Ev1] =
      [MachineEvent.recv n31BundleFast, MachineEvent.rng cliCoins0,
       MachineEvent.pt n31C1PtFast, MachineEvent.rng n31C1CoinsFast, MachineEvent.send n31C1Out] := by
    unfold flatEvents Symbolic.Proofs.Swarm.UA.Defs.flatEvent Symbolic.Proofs.Swarm.UA.Defs.failedSend
      Symbolic.Proofs.Swarm.UA.Defs.runOk Symbolic.Proofs.Swarm.UA.Defs.flatEntry
      Symbolic.Proofs.Swarm.UA.Defs.flatExit n31Ev0 n31Ev1
    simp only [List.flatMap_cons, List.flatMap_nil, n31C0CoinsFast_eq_cliCoins0]
    rfl
  obtain ⟨τ, ms, hex_cli, _, hnb, _, _, _, _⟩ := xlate_inv_with_noBrk hwf hsched hex_cl hnrc
  rw [hflat] at hex_cli
  obtain ⟨blk₂, hτ, hcs₂, hex_moves⟩ :=
    explainsCli_init_send_decomp (rfl : (fun _ : Nat => true) 0 = true) cliCoins0_length hex_cli
  rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      ((.recv n31BundleFast :: .rng b0Bytes :: rsT) ++ blk₂) :=
    hτ ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex_moves.1
  have hrs_len : (MachineEvent.rng b0Bytes :: rsT).length = 34 := by
    simp [rsT_len]
  obtain ⟨pre, a, b, idS, regB, hb, shown, mid, me, sIdx, cl, pq, wr, post,
    hms, hpre, hmid, hpost, _hshown, hdone, hls, hvis₀, hvis₁⟩ :=
    matchedPrefix_ini_send_struct_split hcs₂ hmp' hrs_len rsT_kind n31C1Out_head_ne
  rcases wr with ⟨e, c'⟩
  have hms_split : ms = pre ++ (.aliceStart a b idS regB hb shown :: mid ++
      .encrypt me sIdx cl pq (some (e, c')) :: post) := by simp [hms, List.append_assoc]
  have hreach₁ : (runMoves pre (setupTrace r)).1.Reachable DY.Libsignal.Composed.reachability := by
    rw [← Symbolic.Swarm.CREF.xpl_runTrace_eq]
    exact matchedPrefix6_prefix_reachable hmp' pre _ hms_split
  have hnb_pre : Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.NoBrk r pre :=
    Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.noBrk_of_le
      (by rw [hms_split, Symbolic.Swarm.CREF.xpl_runTrace_eq (ms := pre ++ _),
            runMoves_append_fst (ms₁ := pre), ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
          exact Symbolic.Swarm.CREF.runMoves_le _ _) hnb
  have hs_pre : ∀ m ∈ pre, m.isSetup = false :=
    fun m hm => hmp'.2.1.2.1 m (by rw [hms_split]; exact List.mem_append_left _ hm)
  have ha_pre : MovesAnchored pre (setupTrace r) := by
    have ha_all := hmp'.2.1.2.2.1.2.1; rw [hms_split] at ha_all
    exact movesAnchored_append_left pre _ (setupTrace r) ha_all
  obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
    hstA, hregB, hspk, hspkSig, hpq, hpqSig, hv1, hv2, hopk_cases, _, _, hnext_m₀⟩ :=
    aliceStart_inv_of_isAliceDone hdone
  have hinv_spqr := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach₁
  have hpin : regB = 6 ∧ b = r.bob ∧ ikB = setupPublic r 2 ∧ vkB = setupPublic r 3 ∧
      honest = true ∧ spk = setupPublic r 4 ∧ pqpk = setupPublic r 6 := by
    rcases Symbolic.Swarm.COMPOSED.CompInv.bundleOK_of_verify hinv_spqr hregB
        hspkSig.attackerKnows hpqSig.attackerKnows hv1 hv2 (Nat.le_refl _) with
      ⟨_, _, _, _, _, ⟨_, _, _, _, hspk_ev⟩, rfl, ⟨_, _, _, _, hpq_ev⟩, rfl⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩
    · rcases setupTrace_eventLoggedAt_cases hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hspk_ev) with
        ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, hev⟩ | ⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
      injection hev with hb_eq hspk_eq; subst hb_eq
      rcases setupTrace_eventLoggedAt_cases hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hpq_ev) with
        ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, hev2⟩ | ⟨_, _, ⟨⟩⟩
      injection hev2 with _ hpq_eq
      rcases setupTrace_eventLoggedAt_identityRegistered hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hregB) with
        ⟨_, hb_eq, _, _, _⟩ | ⟨rfl, _, hikB_eq, hvkB_eq, hhon_eq⟩
      · exact absurd hb_eq.symm hwf.1
      · exact ⟨rfl, rfl, hikB_eq, hvkB_eq, hhon_eq, hspk_eq, hpq_eq⟩
    · rcases setupTrace_eventLoggedAt_cases hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hj) with
        ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, _, hev⟩ <;> cases hev
    · exact absurd ⟨j, by simpa only [Symbolic.Swarm.CREF.xpl_runTrace_eq] using hj⟩ hnb_pre.1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpin
  have hdisj := setupTrace_pqxdhStoredAt_identity hwf.1
    ((pqxdhStoredAt_of_movesFrom_invisible hs_pre ha_pre hpre).mp hstA)
  let tr₁ := (runMoves pre (setupTrace r)).1
  have hbh_rec : received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList) =
      [setupPublic r 4, spkSig, setupPublic r 6, pqpkSig] ++ opk.toList := by
    have hs1 : tr₁.getMessageSentAt hb.spk = some (setupPublic r 4) := getMessageSentAt_of_netMsgAt hspk
    have hs2 : tr₁.getMessageSentAt hb.spkSig = some spkSig := getMessageSentAt_of_netMsgAt hspkSig
    have hs3 : tr₁.getMessageSentAt hb.pqpk = some (setupPublic r 6) := getMessageSentAt_of_netMsgAt hpq
    have hs4 : tr₁.getMessageSentAt hb.pqpkSig = some pqpkSig := getMessageSentAt_of_netMsgAt hpqSig
    rcases hopk_cases with ⟨hb_none, ho_none⟩ | ⟨idx, o_opk, hb_some, ho_some, ho_net⟩
    · subst ho_none; simp [received, hb_none, hs1, hs2, hs3, hs4]
    · subst ho_some
      have hs5 : tr₁.getMessageSentAt idx = some o_opk := getMessageSentAt_of_netMsgAt ho_net
      simp [received, hb_some, hs1, hs2, hs3, hs4, hs5]
  have ⟨u, hopk_some, hu_γ⟩ : ∃ u : DY.Bytes,
      opk = some u ∧ gamma interp S g u = x25519PubBytesFast n31Setup.opk := by
    cases hvis₀ with
    | cons hhead _ =>
      have hbm : PreKeyBundleLayoutMatches interp S g n31BundleFast
          (received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList)) := hhead.2
      rw [hbh_rec] at hbm
      cases opk with
      | none =>
        dsimp only [Option.toList, List.append_nil, PreKeyBundleLayoutMatches] at hbm
        have h01 := n31Bundle_hasOpkByte.symm.trans hbm.2
        cases h01
      | some u =>
        dsimp only [Option.toList, List.cons_append, List.nil_append, PreKeyBundleLayoutMatches] at hbm
        exact ⟨u, rfl, ecKey_inj (hbm.2.2.symm.trans n31Bundle_opkPub_eq)⟩
  subst hopk_some
  have hown := hmp'.2.1.2.2.2.2.1
  let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) (some u)
  let m₀ := DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := iniAliceStartState tr₁ r.bob o
  have hm₀ : m₀.next tr₁ = iniAliceStartTr tr₁ a r.bob o := hnext_m₀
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
      interp r S g) (.recv n31BundleFast :: .rng b0Bytes :: rsT)
      (aliceVis tr₁ (iniAliceStartTr tr₁ me r.bob o) hb) := by
    rw [hm₀] at hvis₀; exact hvis₀
  obtain ⟨hek_singleton, he0_heads⟩ := aliceVis_rng_coins hvis₀'
  have hek_γ : gamma interp S g (randTerm tr₁.length 32) = rngEkBytes :=
    (List.cons.inj hek_singleton).1.trans b0Bytes_eq_rngEkBytes
  have he0_γ : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 :=
    he0_heads.trans (rsT_coinHeads_eq.trans interp0_compKyberE0_eq)
  have hdhs_drop := List.forall₂_drop 34 hvis₀'
  have hdhs_lhs : (MachineEvent.recv n31BundleFast :: MachineEvent.rng b0Bytes :: rsT).drop 34 =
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
    have hpt_γ : gamma interp S g (randTerm tr₂.length 32) = n31C1PtFast :=
      (List.cons.inj hpt_match.2).1
    have hsm := sendMatches_of_encVis_split hcs₂ hlastSent hvis₁
    have hrec_len : (received tr₂ [e, c']).length ≤ 2 := by
      simpa [received] using List.length_filterMap_le (fun i => tr₂.getMessageSentAt i) [e, c']
    let c1InnerMsg : HwBytes := ((parsePreKeyWire n31C1Out).map (·.message)).getD []
    have hp1_some : ∃ p1 : PreKeyFields, parsePreKeyWire n31C1Out = some p1 ∧ p1.message = c1InnerMsg := by
      rcases hp : parsePreKeyWire n31C1Out with _ | p1
      · have h := n31C1Out_parse_isSome; rw [hp] at h; cases h
      · exact ⟨p1, rfl, by simp [c1InnerMsg, hp]⟩
    have hout_msg : c1InnerMsg = gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) := by
      obtain ⟨ids, hsm'⟩ := hsm
      rcases hts : received tr₂ [e, c'] with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩ <;> rw [hts] at hsm' hrec_len
      · cases hsm'
      · cases hsm'
      · obtain ⟨_preKeyId, _spkId, _kpkId, _, hb_wire⟩ := hsm'
        obtain ⟨p1, hp1, hp1_msg⟩ := hp1_some
        have hinv := parsePreKeyWire_preKeyWire_inv hb_wire n31C1Out_lt hp1
        exact hp1_msg.symm.trans hinv.2.2.2
      · simp at hrec_len
    rcases hdisj with ⟨_, _, hikA_eq⟩ | ⟨_, _, hikA_eq⟩
    · have hikA_γ : gamma interp S g ikA = n31Setup.aliceId := by
        rw [hikA_eq, setupSecret_0 hwf.1, hγ0]
      have hmatch : candMatchesInnerMsgOpk n31Setup.aliceId
          (gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2))) = true :=
        gamma_encOut_candMatchesOpk (cl := cl) hc hReal hSpqr hwf.1 hikA_γ n31_aliceId_len
          hγ5 hγ10 hu_γ hpqpk hek_γ he0_γ hdhs_γ hpt_γ
      rw [← hout_msg] at hmatch
      exact Bool.noConfusion (hmatch.symm.trans candMatches_n31_alice_false)
    · have hikA_γ : gamma interp S g ikA = n31Setup.bobId := by
        rw [hikA_eq, setupSecret_1 hwf.1, hγ5]
      have hmatch : candMatchesInnerMsgOpk n31Setup.bobId
          (gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2))) = true :=
        gamma_encOut_candMatchesOpk (cl := cl) hc hReal hSpqr hwf.1 hikA_γ n31_bobId_len
          hγ5 hγ10 hu_γ hpqpk hek_γ he0_γ hdhs_γ hpt_γ
      rw [← hout_msg] at hmatch
      exact Bool.noConfusion (hmatch.symm.trans candMatches_n31_bob_false)

end Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.NoFullExplainsReal
