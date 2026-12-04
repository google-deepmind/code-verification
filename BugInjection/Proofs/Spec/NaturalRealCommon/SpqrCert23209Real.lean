/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common443.CompRPlantWire -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.NoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.RealPrims.KyberEval

/-!
# Shared `(setup_seed = 23209, rng_seed = 41)` Real-Primitive SPQR & Call 1–2 Constants

Reuses the pre-certified `CompHooks0RealMlkem.mlkem768Hybrid_eq` keypair on `mlkemSeed0`
(`ssC1Coins = mlkemSeed0`) to evaluate Alice's Call 1 SPQR `send` (`spqrA1_23209`, `pqMsg1_23209`)
and Bob's Call 2 SPQR `recv` (`spqrB1_23209`) under `RealSpqrSemantics` without re-running
`SampleNTT`, alongside concrete `(23209, 41)` Triple Ratchet key-schedule constants for Calls 0–2.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.MLKEM (mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1
  (KEY_GENERATION_SEED_SIZE MlKem States bytesToVector? decodeState send
   spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi toSpqrModel)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics PreKeyFields ProtocolSetup clamp concretizeAll
   concretizeSpqrRecvState concretizeSpqrSendMsg concretizeSpqrSendState gamma gamma' ofByteArray
   opaqueNode parsePreKeyWire pubBytes secretBytes spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch realCliHooks)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup fillFresh)
open Symbolic.Swarm.SHARED.HookAuth (HmacFn hmacFnOfSha spqrDepsWithMac_hmacFnOfSha spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrSendB spqrSendMsgB spqrSendStateB)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 rngMsg39)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  (mlkemDk0 mlkemDk0_length mlkemSeed0)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (cB ptB)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   sha256CompressFast_eq_spqr x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (computeTrMacFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrRecvState_real mlkem768Bounded realSpqrInit
   realSpqrInit_eq_spqrInitB realSpqrRecvState realSpqrRecvState_eq_spqrRecvStateB realSpqrSendMsg
   realSpqrSendMsg_eq_spqrSendMsgB realSpqrSendState realSpqrSendState_eq_spqrSendStateB
   spqrChainKeyFast spqrInitFast spqrInitFast_eq_real spqrRecvFuelOk spqrRecvStateFast
   spqrRecvStateFast_eq_real_of_ok)

/-! ## 0. Pure `(S)` Setup & Byte-Level Constants for `(setup_seed = 23209, rng_seed = 41)` -/

/-- Spec-side alias definitionally equal to `RealPrimsImplHalf.CliSetupMatchesRealPinned` without
importing binary-refinement `(I)` modules. -/
@[expose] def CliSetupMatchesRealPinnedSpec (w : PQXDHSpqrSetup)
    (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) : Prop :=
  CliSetupMatchesReal w iw r ∧
    (secretBytes r 3 = fillFresh 11 64 ∧
     secretBytes r 4 = fillFresh 16 64 ∧
     secretBytes r 5 = fillFresh 17 64) ∧
    (r.alice = "alice" ∧ r.bob = "bob")

theorem pubBytes_of_realPrimsMatch_spec {interp : ExternInterpretation} {sk : HwBytes}
    (hReal : RealPrimsMatch interp) (hsk : sk.length = 32) :
    pubBytes interp sk = CryptoGames.RFC7748.x25519Pubkey (clamp sk) := by
  have hcl : (clamp sk).length = 32 := by simp [clamp, hsk]
  let v : List.Vector (BitVec 8) 32 := ⟨clamp sk, hcl⟩
  have hv : interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList] =
      some (realCliHooks.C.pubKey v).toList := hReal.2.2.2.2.1 v
  unfold pubBytes
  change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD [] = _
  rw [hv, Option.getD_some]
  rfl

abbrev hbSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup

@[expose] def c1PtFast : HwBytes :=
  [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x20#8, 0x62#8, 0x6f#8, 0x62#8]

theorem ptB_eq_c1PtFast : ptB = c1PtFast := by
  decide +kernel

theorem acceptMsg40_eq_c1PtFast : acceptMsg40 = c1PtFast := by
  decide +kernel

@[expose] def utf8HwBytes (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map UInt8.toBitVec

@[expose] def pqxdhLabelBytes : HwBytes :=
  utf8HwBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"

@[expose] def whisperRatchetBytes : HwBytes :=
  utf8HwBytes "WhisperRatchet"

@[expose] def localWhisperMessageKeysBytes : HwBytes :=
  utf8HwBytes "WhisperMessageKeys"

@[expose] def discontinuityBytes : HwBytes :=
  ofByteArray ⟨Array.replicate 32 0xFF⟩

@[expose] def zeroSaltBytes : HwBytes :=
  ofByteArray ⟨Array.replicate 32 0⟩

@[expose] def spqrA2BBytes : HwBytes :=
  ofByteArray ⟨#[0]⟩

@[expose] def spqrB2ABytes : HwBytes :=
  ofByteArray ⟨#[1]⟩

@[expose] def spqrIdx1Bytes : HwBytes :=
  ofByteArray ⟨#[1, 0, 0, 0]⟩

@[expose] def rngEkFast : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexDigit
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkChars

@[expose] def rngDhsFast : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexDigit
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsChars

@[expose] def candPrk0 (ikABytes : HwBytes) : HwBytes :=
  let bobPub := x25519PubBytesFast hbSetup.bobId
  let spkPub := x25519PubBytesFast hbSetup.spk
  let dh1 := x25519DhBytesFast ikABytes spkPub
  let dh2 := x25519DhBytesFast rngEkFast bobPub
  let dh3 := x25519DhBytesFast rngEkFast spkPub
  let ikm := discontinuityBytes ++ (dh1 ++ (dh2 ++ (dh3 ++ compKyberSs0)))
  hmacSha256Fast zeroSaltBytes ikm

@[expose] def candSeed (ikABytes : HwBytes) : HwBytes :=
  let spkPub := x25519PubBytesFast hbSetup.spk
  let rk0 := hkdfBlock1Fast (candPrk0 ikABytes) pqxdhLabelBytes
  let dhRatchet := x25519DhBytesFast rngDhsFast spkPub
  let cks := hkdfBlock2Fast (hmacSha256Fast rk0 dhRatchet) whisperRatchetBytes
  hmacSha256Fast cks [0x01#8]

@[expose] def candSalt (ikABytes : HwBytes) : HwBytes :=
  let pqr := hkdfBlock3Fast (candPrk0 ikABytes) pqxdhLabelBytes
  spqrKeyBytes (spqrChainKeyFast pqr spqrA2BBytes spqrIdx1Bytes)

@[expose] def candPrkMsg (ikABytes : HwBytes) : HwBytes :=
  hmacSha256Fast (candSalt ikABytes) (candSeed ikABytes)

@[expose] def candCipherKey (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock1Fast (candPrkMsg ikABytes) localWhisperMessageKeysBytes

@[expose] def candIv (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock3Fast (candPrkMsg ikABytes) localWhisperMessageKeysBytes

/-! ## 1. Fast Certified `mlkem768Fast0` on `mlkemSeed0` -/

@[expose] def mlkem768Fast0 : MlKem where
  keyPair seed :=
    if seed.toList == mlkemSeed0 then
      ⟨mlkemDk0, mlkemDk0_length⟩
    else
      (mlkem768Bounded 0).keyPair seed
  encaps1 := (mlkem768Bounded 0).encaps1
  encaps2 := (mlkem768Bounded 0).encaps2
  decaps := (mlkem768Bounded 0).decaps
  validPk := (mlkem768Bounded 0).validPk

private theorem mlkemSeed0_beq_self : (mlkemSeed0 == mlkemSeed0) = true := by
  decide +kernel

private theorem mlkem768Fast0_keyPair_seed0 (seed : List.Vector (BitVec 8) 64)
    (hs : seed.toList = mlkemSeed0) :
    mlkem768Fast0.keyPair seed = mlkem768Incremental.keyPair seed := by
  have hhyb : mlkem768Hybrid.keyPair seed = mlkem768Incremental.keyPair seed :=
    congrArg (fun K => K.keyPair seed) mlkem768Hybrid_eq
  rw [← hhyb]
  unfold mlkem768Fast0 mlkem768Hybrid
  dsimp only
  rw [hs, mlkemSeed0_beq_self]
  simp only [↓reduceIte]; rfl

private theorem mlkem768Fast0_fromSeed_seed0 (seed : List.Vector (BitVec 8) 64)
    (hs : seed.toList = mlkemSeed0) :
    mlkem768Fast0.fromSeed seed = mlkem768Incremental.fromSeed seed := by
  have hkp := mlkem768Fast0_keyPair_seed0 seed hs
  apply Prod.ext
  · apply List.Vector.eq; rw [MlKem.fromSeed_hdr, MlKem.fromSeed_hdr, hkp]
  · apply Prod.ext
    · apply List.Vector.eq; rw [MlKem.fromSeed_ek, MlKem.fromSeed_ek, hkp]
    · rw [MlKem.fromSeed_dk, MlKem.fromSeed_dk, hkp]

@[expose] def isKeysUnsampledFast0 (st : HwBytes) : Bool :=
  match decodeState (spqrDeps sha256CompressFast mlkem768Fast0) st with
  | .ok statePb =>
    match statePb.inner with
    | some pb =>
      match States.from_pb spqrPolyApi (spqrAuthApi sha256CompressFast) pb with
      | .ok (.keysUnsampled _) => true
      | _ => false
    | none => false
  | .error _ => false

theorem spqrSendB_fast0_eq_real {st coins : HwBytes}
    (hku : isKeysUnsampledFast0 st = true)
    (hc : coins.take 64 = mlkemSeed0) :
    spqrSendB sha256CompressFast mlkem768Fast0 (hmacFnOfSha sha256CompressFast) st coins =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins := by
  have hstep :
      spqrSendB sha256CompressFast mlkem768Fast0 (hmacFnOfSha sha256CompressFast) st coins =
        spqrSendB sha256CompressFast mlkem768Incremental (hmacFnOfSha sha256CompressFast) st coins := by
    unfold isKeysUnsampledFast0 at hku
    unfold spqrSendB spqrV1WithMac
    rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
    suffices hsend :
        (send (spqrDeps sha256CompressFast mlkem768Fast0) (spqrHkdfWith sha256CompressFast) st coins).1 =
          (send (spqrDeps sha256CompressFast mlkem768Incremental) (spqrHkdfWith sha256CompressFast) st coins).1 by
      unfold toSpqrModel
      dsimp only
      rw [hsend]
    unfold send
    have hdec : decodeState (spqrDeps sha256CompressFast mlkem768Fast0) st =
        decodeState (spqrDeps sha256CompressFast mlkem768Incremental) st := by
      unfold decodeState spqrDeps
      dsimp only
      cases st.isEmpty
      · rcases CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | _ <;> rfl
      · rfl
    rcases hd : decodeState (spqrDeps sha256CompressFast mlkem768Fast0) st with _ | statePb
    · rw [hd] at hku; cases hku
    · rw [hd] at hku
      have hd2 : decodeState (spqrDeps sha256CompressFast mlkem768Incremental) st = .ok statePb :=
        hdec.symm.trans hd
      rw [hd2]
      dsimp only at hku ⊢
      rcases hinner : statePb.inner with _ | pb
      · rfl
      · rw [hinner] at hku
        dsimp only [spqrDeps] at hku ⊢
        rcases hst : States.from_pb spqrPolyApi (spqrAuthApi sha256CompressFast) pb with err | st0
        · cases err <;> rfl
        · rw [hst] at hku
          dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
          cases st0 with
          | keysUnsampled s =>
            suffices hst_send :
                (States.keysUnsampled s).send mlkem768Fast0 coins =
                  (States.keysUnsampled s).send mlkem768Incremental coins by
              rw [hst_send]
              rcases (States.keysUnsampled s).send mlkem768Incremental coins with (_ | _) | ⟨_, _⟩ <;> rfl
            unfold States.send
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
              CryptoVerification.LibsignalSpqrV1.generate
              KEY_GENERATION_SEED_SIZE
            dsimp only
            rcases hvec : bytesToVector? 64 (coins.take 64) with _ | seed
            · rfl
            · have hveq : seed.toList = mlkemSeed0 := by
                unfold bytesToVector? at hvec
                split_ifs at hvec with hlen
                injection hvec with hs
                rw [← hs]
                exact hc
              dsimp only
              rw [mlkem768Fast0_fromSeed_seed0 seed hveq]
          | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _
          | noHeaderReceived _ | headerReceived _ | ct1Sampled _ | ekReceivedCt1Sampled _
          | ct1Acknowledged _ | ct2Sampled _ =>
            cases hku
  exact hstep.trans <|
    congrArg (fun F => spqrSendB F mlkem768Incremental (hmacFnOfSha F) st coins)
      sha256CompressFast_eq_spqr

/-! ## 2. Concrete `(setup_seed = 23209, rng_seed = 41)` Key & SPQR Constants -/

@[expose] def prk0_23209 : HwBytes := candPrk0 hbSetup.aliceId
@[expose] def rk0_23209 : HwBytes := hkdfBlock1Fast prk0_23209 pqxdhLabelBytes
@[expose] def ck0_23209 : HwBytes := hkdfBlock2Fast prk0_23209 pqxdhLabelBytes
@[expose] def pqr_23209 : HwBytes := hkdfBlock3Fast prk0_23209 pqxdhLabelBytes

@[expose] def dhsAPub_23209 : HwBytes := x25519PubBytesFast rngDhsFast
@[expose] def ekAPub_23209 : HwBytes := x25519PubBytesFast rngEkFast
@[expose] def ikAPub_23209 : HwBytes := x25519PubBytesFast hbSetup.aliceId
@[expose] def ikBPub_23209 : HwBytes := x25519PubBytesFast hbSetup.bobId
@[expose] def spkBPub_23209 : HwBytes := x25519PubBytesFast hbSetup.spk
@[expose] def dhsB_23209 : HwBytes := rngMsg39
@[expose] def dhsBPub_23209 : HwBytes := x25519PubBytesFast dhsB_23209

@[expose] def dhRatchetA_23209 : HwBytes := x25519DhBytesFast rngDhsFast spkBPub_23209
@[expose] def rkA0_23209 : HwBytes :=
  hkdfBlock1Fast (hmacSha256Fast rk0_23209 dhRatchetA_23209) whisperRatchetBytes
@[expose] def cksA0_23209 : HwBytes :=
  hkdfBlock2Fast (hmacSha256Fast rk0_23209 dhRatchetA_23209) whisperRatchetBytes
@[expose] def cksA1_23209 : HwBytes := hmacSha256Fast cksA0_23209 [0x02#8]
@[expose] def seed0_23209 : HwBytes := candSeed hbSetup.aliceId
@[expose] def salt1_23209 : HwBytes := candSalt hbSetup.aliceId
@[expose] def cipherKey0_23209 : HwBytes := candCipherKey hbSetup.aliceId
@[expose] def iv0_23209 : HwBytes := candIv hbSetup.aliceId
@[expose] def ct0_23209 : HwBytes := aesCbcEncryptFast cipherKey0_23209 iv0_23209 c1PtFast

/-- Bob's post-Call-2 Double Ratchet sending half-step keys (`(rkA0_23209, dhsAPub_23209, dhsB_23209)`). -/
@[expose] def dhRatchetB_23209 : HwBytes := x25519DhBytesFast dhsB_23209 dhsAPub_23209
@[expose] def rkB1_23209 : HwBytes :=
  hkdfBlock1Fast (hmacSha256Fast rkA0_23209 dhRatchetB_23209) whisperRatchetBytes
@[expose] def cksB1_23209 : HwBytes :=
  hkdfBlock2Fast (hmacSha256Fast rkA0_23209 dhRatchetB_23209) whisperRatchetBytes

@[expose] def spqrA0_23209 : HwBytes := spqrInitFast pqr_23209 [0#8]
@[expose] def spqrB0_23209 : HwBytes := spqrInitFast pqr_23209 [1#8]

@[expose] def sendStateOf (o : Option (HwBytes × HwBytes × HwBytes)) : HwBytes :=
  match o with
  | some (st', _, _) => st'
  | none => []

@[expose] def sendMsgOf (o : Option (HwBytes × HwBytes × HwBytes)) : HwBytes :=
  match o with
  | some (_, _, m) => m
  | none => []

@[expose] def spqrSend1Opt_23209 : Option (HwBytes × HwBytes × HwBytes) :=
  spqrSendB sha256CompressFast mlkem768Fast0 (hmacFnOfSha sha256CompressFast)
    spqrA0_23209 mlkemSeed0

@[expose] def spqrA1_23209 : HwBytes := sendStateOf spqrSend1Opt_23209

@[expose] def pqMsg1_23209 : HwBytes := sendMsgOf spqrSend1Opt_23209

@[expose] def spqrB1_23209 : HwBytes :=
  spqrRecvStateFast defaultKyberFuel spqrB0_23209 pqMsg1_23209

theorem sentWireFast_parses : (parsePreKeyWire sentWireFast).isSome = true := by
  rfl_kernel

@[expose] def pSent23209 : PreKeyFields :=
  (parsePreKeyWire sentWireFast).get sentWireFast_parses

theorem parse_sentWireFast : parsePreKeyWire sentWireFast = some pSent23209 :=
  (Option.some_get sentWireFast_parses).symm

theorem parse_sentWireBytes : parsePreKeyWire sentWireBytes = some pSent23209 := by
  rw [sentWireBytes_eq]; exact parse_sentWireFast

@[expose] def wire1_23209 : HwBytes :=
  pSent23209.message.take (pSent23209.message.length - 8)

@[expose] def mac1_23209 : HwBytes :=
  pSent23209.message.drop (pSent23209.message.length - 8)

@[expose] def computeTrMacFastLocal (salt seed senderIk receiverIk wire : HwBytes) : HwBytes :=
  let prk := hmacSha256Fast salt seed
  let macKey := hkdfBlock2Fast prk localWhisperMessageKeysBytes
  forceListBV8 (hmacSha256Fast macKey (senderIk ++ (receiverIk ++ wire))) fun tag =>
  tag.take 8

theorem computeTrMacFast_eq_local : computeTrMacFast = computeTrMacFastLocal := by
  funext salt seed senderIk receiverIk wire
  unfold computeTrMacFast computeTrMacFastLocal
    Symbolic.BugInjection.Proofs.RealPrims.NoCollision.whisperMessageKeysBytes
    localWhisperMessageKeysBytes DY.Libsignal.Composed.Refinement.ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := "WhisperMessageKeys")]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

theorem cert_spqrA0_unsampled : isKeysUnsampledFast0 spqrA0_23209 = true := by
  rfl_kernel

theorem cert_cB_eq_mlkemSeed0 : cB = mlkemSeed0 := by
  decide +kernel

private theorem mlkemSeed0_take64 : mlkemSeed0.take 64 = mlkemSeed0 := by
  rfl_kernel

theorem cert_spqrSend1_isSome : spqrSend1Opt_23209.isSome = true := by
  rfl_kernel

theorem cert_spqrRecvFuelOk_23209 :
    spqrRecvFuelOk defaultKyberFuel spqrB0_23209 pqMsg1_23209 = true := by
  rfl_kernel

private def pSent23209PropsBool : Bool :=
  (pSent23209.version == 4) &&
  (pSent23209.preKeyId == none) &&
  (pSent23209.signedPreKeyId == 7) &&
  (pSent23209.kyberPreKeyId == some 9) &&
  (pSent23209.kyberCiphertext == some (0x08#8 :: compKyberCt0)) &&
  (pSent23209.identityKey == 0x05#8 :: ikAPub_23209) &&
  (pSent23209.baseKey == 0x05#8 :: ekAPub_23209) &&
  (pSent23209.inner.senderRatchetKey.bytes.toList == dhsAPub_23209) &&
  (pSent23209.inner.counter == 0) &&
  (pSent23209.inner.previousCounter == 0) &&
  (pSent23209.inner.ciphertext == ct0_23209) &&
  (pSent23209.inner.pqRatchet == pqMsg1_23209) &&
  (pSent23209.message == wire1_23209 ++ mac1_23209) &&
  (mac1_23209 ==
    computeTrMacFastLocal salt1_23209 seed0_23209
      (0x05#8 :: ikAPub_23209) (0x05#8 :: ikBPub_23209) wire1_23209)

private theorem cert_pSent23209_bool : pSent23209PropsBool = true := by
  rfl_kernel

theorem cert_pSent23209_props :
    pSent23209.version = 4 ∧
    pSent23209.preKeyId = none ∧
    pSent23209.signedPreKeyId = 7 ∧
    pSent23209.kyberPreKeyId = some 9 ∧
    pSent23209.kyberCiphertext = some (0x08#8 :: compKyberCt0) ∧
    pSent23209.identityKey = 0x05#8 :: ikAPub_23209 ∧
    pSent23209.baseKey = 0x05#8 :: ekAPub_23209 ∧
    pSent23209.inner.senderRatchetKey.bytes.toList = dhsAPub_23209 ∧
    pSent23209.inner.counter = 0 ∧
    pSent23209.inner.previousCounter = 0 ∧
    pSent23209.inner.ciphertext = ct0_23209 ∧
    pSent23209.inner.pqRatchet = pqMsg1_23209 ∧
    pSent23209.message = wire1_23209 ++ mac1_23209 ∧
    mac1_23209 =
      computeTrMacFast salt1_23209 seed0_23209
        (0x05#8 :: ikAPub_23209) (0x05#8 :: ikBPub_23209) wire1_23209 := by
  have h := cert_pSent23209_bool
  unfold pSent23209PropsBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  rw [computeTrMacFast_eq_local]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem cert_distinct_23209_bool :
    ((spqrB1_23209 == cksA0_23209) == false) &&
    ((cksB1_23209 == cksA0_23209) == false) &&
    ((dhsBPub_23209 == dhsAPub_23209) == false) &&
    ((spkBPub_23209 == dhsAPub_23209) == false) := by
  rfl_kernel

theorem spqrB1_23209_ne_cksA0 : spqrB1_23209 ≠ cksA0_23209 := by
  have h := cert_distinct_23209_bool
  simp only [Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at h
  exact h.1.1.1

theorem cksB1_23209_ne_cksA0 : cksB1_23209 ≠ cksA0_23209 := by
  have h := cert_distinct_23209_bool
  simp only [Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at h
  exact h.1.1.2

theorem dhsBPub_23209_ne_dhsAPub : dhsBPub_23209 ≠ dhsAPub_23209 := by
  have h := cert_distinct_23209_bool
  simp only [Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at h
  exact h.1.2

theorem spkBPub_23209_ne_dhsAPub : spkBPub_23209 ≠ dhsAPub_23209 := by
  have h := cert_distinct_23209_bool
  simp only [Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at h
  exact h.2

/-! ## 3. Real SPQR Bridges & `gamma'` Reductions on `(23209, 41)` -/

private theorem opaqueNode_bytes (v : HwBytes) (cs : List ConcretizedTerm) :
    (opaqueNode v cs).bytes = v := rfl

theorem realSpqrInit_a2b_23209 : realSpqrInit pqr_23209 [0#8] = spqrA0_23209 :=
  (congrFun (congrFun realSpqrInit_eq_spqrInitB pqr_23209) [0#8]).trans
    (spqrInitFast_eq_real pqr_23209 [0#8]).symm

theorem realSpqrInit_b2a_23209 : realSpqrInit pqr_23209 [1#8] = spqrB0_23209 :=
  (congrFun (congrFun realSpqrInit_eq_spqrInitB pqr_23209) [1#8]).trans
    (spqrInitFast_eq_real pqr_23209 [1#8]).symm

private theorem spqrSendStateB_eq_sendStateOf (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : MlKem) (mac : HmacFn) (st coins : HwBytes) :
    spqrSendStateB F K mac st coins = sendStateOf (spqrSendB F K mac st coins) := rfl

private theorem spqrSendMsgB_eq_sendMsgOf (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : MlKem) (mac : HmacFn) (st coins : HwBytes) :
    spqrSendMsgB F K mac st coins = sendMsgOf (spqrSendB F K mac st coins) := rfl

theorem realSpqrSendState_23209 :
    realSpqrSendState spqrA0_23209 mlkemSeed0 = spqrA1_23209 :=
  (congrFun (congrFun realSpqrSendState_eq_spqrSendStateB spqrA0_23209) mlkemSeed0).trans <|
    (spqrSendStateB_eq_sendStateOf _ _ _ _ _).trans <|
    congrArg sendStateOf (spqrSendB_fast0_eq_real cert_spqrA0_unsampled mlkemSeed0_take64).symm

theorem realSpqrSendMsg_23209 :
    realSpqrSendMsg spqrA0_23209 mlkemSeed0 = pqMsg1_23209 :=
  (congrFun (congrFun realSpqrSendMsg_eq_spqrSendMsgB spqrA0_23209) mlkemSeed0).trans <|
    (spqrSendMsgB_eq_sendMsgOf _ _ _ _ _).trans <|
    congrArg sendMsgOf (spqrSendB_fast0_eq_real cert_spqrA0_unsampled mlkemSeed0_take64).symm

theorem realSpqrRecvState_23209 :
    realSpqrRecvState spqrB0_23209 pqMsg1_23209 = spqrB1_23209 :=
  (congrFun (congrFun realSpqrRecvState_eq_spqrRecvStateB spqrB0_23209) pqMsg1_23209).trans
    (spqrRecvStateFast_eq_real_of_ok cert_spqrRecvFuelOk_23209).symm

theorem gamma'_spqrSendState_23209 (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st coins : DY.Bytes}
    (hst : gamma interp S g st = spqrA0_23209)
    (hc : gamma interp S g coins = mlkemSeed0) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      opaqueNode spqrA1_23209 [gamma' interp S g st, gamma' interp S g coins] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendState]
  refine congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g coins]) ?_
  change S.sendState (gamma interp S g st) (gamma interp S g coins) = spqrA1_23209
  rw [hSpqr.2.2.1, hst, hc, realSpqrSendState_23209]

theorem gamma_spqrSendState_23209 (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st coins : DY.Bytes}
    (hst : gamma interp S g st = spqrA0_23209)
    (hc : gamma interp S g coins = mlkemSeed0) :
    gamma interp S g (({ st := st, coins := coins } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      spqrA1_23209 :=
  (congrArg ConcretizedTerm.bytes (gamma'_spqrSendState_23209 interp g hSpqr hst hc)).trans
    (opaqueNode_bytes _ _)

theorem gamma'_spqrSendMsg_23209 (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st coins : DY.Bytes}
    (hst : gamma interp S g st = spqrA0_23209)
    (hc : gamma interp S g coins = mlkemSeed0) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      opaqueNode pqMsg1_23209 [gamma' interp S g st, gamma' interp S g coins] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendMsg]
  refine congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g coins]) ?_
  change S.sendMsg (gamma interp S g st) (gamma interp S g coins) = pqMsg1_23209
  rw [hSpqr.2.2.2.2.1, hst, hc, realSpqrSendMsg_23209]

theorem gamma_spqrSendMsg_23209 (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st coins : DY.Bytes}
    (hst : gamma interp S g st = spqrA0_23209)
    (hc : gamma interp S g coins = mlkemSeed0) :
    gamma interp S g (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      pqMsg1_23209 :=
  (congrArg ConcretizedTerm.bytes (gamma'_spqrSendMsg_23209 interp g hSpqr hst hc)).trans
    (opaqueNode_bytes _ _)

theorem gamma'_spqrRecvState_23209 (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st msg : DY.Bytes}
    (hst : gamma interp S g st = spqrB0_23209)
    (hm : gamma interp S g msg = pqMsg1_23209) :
    gamma' interp S g (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) =
      opaqueNode spqrB1_23209 [gamma' interp S g st, gamma' interp S g msg] := by
  have hok : spqrRecvFuelOk defaultKyberFuel (gamma interp S g st) (gamma interp S g msg) = true := by
    rw [hst, hm]; exact cert_spqrRecvFuelOk_23209
  refine (gamma'_spqrRecvState_real interp g hSpqr hok).trans ?_
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g msg])
    (congrArg₂ (spqrRecvStateFast defaultKyberFuel) hst hm)

theorem gamma_spqrRecvState_23209 (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st msg : DY.Bytes}
    (hst : gamma interp S g st = spqrB0_23209)
    (hm : gamma interp S g msg = pqMsg1_23209) :
    gamma interp S g (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) =
      spqrB1_23209 :=
  (congrArg ConcretizedTerm.bytes (gamma'_spqrRecvState_23209 interp g hSpqr hst hm)).trans
    (opaqueNode_bytes _ _)

end Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
