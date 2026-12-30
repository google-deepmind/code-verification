/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (CliSpecDirReadEquivTotal, wkgAdv in hopA_keygen_to_projCoinLogged)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
-- proof-setup: allow-public-import (cliPqExpProjCoinLogged, sendTapesOfInputs in hopA_keygen_to_projCoinLogged)
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
-- proof-setup: allow-public-import (cliPqxdhHndlStdSmExpFlaggedWithKeygen, cliPqHndlFullPcsExpProjCoinLogged in hopA_keygen_hndl_to_projCoinLogged)
public import Computational.Proofs.Hndl.CompCli.KeygenHndlOom
public import VCVio.EvalDist.EvalDistEq
import Computational.Proofs.Hndl.CompCli.Defs
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
import Computational.Proofs.LibsignalCli.Keygen.TapeCoupling
import Computational.Proofs.LibsignalCli.CliCapsCompleteness
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.Entry.CliPqEntryBridges
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.SpecLemmas.Game.StatementPq

/-!
# Hop A3 & Composed Hop A (`DirBridgeHopA3`): `keygenLazyModelExpCoinLogged` → `cliPqExpProjCoinLogged (wkgAdv A)`

Proves `hopA_keygen_to_projCoinLogged` by composing
`DirBridgeHopA.hopA012_flagged_sendTapes_eq_lazyModelCoinLogged` with Hop A3
(`keygenLazyModelExpCoinLogged =ᵈ cliPqExpProjCoinLogged (wkgAdv S ℓ qStart A)`), established via
synchronous clamping (`liftKst`), `±1` pre-key ID shifting, and `regId` / `RecordExtras` /
`PreKey↔Whisper` wire bisimulation over `A.run` bounded by `qStart` `startDR` queries (`hA.2.1`).
-/

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3

open OracleComp (isQueryBoundP_congr_pred isQueryBoundP_query_bind_iff)
open _root_.SignalPqxdh (
  CryptoWellFormedPrimitivesδ DRKey HandshakeHdr KeyIndInitiatorEntry
  KeyIndQuery KeyIndRespEntry KeyIndResponse KeyIndState OpkEntry PreKeyBundleInput PrincipalEntry
  Primitives QueryBudget SessionId Setup SpkBundleEntry buildSecrets checkAndMarkKyberBaseKeySeen
  checkBundleProvenance encodeEC encodeKEM evalHkdfOrRo findHonestPrincipal isGameIdKey isGameOpk
  isGameSpk isHonestUncorruptedPeer isKeyIndInitStillFresh isKeyIndRespStillFresh
  isKeyIndSessionTestable isSpkRevealed keyIndInitCorruptionClause keyIndPartner
  keyIndPartnerRandKey? koskBundleOk koskSenderOk kyberCtLen pqxdhKeyIndImpl recordKeyIndResp
  registerAdvKey resolveSigPk sampleDRKey96 sampleKemKeyGen sampleRandom64
)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey KeyPair MessageType Mut OutgoingTripleRatchet PublicKey SessionState
  SignalMessage SignalProtocolError TripleRatchet initializeInitiatorSession liftE rootCreateChain
  versionByte
)
open _root_.CryptoGames.LibsignalSessionApi (PreKeySignalMessage ProtoPreKeySignalMessage)
open _root_.CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field varint)
open _root_.CryptoGames.Ratchet (clampScalar padOrTruncatePlain)
open _root_.CryptoGames.Ratchet.LibsignalInst (configR1OnCurve)
open _root_.CryptoGames.RFC7748 (x25519DecT x25519EncT)
open _root_.CryptoGames.SM (
  ConfigR GameState Pos RecvResult Record configR1 corrR inWindow initState
  noAliceCorrWhileAliceBelowEpoch10 noBobSendInEpoch0 samIfNec
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.E2E (
  BHDrvM BHDrvMode BinState Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded EpochGhost LocalIdentity
  ModelDriverInstance ModelDriverInstanceMeta ModelDriverState PEParams PreKeyBundleFields
  PreKeyMessageFields RecordExtras ResponderPreKeySecrets SetupMatchesKeygen
  UnreachedPqxdhPrimitives acceptInput allTestedSessionsFresh allTestedSessionsFreshHndl
  appendInitiateTape bhAlignTransForBob bhAlignTransList bhBaseMirror bhBaseOpkOk bhConfigSpkS
  bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw bhDecodePreKeyMsgE_wireWhisper bhDrvAcceptIkOk
  bhDrvGuard bhDrvInitiateIkOk bhDrvInstClean bhDrvKeyInd bhDrvMirror bhDrvSessionInitPrin?
  bhExpectedPreKeyMsg bhHdrOfPreKeyMsg bhIdKeyOf bhInitRegId bhInjOK bhInstIkACorrupted
  bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhMalformedPreKeyForBob
  bhMalformedPreKeyForBob_imp_decode_none bhMetaAfterSM bhNoExtWithSpqr bhNoOpkRespPromoted
  bhOpkAvailable bhOpkRespPromoted bhPartneredInTransitA bhPartneredInnerBytes bhRunInitiate
  bhSmDefaultWithSpqr bhWireInnerBytes binStateOfUnderExtras challRM cliDrvCtl cliDrvStart
  cliKeygenLenOk cliKeygenMapGameState cliOracleImplRM cliPqAfter cliPqAfter_eq_spec cliPqDirA
  cliPqDirOf cliPqDirRaw cliPqInit_eq_initiateState_map cliPqInputs cliPqLenOk
  cliPqReceive cliPqRecv cliPqScheme cliPqSend cliPqSig64 cliPqSigsOf cliPqxdhDirBobAfterAccept
  cliPqxdhDirBobBeforeAccept cliPqxdhExpFlaggedWithKeygen configRefuseEarlyBobCorr deliverRM
  djbKey driverSomeInstanceWon encStateUnderExtras encodeRecordUnderExtras firstMessageBody
  fitU8VecStrict fitU8VecStrict_some_iff injectRM initiateInput initiateKemCoins initiateState
  initiatorRecordExtras keyPairOf keygenBaseOpkOk keygenOpkAvailable keygenOpkRespPromoted kyberKey
  lenField liftQueryImplStateT2 liftStateT mkBundleEStrict mkKeysEStrict mkMeEStrict modelPrims
  modelPrimsWithKeygen msgField noBobCorrInEpoch0 noBobCorrWhileAliceBelowEpoch10 ofU8
  oracleImplRM pksmRejectedAt_of_bhMalformedPreKeyForBob pqStep_of_initiateState_eq_some
  pqxdhSessionParams pqxdhSpqrSession recvPrekeyState shortCiphertext
  smSchemeCoinLogged tapeEkASk tapeKemCoins toU8 transmitRM u32 u8Vec u8Vec_vecU8_eq vecU8
  vecU8_u8Vec_of_len wfPq_cliPqDirA wirePrekey wireWhisper
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh CliSpecPqxdhKeygen PqParty PqSessionMatches PqStep PqxdhPartyInSpecDomain
  cliPqAfterSpec cliPqAfterSpec_pqObserve_eq cliPqDirRawSpec_encodeRecordX_eq_encodeDir
  cliPqDirRawSpec_nil_eq_encodeDir coinBytesVec64 coinBytesVec64_toList encodeDir
  encodeRecordX_isEmpty_eq_false fileCapBytes initiateState_aligned_and_epochs lastResortUses
  markKyberUsed maxPlaintextBytes msgTypePreKey msgTypeWhisper partyAddress pqInitModel pqInputs
  pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel
  pqxdhExpectedOutcome pqxdhSessionDecryptModel preKeysNamedBy realPEParams realPEParamsWithKeygen
  removeOpk stdinCapBytes tryDecryptFromRecord_toOption_eq
)
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open Computational.Proofs.Hndl.CompCli.Defs (
  bhHndlDrvKeyInd cliHndlDrvImplCoinLogged cliPqHndlFullPcsExpProjCoinLogged
)
open Computational.Proofs.LibsignalCli.CliCapsCompleteness (
  honest_party_and_bundle_files_le_fileCap honest_send_ciphertext_le_stdinCap
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  BHDrvMCoinLogged CoinLogM cliDrvImplCoinLogged cliDrvSMCoinLogged cliPqExpProjCoinLogged
  cliRunStdSMCoinLogged cliStepLocalSMCoinLogged sendTapesOfInputs
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  CliSpecDirReadEquivTotal WkgInstMeta WkgState clampDhSecretsResp clampRevDhCli
  clampRevDhCliStep clampScalar25519_32 guardPromoteWkg keygenExtrasA keygenExtrasB
  rewrapSessionRecord rewrapSessionRecord_encodeRecordUnderExtras shiftBundleDown shiftBundleUp
  shiftHdrDown shiftHdrUp stepWkgMirrorNonInit translateKeyIndQDown translateKeyIndRUp wkgAdv
  wkgHandle wkgHandle_step_queryBound wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.TapeCoupling (
  clamping_invariance_realCrypto_xeddsa
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA (
  KgModDriverState KgModDrvM KgModInst KgModPartyState bhDecodePreKeyMsgE_eq_some_imp_kg
  bhDecodePreKeyMsgE_head_ne_kg bhDecodePreKeyMsgE_wirePrekey_kg clampScalar25519_32_vecU8
  clampScalar_get_a2 hopA012_flagged_sendTapes_eq_lazyModelCoinLogged
  hopA012_hndl_flagged_sendTapes_eq_lazyModelCoinLogged keygenLazyModelExpCoinLogged
  keygenLazyModelExpCoinLoggedHndl kgLazyDrvImpl kgLazyDrvImplFlag kgLazyDrvKeygenKiM
  kgLazyDrvKeygenKiMFlag kgModAcceptNoOpkM kgModAcceptOpkM kgModConfigSpkS
  kgModDriverSomeInstanceWon kgModDrvGuard kgModDrvInstClean kgModDrvKeygenStartM kgModDrvMirror
  kgModDrvSM kgModInit kgModInitiateM kgModInstIkACorrupted kgModMetaAfterSM kgModReceive kgModRecv
  kgModRecvModel kgModRunStdSM kgModScheme kgModSend kgModStepLocalSM kgWriterT_run_bind
  kgWriterT_run_liftM kgWriterT_run_pure kgWriterT_run_tell_bind modelPrimsWithKeygen_sigSign
  prost_key_lt128_kg st2_run_get_bind st2_run_lift_get_bind st2_run_lift_liftStateT_bind
  st2_run_lift_prob st2_run_lift_prob_bind st2_run_lift_set_bind st2_run_modify_bind
)

/-! ## 4. Hop A3: Synchronous Clamping, `±1` ID & Wire Bisimulation -/

attribute [local simp]
  StateT.run_pure StateT.run_bind StateT.run_lift StateT.run_get StateT.run_set StateT.run_modify
  kgWriterT_run_pure kgWriterT_run_bind kgWriterT_run_liftM kgWriterT_run_tell_bind

private noncomputable abbrev X_a3 := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
private noncomputable abbrev P_a3 := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
private abbrev CliSpec (S : Setup) (ℓ : ℕ) := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)
private abbrev SmSpec (ℓ : ℕ) := CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)

private theorem list_find?_map_pred {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (hp : ∀ a, p (f a) = q a) (l : List α) : (l.map f).find? p = (l.find? q).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons, hp]
    cases q hd <;> [exact ih; rfl]

private theorem list_find?_cons_of_any_false {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k k' : α} {e₀ : β} {p : α × β}
    (hnot : l.any (fun (a, _) => a == k) = false)
    (hf : l.find? (fun (a, _) => a == k') = some p) :
    ((k, e₀) :: l).find? (fun (a, _) => a == k') = some p := by
  have hne : (k == k') = false := by
    by_contra h
    have heq : k = k' := beq_iff_eq.mp (Bool.eq_true_of_not_eq_false h)
    have hp : p.1 = k' := by simpa using List.find?_some hf
    have hany : l.any (fun (a, _) => a == k) = true :=
      List.any_eq_true.mpr ⟨p, List.mem_of_find?_eq_some hf, by simp [hp, heq]⟩
    rw [hany] at hnot
    cases hnot
  simp [hne, hf]

private theorem list_any_iff_of_len {α β : Type} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length) {p₁ : α → Bool} {p₂ : β → Bool}
    (h : ∀ j (hj : j < l₂.length), p₁ (l₁[j]'(by omega)) = p₂ (l₂[j]'hj)) :
    l₁.any p₁ = l₂.any p₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hp⟩
    exact ⟨l₂[j]'(by omega), ⟨j, by omega, rfl⟩, (h j (by omega)).symm.trans hp⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, hp⟩
    exact ⟨l₁[j]'(by omega), ⟨j, by omega, rfl⟩, (h j hj).trans hp⟩

/-! ### 4.1 Clamping, `UInt32` ±1 shift, and `PreKeyMessageFields` length helpers -/

private theorem keyPairOf_clampScalar_a3 (C : Crypto) (v : List.Vector (BitVec 8) 32) :
    keyPairOf C (clampScalar v) = keyPairOf C v := by
  have hid : clampScalar (clampScalar v) = clampScalar v := List.Vector.ext fun i => by
    rw [clampScalar_get_a2, clampScalar_get_a2]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, clampScalar_get_a2, BitVec.and_assoc]
      rfl
    · by_cases h31 : i = 31
      · subst h31
        simp only [show ¬((31 : Fin 32) = 0) by decide, ↓reduceIte, clampScalar_get_a2]
        exact (by decide : ∀ x : BitVec 8, ((x &&& 127#8 ||| 64#8) &&& 127#8 ||| 64#8) = (x &&& 127#8 ||| 64#8)) _
      · simp only [h0, h31, ↓reduceIte, clampScalar_get_a2]
  simp only [keyPairOf, hid]

private theorem clampScalar25519_32_eq_vecU8_a3 (sk : SignalPqxdh.Bytes) (h : sk.length = 32) :
    clampScalar25519_32 sk = vecU8 (clampScalar (u8Vec 32 sk)) := by
  conv_lhs => rw [← vecU8_u8Vec_of_len h]
  exact clampScalar25519_32_vecU8 (u8Vec 32 sk)

private theorem u8Vec_clampScalar25519_32_a3 (sk : SignalPqxdh.Bytes) (h : sk.length = 32) :
    u8Vec 32 (clampScalar25519_32 sk) = clampScalar (u8Vec 32 sk) := by
  rw [clampScalar25519_32_eq_vecU8_a3 sk h, u8Vec_vecU8_eq]

private theorem modelPrimsWithKeygen_x25519_clamp32_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (sk pk : SignalPqxdh.Bytes) : P_a3.x25519 (clampScalar25519_32 sk) pk = P_a3.x25519 sk pk := by
  unfold clampScalar25519_32
  split_ifs
  · exact hP.x25519_clamp sk pk
  · rfl

private theorem modelPrimsWithKeygen_x25519Base_clamp32_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (sk : SignalPqxdh.Bytes) : P_a3.x25519Base (clampScalar25519_32 sk) = P_a3.x25519Base sk := by
  unfold clampScalar25519_32
  split_ifs
  · exact hP.x25519Base_clamp sk
  · rfl

private theorem modelPrimsWithKeygen_sigSign_clamp32_a3 (sk msg r : SignalPqxdh.Bytes)
    (h : sk.length = 32) : P_a3.sigSign (clampScalar25519_32 sk) msg r = P_a3.sigSign sk msg r := by
  rw [modelPrimsWithKeygen_sigSign, clampScalar25519_32_eq_vecU8_a3 sk h,
    (clamping_invariance_realCrypto_xeddsa (u8Vec 32 sk) (u8Vec 32 sk) msg r).2.2, vecU8_u8Vec_of_len h]

@[local simp] private theorem u32_add_one_eq_iff_a3 (a b : UInt32) : (a + 1 == b + 1) = (a == b) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [beq_iff_eq]
  exact ⟨fun h => UInt32.eq_of_toBitVec_eq (by
    simpa [UInt32.toBitVec_add] using congrArg (fun x : UInt32 => x.toBitVec - 1#32) h), fun h => h ▸ rfl⟩

private theorem u32_ofNat_add_one_a3 (n : Nat) : UInt32.ofNat (n + 1) = UInt32.ofNat n + 1 :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
    simp [UInt32.toBitVec_ofNat, UInt32.toBitVec_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]))

private theorem u32_sub_one_eq_ofNat_iff_a3 (x : UInt32) (n : Nat) :
    (x - 1 == UInt32.ofNat n) = (x == UInt32.ofNat (n + 1)) := by
  rw [← u32_add_one_eq_iff_a3 (x - 1) (UInt32.ofNat n),
    show (x - 1) + 1 = x from UInt32.eq_of_toBitVec_eq (BitVec.sub_add_cancel x.toBitVec 1#32),
    u32_ofNat_add_one_a3]

private theorem u32_add_one_toNat_a3 {x : UInt32} (h : x.toNat < 100) : (x + 1).toNat = x.toNat + 1 := by
  change (x.toNat + 1) % 2 ^ 32 = x.toNat + 1
  omega

private theorem preKeyMsgFields_wire_len_le_a3 (m : PreKeyMessageFields) (hin : m.inner.length < 2 ^ 32) :
    (wirePrekey :: m.bytes).length ≤ m.inner.length + 1717 := by
  have hv : ∀ (k n : ℕ), n < 128 ^ (k + 1) → (varint n).length ≤ k + 1 := by
    intro k
    induction k with
    | zero =>
        intro n hn
        rw [varint]
        simp [show n < 128 by omega]
    | succ k ih =>
        intro n hn
        rw [varint]
        split_ifs
        · simp
        · rw [List.length_cons]
          exact Nat.add_le_add_right (ih (n / 128) (by
            rw [Nat.pow_succ] at hn
            omega)) 1
  have hu : ∀ tag, 8 * tag < 128 → ∀ v : Option (BitVec 32), (uint32Field tag v).length ≤ 6 := by
    rintro tag ht (none | x)
    · simp [uint32Field]
    · unfold uint32Field
      rw [prost_key_lt128_kg tag 0 (by omega)]
      have := hv 4 x.toNat (lt_of_lt_of_le x.isLt (by decide))
      simp only [List.length_append, List.length_singleton]
      omega
  have hbf : ∀ tag, 8 * tag + 2 < 128 → ∀ bs : Bytes, bs.length < 2 ^ 32 →
      (bytesField tag (some bs)).length ≤ bs.length + 6 := fun tag ht bs hbs => by
    unfold bytesField
    rw [prost_key_lt128_kg tag 2 ht]
    have := hv 4 bs.length (by omega)
    simp only [List.length_append, List.length_singleton]
    omega
  unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode
  simp only [List.length_cons, List.length_append]
  have hf1 := hu 1 (by omega) m.opkId
  have hf5 := hu 5 (by omega) (some m.regId)
  have hf6 := hu 6 (by omega) (some m.spkId)
  have hf7 := hu 7 (by omega) (some m.kpkId)
  have hdjb : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := by simp [djbKey]
  have hkyb : ∀ v : List.Vector (BitVec 8) 1568, (kyberKey v).length = 1569 := by simp [kyberKey]
  have hf2 := hbf 2 (by omega) (djbKey m.baseKey) (by rw [hdjb]; omega)
  have hf3 := hbf 3 (by omega) (djbKey m.idPub) (by rw [hdjb]; omega)
  have hf4 := hbf 4 (by omega) m.inner hin
  have hf8 := hbf 8 (by omega) (kyberKey m.kyberCt) (by rw [hkyb]; omega)
  rw [hdjb] at hf2 hf3
  rw [hkyb] at hf8
  omega

private theorem whisper_inner_len_le_preKey_wire_a3 (m : PreKeyMessageFields) :
    (wireWhisper :: m.inner).length ≤ (wirePrekey :: m.bytes).length := by
  unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode bytesField
  simp only [List.length_cons, List.length_append]
  omega

private theorem preKey_lenOk_of_inner_a3 (m : PreKeyMessageFields) (hin : m.inner.length ≤ 1_002_030) :
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes ∧ shortCiphertext (wirePrekey :: m.bytes) = true ∧
    cliPqLenOk (wirePrekey :: m.bytes) = true ∧ m.inner.length + 2048 < 2 ^ 32 := by
  have hle := preKeyMsgFields_wire_len_le_a3 m (by omega)
  have hcap : stdinCapBytes = 1048576 := rfl
  refine ⟨by omega, by
    simp only [shortCiphertext, decide_eq_true_eq]
    omega, ?_, by omega⟩
  unfold cliPqLenOk shortCiphertext
  rw [bhDecodePreKeyMsgE_wirePrekey_kg]
  simp only [show (wirePrekey :: m.bytes).length < 2 ^ 32 by omega,
    show m.inner.length + 2048 < 2 ^ 32 by omega, decide_true, Bool.and_self]

/-! ### 4.2 Functional `liftKst` and `KeyInd` invariance lemmas -/

private def liftPrinEntry (e : SignalPqxdh.PrincipalEntry) : SignalPqxdh.PrincipalEntry :=
  { e with secIKA0 := clampScalar25519_32 e.secIKA0, secIKAsign := clampScalar25519_32 e.secIKAsign }

private def liftSpkEntry (e : SignalPqxdh.SpkBundleEntry) : SignalPqxdh.SpkBundleEntry :=
  { e with spkSk := clampScalar25519_32 e.spkSk }

private def liftOpkEntry (e : SignalPqxdh.OpkEntry) : SignalPqxdh.OpkEntry :=
  { e with opkSk := clampScalar25519_32 e.opkSk }

private def liftInitEntry {S : Setup} (e : SignalPqxdh.KeyIndInitiatorEntry S) :
    SignalPqxdh.KeyIndInitiatorEntry S := { e with hdr := shiftHdrUp e.hdr }

private def liftRespEntry {S : Setup} (e : SignalPqxdh.KeyIndRespEntry S) :
    SignalPqxdh.KeyIndRespEntry S := { e with hdr := shiftHdrUp e.hdr }

private def liftKst {S : Setup} (st : SignalPqxdh.KeyIndState S) : SignalPqxdh.KeyIndState S :=
  { st with
    principals := st.principals.map fun (idx, e) => (idx, liftPrinEntry e)
    spkBundles := st.spkBundles.map fun (idx, e) => (idx, liftSpkEntry e)
    opkEntries := st.opkEntries.map fun (idx, e) => (idx, liftOpkEntry e)
    sessions := st.sessions.map liftInitEntry
    respSessions := st.respSessions.map liftRespEntry
    seenKyberBaseKeys := st.seenKyberBaseKeys.map fun (k, pqId, sId, ek) =>
      (k, pqId + 1, sId + 1, ek) }

@[local simp] private theorem findHonestPrincipal_liftKst {S : Setup} (P : Primitives)
    (st : KeyIndState S) (ikB : SignalPqxdh.Bytes) :
    findHonestPrincipal P (liftKst st).principals ikB =
      (findHonestPrincipal P st.principals ikB).map fun (k, e) => (k, liftPrinEntry e) :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.principals

@[local simp] private theorem isHonestUncorruptedPeer_liftKst {S : Setup} (P : Primitives)
    (st : KeyIndState S) (ikB : SignalPqxdh.Bytes) :
    isHonestUncorruptedPeer P (liftKst st).principals ikB =
      isHonestUncorruptedPeer P st.principals ikB := by
  unfold isHonestUncorruptedPeer
  rw [findHonestPrincipal_liftKst]
  cases findHonestPrincipal P st.principals ikB with
  | none => rfl
  | some _ => rfl

@[local simp] private theorem liftKst_find?_principals {S : Setup} (st : KeyIndState S) (k : ℕ) :
    (liftKst st).principals.find? (fun (idx, _) => idx == k) =
      (st.principals.find? (fun (idx, _) => idx == k)).map fun (idx, e) => (idx, liftPrinEntry e) :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.principals

@[local simp] private theorem liftKst_find?_spkBundles {S : Setup} (st : KeyIndState S) (k : ℕ × ℕ) :
    (liftKst st).spkBundles.find? (fun (idx, _) => idx == k) =
      (st.spkBundles.find? (fun (idx, _) => idx == k)).map fun (idx, e) => (idx, liftSpkEntry e) :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.spkBundles

@[local simp] private theorem liftKst_find?_opkEntries {S : Setup} (st : KeyIndState S) (k : ℕ × ℕ × ℕ) :
    (liftKst st).opkEntries.find? (fun (idx, _) => idx == k) =
      (st.opkEntries.find? (fun (idx, _) => idx == k)).map fun (idx, e) => (idx, liftOpkEntry e) :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.opkEntries

@[local simp] private theorem liftKst_find?_sessions {S : Setup} (st : KeyIndState S) (sid : SessionId S) :
    (liftKst st).sessions.find? (fun e => e.sid == sid) =
      (st.sessions.find? (fun e => e.sid == sid)).map liftInitEntry :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.sessions

@[local simp] private theorem liftKst_find?_respSessions {S : Setup} (st : KeyIndState S) (sid : SessionId S) :
    (liftKst st).respSessions.find? (fun e => e.sid == sid) =
      (st.respSessions.find? (fun e => e.sid == sid)).map liftRespEntry :=
  list_find?_map_pred _ _ _ (fun _ => rfl) st.respSessions

@[local simp] private theorem liftKst_roCache {S : Setup} (st : KeyIndState S) :
    (liftKst st).roCache = st.roCache := rfl

@[local simp] private theorem liftKst_any_principals {S : Setup} (st : KeyIndState S) (k : ℕ) :
    (liftKst st).principals.any (fun (idx, _) => idx == k) = st.principals.any (fun (idx, _) => idx == k) := by
  simp [liftKst, List.any_map, Function.comp_def]

@[local simp] private theorem koskSenderOk_liftKst {S : Setup} (P : Primitives)
    (st : KeyIndState S) (pk : SignalPqxdh.Bytes) :
    koskSenderOk P (liftKst st).principals (liftKst st).advKeys pk =
      koskSenderOk P st.principals st.advKeys pk := by
  unfold koskSenderOk isGameIdKey
  rw [findHonestPrincipal_liftKst, Option.isSome_map]
  rfl

private theorem list_find?_map_key_upd {α β : Type} [BEq α] (l : List (α × β)) (k k' : α)
    (upd : β → β) :
    (l.map fun (idx, e) => if idx == k then (idx, upd e) else (idx, e)).find? (fun (idx, _) => idx == k') =
      (l.find? (fun (idx, _) => idx == k')).map fun (idx, e) =>
        if idx == k then (idx, upd e) else (idx, e) :=
  list_find?_map_pred _ _ _ (fun ⟨_, _⟩ => by
    dsimp only
    split_ifs
    · rfl
    · rfl) l

private theorem allTestedSessionsFresh_liftKst_gen {S : Setup} (P : Primitives)
    (checkSpk : Bool) (st : KeyIndState S) :
    ((liftKst st).sessions.all (fun s => !s.tested ||
        isKeyIndInitStillFresh P checkSpk (liftKst st).principals
          (liftKst st).spkBundles (liftKst st).respSessions s) &&
      (liftKst st).respSessions.all (fun r => !r.tested ||
        isKeyIndRespStillFresh P checkSpk (liftKst st).principals (liftKst st).spkBundles (liftKst st).sessions r)) =
    (st.sessions.all (fun s => !s.tested ||
        isKeyIndInitStillFresh P checkSpk st.principals st.spkBundles st.respSessions s) &&
      st.respSessions.all (fun r => !r.tested ||
        isKeyIndRespStillFresh P checkSpk st.principals st.spkBundles st.sessions r)) := by
  have hPeer : ∀ pk, isHonestUncorruptedPeer P (st.principals.map fun (idx, e) => (idx, liftPrinEntry e)) pk =
      isHonestUncorruptedPeer P st.principals pk := isHonestUncorruptedPeer_liftKst P st
  simp only [liftKst, List.all_map, Function.comp_def, isKeyIndInitStillFresh, isKeyIndRespStillFresh,
    keyIndInitCorruptionClause, isSpkRevealed, liftInitEntry, liftSpkEntry, List.any_map, hPeer]
  rfl

private theorem list_map_lift_upd {α : Type} (lift : α → α) (p : α → Bool) (upd : α → α)
    (hp : ∀ x, p (lift x) = p x) (hc : ∀ x, lift (upd x) = upd (lift x)) (l : List α) :
    (l.map lift).map (fun x => if p x then upd x else x) =
      (l.map (fun x => if p x then upd x else x)).map lift := by
  rw [List.map_map, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, hp]
  split_ifs
  · exact (hc x).symm
  · rfl

private def isLiftKiQ {S : Setup} : KeyIndQuery S → Bool
  | .testSession _ => true
  | .revealSpkSk _ _ => true
  | .corruptIK _ => true
  | .revealSessionKey _ => true
  | .registerKey _ => true
  | _ => false

private theorem pqxdhKeyIndImpl_liftKst {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (kst : KeyIndState S) (hq : isLiftKiQ q = true) :
    (pqxdhKeyIndImpl false S P q).run (liftKst kst) =
      (fun (r, st') => (translateKeyIndRUp r, liftKst st')) <$> (pqxdhKeyIndImpl false S P q).run kst := by
  have hset : ∀ {r : KeyIndResponse} {st' : KeyIndState S} (r' : KeyIndResponse) (st'' : KeyIndState S),
      r' = translateKeyIndRUp r → st'' = liftKst st' →
      ((set st'' >>= fun _ => pure r' : StateT _ ProbComp _).run (liftKst kst)) =
      (fun (a, b) => (translateKeyIndRUp a, liftKst b)) <$>
        ((set st' >>= fun _ => pure r : StateT _ ProbComp _).run kst) :=
    fun _ _ hr hst => by simp [hr, hst]
  cases q with
  | testSession sid =>
      have htest : isKeyIndSessionTestable (liftKst kst) sid = isKeyIndSessionTestable kst sid := by
        unfold isKeyIndSessionTestable
        simp only [liftKst_find?_sessions, liftKst_find?_respSessions]
        cases kst.sessions.find? (fun e => e.sid == sid) with
        | some _ => rfl
        | none =>
            cases kst.respSessions.find? (fun e => e.sid == sid) with
            | none => rfl
            | some _ => rfl
      simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind, htest]
      by_cases ht : (!isKeyIndSessionTestable kst sid) = true
      · simp [ht, translateKeyIndRUp]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, liftKst_find?_sessions, liftKst_find?_respSessions]
        cases kst.sessions.find? (fun e => e.sid == sid) with
        | some _ =>
            exact hset _ _ rfl (congrArg (fun l => { liftKst kst with sessions := l })
              (list_map_lift_upd liftInitEntry (·.sid == sid) (fun s => { s with tested := true })
                (fun _ => rfl) (fun _ => rfl) _))
        | none =>
            cases kst.respSessions.find? (fun e => e.sid == sid) with
            | none => simp [translateKeyIndRUp]
            | some _ =>
                exact hset _ _ rfl (congrArg (fun l => { liftKst kst with respSessions := l })
                  (list_map_lift_upd liftRespEntry (·.sid == sid) (fun s => { s with tested := true })
                    (fun _ => rfl) (fun _ => rfl) _))
  | revealSpkSk u j =>
      simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind, liftKst_find?_spkBundles]
      cases kst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
      | none => simp [translateKeyIndRUp]
      | some _ =>
          exact hset _ _ rfl (congrArg (fun l => { liftKst kst with spkBundles := l })
            (list_map_lift_upd (fun x : (Nat × Nat) × SpkBundleEntry => (x.1, liftSpkEntry x.2))
              (fun x => x.1 == (u.val, j.val)) (fun x => (x.1, { x.2 with revealed := true }))
              (fun _ => rfl) (fun _ => rfl) _))
  | corruptIK u =>
      simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind, liftKst_find?_principals]
      cases kst.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [translateKeyIndRUp]
      | some _ =>
          exact hset _ _ rfl (congrArg (fun l => { liftKst kst with principals := l })
            (list_map_lift_upd (fun x : Nat × PrincipalEntry => (x.1, liftPrinEntry x.2))
              (fun x => x.1 == u.val) (fun x => (x.1, { x.2 with corrupted := true }))
              (fun _ => rfl) (fun _ => rfl) _))
  | revealSessionKey sid =>
      simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind,
        liftKst_find?_sessions, liftKst_find?_respSessions]
      cases kst.sessions.find? (fun e => e.sid == sid) with
      | some _ =>
          simp only [Option.map_some, liftInitEntry]
          split_ifs
          · simp [translateKeyIndRUp]
          · exact hset _ _ rfl (congrArg (fun l => { liftKst kst with sessions := l })
              (list_map_lift_upd liftInitEntry (·.sid == sid) (fun s => { s with revealed := true })
                (fun _ => rfl) (fun _ => rfl) _))
      | none =>
          cases kst.respSessions.find? (fun e => e.sid == sid) with
          | none => simp [translateKeyIndRUp]
          | some _ =>
              simp only [Option.map_none, Option.map_some, liftRespEntry]
              split_ifs
              · simp [translateKeyIndRUp]
              · exact hset _ _ rfl (congrArg (fun l => { liftKst kst with respSessions := l })
                  (list_map_lift_upd liftRespEntry (·.sid == sid) (fun s => { s with revealed := true })
                    (fun _ => rfl) (fun _ => rfl) _))
  | registerKey sk =>
      simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind]
      rw [show (liftKst kst).advKeys = kst.advKeys from rfl]
      cases registerAdvKey P kst.advKeys sk with
      | none => simp [translateKeyIndRUp]
      | some _ => exact hset _ _ rfl rfl
  | _ => cases hq

/-! ### 4.3 Session, directory, and per-party scheme bridges (`initiateState`, `send`, `recv`) -/

private theorem wfPq_cliPqDirB0_a3 {S : Setup} {l : Nat} (W : PEParams)
    (bi : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    PqxdhPartyInSpecDomain W (cliPqxdhDirBobBeforeAccept bi sigs) := by
  have hcap := (honest_party_and_bundle_files_le_fileCap (W := W) (st := cliPqxdhDirBobBeforeAccept bi sigs)
    (b := { regId := 0#32, opk := none, spkId := 0#32, spkPub := bi.meB.idPriv, spkSig := sigs.1,
            kpkId := 0#32, kpkPub := bi.keysB.kpkPub, kpkSig := sigs.2, idPub := bi.meB.idPriv })
    (dir := "") (by rintro _ _ ⟨⟩) (by
      simp only [cliPqxdhDirBobBeforeAccept, List.mem_singleton, Prod.mk.injEq]
      rintro _ _ _ ⟨_, _, rfl⟩
      simp)).2
  refine ⟨by rintro _ _ ⟨⟩, fun f hf => ⟨Nat.lt_of_le_of_lt (hcap f.1 f.2 hf) (by decide), fun _ => hcap f.1 f.2 hf⟩,
    by simp [cliPqxdhDirBobBeforeAccept], ?_,
    by simp [cliPqxdhDirBobBeforeAccept], by simp [cliPqxdhDirBobBeforeAccept]⟩
  unfold cliPqxdhDirBobBeforeAccept
  cases bi.keysB.opk with
  | none => simp
  | some _ => simp

private theorem removeOpk_props_a3 (st : PqParty) (m : PreKeyMessageFields) :
    (removeOpk st m).party = st.party ∧ (removeOpk st m).me = st.me ∧
    (removeOpk st m).peerId = st.peerId ∧ (removeOpk st m).session = st.session ∧
    lastResortUses (removeOpk st m) = lastResortUses st := by
  unfold removeOpk
  cases m.opkId with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem cliPqDirB1_props_a3 {S : Setup} {l : Nat} (bi : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    let d1 := cliPqxdhDirBobAfterAccept bi sigs
    d1.party = .B ∧ d1.me = bi.meB ∧
    d1.peerId = some (bhIdKeyOf bi.hdr.ikAPk) ∧
    d1.session = none ∧ lastResortUses d1 ≤ 1 := by
  dsimp only [cliPqxdhDirBobAfterAccept]
  set m0 := bhExpectedPreKeyMsg bi.meA.regId bi.hdr []
  set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  obtain ⟨hp, hme, hpeer, hsess, hlr⟩ := removeOpk_props_a3 ((markKyberUsed d0 m0).getD d0) m0
  rw [hp, hme, hpeer, hsess, hlr]
  unfold markKyberUsed
  dsimp only [d0, cliPqxdhDirBobBeforeAccept]
  simp only [List.lookup]
  cases hk : (m0.kpkId == bi.keysB.kpkId) with
  | true => exact ⟨rfl, rfl, rfl, rfl, by simp [beq_iff_eq.mp hk, lastResortUses, fileCapBytes]⟩
  | false => exact ⟨rfl, rfl, rfl, rfl, by simp [lastResortUses]⟩

@[local simp] private theorem mut_exec_bind_a3 {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s =
      match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  rcases h : m s with ⟨_ | _, _⟩
  · simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]
    rfl
  · simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]

@[local simp] private theorem mut_exec_liftE_a3 {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by
  cases r with
  | ok _ => rfl
  | error _ => rfl

private theorem mut_exec_ops_a3 :
    (∀ {σ α : Type} (a : α) (s : σ), Mut.exec (pure a : Mut σ α) s = (.ok a, s)) ∧
    (∀ {σ α : Type} (e : SignalProtocolError) (s : σ), Mut.exec (throw e : Mut σ α) s = (.error e, s)) ∧
    (∀ {σ : Type} (s : σ), Mut.exec (get : Mut σ σ) s = (.ok s, s)) ∧
    (∀ {σ : Type} (s' s : σ), Mut.exec (set s' : Mut σ Unit) s = (.ok (), s')) ∧
    (∀ {σ : Type} (f : σ → σ) (s : σ), Mut.exec (modify f : Mut σ Unit) s = (.ok (), f s)) ∧
    (∀ {σ α : Type} (f : σ → α × σ) (s : σ), Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem messageEncrypt_ok_props_a3 (W : PEParams) (addrs : Option Bytes) (m r : Bytes)
    (s s' : SessionState Bytes) (msg : SignalMessage)
    (h : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W) addrs m r s = (.ok msg, s')) :
    s'.sessionVersion = s.sessionVersion ∧ s'.localIdentity = s.localIdentity ∧
    s'.remoteIdentity = s.remoteIdentity ∧ s'.pendingPreKey = s.pendingPreKey ∧
    msg.serialized ≠ [] ∧ msg.serialized.head? ≠ some wirePrekey := by
  obtain ⟨hpure, hthrow, hget, hset, _, hmodg⟩ := mut_exec_ops_a3
  unfold SessionState.messageEncrypt at h
  cases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState s with
  | mk res1 taken =>
      rw [hfrom] at h
      cases res1 with
      | error _ => simp at h
      | ok otr =>
          dsimp only at h
          have htaken : taken.sessionVersion = s.sessionVersion ∧ taken.localIdentity = s.localIdentity ∧
              taken.remoteIdentity = s.remoteIdentity ∧ taken.pendingPreKey = s.pendingPreKey := by
            unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hfrom
            cases hs : s.senderChain with
            | none => simp [hs, hget, hthrow] at hfrom
            | some _ =>
                simp only [mut_exec_bind_a3, hget, hs, hmodg] at hfrom
                split at hfrom
                · simp [hthrow] at hfrom
                · cases hr : s.remoteIdentity with
                  | none => simp [hr, hthrow] at hfrom
                  | some _ =>
                      rcases Prod.mk.inj (by simpa only [hr, hpure] using hfrom) with ⟨_, rfl⟩
                      exact ⟨rfl, rfl, rfl, rfl⟩
          cases henc : Mut.exec
              (OutgoingTripleRatchet.encrypt W.C protoSignalCodec
                (pqxdhSpqrSession W) m (s.encryptAddresses addrs) r) otr with
          | mk res2 otr' =>
              rw [henc] at h
              cases res2 with
              | error _ => simp at h
              | ok msg' =>
                  simp only [Prod.mk.injEq, Except.ok.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hser : ∃ v rest, msg'.serialized = versionByte v :: rest := by
                    unfold OutgoingTripleRatchet.encrypt at henc
                    simp only [mut_exec_bind_a3, hget] at henc
                    cases hpan : (pqxdhSpqrSession W).sendPanics otr.pqrState r with
                    | true => simp [hpan, hthrow] at henc
                    | false =>
                        simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
                        cases hsp : (pqxdhSpqrSession W).send otr.pqrState r with
                        | none => simp [hsp, hthrow] at henc
                        | some _ =>
                            simp only [hsp, mut_exec_bind_a3] at henc
                            cases hck : otr.senderChainKey.nextChainKey W.C.F with
                            | error _ => simp [hck] at henc
                            | ok _ =>
                                simp only [hck, mut_exec_liftE_a3, hset, hpure, Prod.mk.injEq, Except.ok.injEq] at henc
                                rcases henc with ⟨rfl, _⟩
                                exact ⟨otr.sessionVersion, _, rfl⟩
                  rcases hser with ⟨v, rest, hser⟩
                  exact ⟨htaken.1, htaken.2.1, htaken.2.2.1, htaken.2.2.2, by simp [hser], fun heq =>
                    (by decide : ∀ b : BitVec 8, versionByte b ≠ wirePrekey) v
                      (Option.some.inj (by simpa [hser] using heq))⟩

private theorem tryDecryptFromRecord_ok_props_a3 (W : PEParams) (exp : Option Bytes)
    (msg : SignalMessage) (ty : MessageType) (rc : BitVec 256)
    (s s' : SessionState Bytes) (pt : Bytes)
    (h : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) exp msg ty rc s = (.ok pt, s')) :
    s'.sessionVersion = s.sessionVersion ∧ s'.localIdentity = s.localIdentity ∧
    s'.remoteIdentity = s.remoteIdentity ∧ s'.pendingPreKey = false := by
  obtain ⟨hpure, hthrow, hget, _, hmod, hmodg⟩ := mut_exec_ops_a3
  unfold SessionState.tryDecryptFromRecord at h
  split_ifs at h
  · simp at h
  cases hdec : Mut.exec (SessionState.tryDecryptWithState W.C (pqxdhSpqrSession W) exp msg ty rc) s with
  | mk res upd =>
      rw [hdec] at h
      cases res with
      | error _ => simp at h
      | ok _ =>
          rcases Prod.mk.inj h with ⟨_, rfl⟩
          unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
            SessionState.takeRatchetState SessionState.takePqRatchetState at hdec
          simp only [mut_exec_bind_a3, hget, hmodg] at hdec
          cases hrem : s.remoteIdentity with
          | none => simp [hrem, hthrow] at hdec
          | some _ =>
              simp only [hrem, hpure] at hdec
              cases htr : Mut.exec (TripleRatchet.decrypt W.C (pqxdhSpqrSession W) exp msg ty rc) _ with
              | mk res2 _ =>
                  rw [htr] at hdec
                  cases res2 with
                  | error _ => simp at hdec
                  | ok _ =>
                      rcases Prod.mk.inj (by simpa only [mut_exec_liftE_a3, hmod] using hdec) with ⟨_, rfl⟩
                      exact ⟨rfl, rfl, rfl, rfl⟩

private def InitAProps (hdr : HandshakeHdr) (idB : SignalPqxdh.Bytes) (regIdA : BitVec 32)
    (aliceAcked : Bool) (xA₀ : RecordExtras) (gA : GhostState Bytes) : Prop :=
  gA.party = .A ∧ gA.session.pendingPreKey = !aliceAcked ∧ gA.session.sessionVersion = 4 ∧
  gA.session.localIdentity = bhIdKeyOf hdr.ikAPk ∧ gA.session.remoteIdentity = some (bhIdKeyOf idB) ∧
  xA₀.localRegistrationId = regIdA ∧
  xA₀.pending.preKeyId = hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) ∧
  xA₀.pending.signedPreKeyId = BitVec.ofNat 32 hdr.spkId.toNat ∧
  xA₀.pending.baseKey = ⟨u8Vec 32 hdr.ekAPk⟩ ∧
  xA₀.kyber = some { preKeyId := BitVec.ofNat 32 hdr.pqspkId.toNat
                     ciphertext := kyberKey (u8Vec kyberCtLen hdr.kemCt) }

private theorem initiateState_keygen_equiv_a3 (hP : CryptoWellFormedPrimitivesδ P_a3)
    (secIKA0 : SignalPqxdh.Bytes) (hsec_len : secIKA0.length = 32)
    (regIdA₁ regIdA₀ regIdB₁ regIdB₀ : BitVec 32) (idB spkB pqspkB : SignalPqxdh.Bytes)
    (hidB_len : idB.length = 32) (hspkB_len : spkB.length = 32) (hpq_len : pqspkB.length = 1568)
    (spkSig₁ kpkSig₁ spkSig₀ kpkSig₀ : List.Vector (BitVec 8) 64)
    (hsig₁_spk : P_a3.sigVerify idB (encodeEC spkB) (vecU8 spkSig₁) = true)
    (hsig₁_kpk : P_a3.sigVerify idB (encodeKEM pqspkB) (vecU8 kpkSig₁) = true)
    (hsig₀_spk : P_a3.sigVerify idB (encodeEC spkB) (vecU8 spkSig₀) = true)
    (hsig₀_kpk : P_a3.sigVerify idB (encodeKEM pqspkB) (vecU8 kpkSig₀) = true)
    (opk₀ : Option (UInt32 × SignalPqxdh.Bytes))
    (t_init : List.Vector (BitVec 8) 160) (t_dr : List.Vector (BitVec 8) 32)
    (hdr₀ : HandshakeHdr) (hhdr_ik : hdr₀.ikAPk = P_a3.x25519Base secIKA0)
    (hhdr_ek : hdr₀.ekAPk = P_a3.x25519Base (tapeEkASk t_init))
    (hhdr_spk : hdr₀.spkId = 0) (hhdr_pq : hdr₀.pqspkId = 0) (hhdr_opk : hdr₀.opkId? = opk₀.map Prod.fst)
    (hhdr_ct : ∃ ss, P_a3.kemEncaps pqspkB (tapeKemCoins t_init) = some (ss, hdr₀.kemCt)) :
    let meA₁ : LocalIdentity := ⟨u8Vec 32 (clampScalar25519_32 secIKA0), regIdA₁⟩
    let meA₀ : LocalIdentity := ⟨u8Vec 32 secIKA0, regIdA₀⟩
    let b₁ : PreKeyBundleFields :=
      { idPub := u8Vec 32 idB, regId := regIdB₁, spkId := 1#32, spkPub := u8Vec 32 spkB,
        spkSig := spkSig₁, kpkId := 1#32, kpkPub := u8Vec 1568 pqspkB, kpkSig := kpkSig₁,
        opk := opk₀.map fun (id, pk) => ((id + 1).toBitVec, u8Vec 32 pk) }
    let b₀ : PreKeyBundleFields :=
      { idPub := u8Vec 32 idB, regId := regIdB₀, spkId := 0#32, spkPub := u8Vec 32 spkB,
        spkSig := spkSig₀, kpkId := 0#32, kpkPub := u8Vec 1568 pqspkB, kpkSig := kpkSig₀,
        opk := opk₀.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk) }
    let t := appendInitiateTape t_init t_dr
    (initiateState X_a3 realPEParams .A meA₁ b₁ t = none ∧ initiateState X_a3 realPEParams .A meA₀ b₀ t = none) ∨
    (∃ xA₀ gA,
      initiateState X_a3 realPEParams .A meA₁ b₁ t = some (keygenExtrasA regIdA₁ regIdB₁ (shiftHdrUp hdr₀), gA) ∧
      initiateState X_a3 realPEParams .A meA₀ b₀ t = some (xA₀, gA) ∧
      InitAProps hdr₀ idB regIdA₀ false xA₀ gA) := by
  intro meA₁ meA₀ b₁ b₀ t
  have hkp : keyPairOf realPEParams.C meA₁.idPriv = keyPairOf realPEParams.C meA₀.idPriv := by
    simp only [meA₁, meA₀, u8Vec_clampScalar25519_32_a3 secIKA0 hsec_len]
    exact keyPairOf_clampScalar_a3 realPEParams.C (u8Vec 32 secIKA0)
  have h_idA_pk : (keyPairOf realPEParams.C meA₀.idPriv).publicKey = ⟨u8Vec 32 hdr₀.ikAPk⟩ := hhdr_ik.symm ▸ rfl
  have hkem_app : vecU8 (initiateKemCoins t) = tapeKemCoins t_init :=
    congrArg (toU8 ∘ List.Vector.toList) (List.Vector.ext fun i => by
      dsimp only [initiateKemCoins, tapeKemCoins, t, appendInitiateTape]
      rw [List.Vector.get_ofFn, List.Vector.get_ofFn]
      simp only [List.Vector.get, List.get_eq_getElem, Fin.val_cast]
      exact List.getElem_append_left (by
        have : t_init.toList.length = 160 := t_init.2
        have := i.isLt
        omega))
  have hek_app : toU8 (t.toList.take 32) = tapeEkASk t_init := by
    simp [t, appendInitiateTape, tapeEkASk, List.take_append_of_le_length]
  rcases hhdr_ct with ⟨ss₀, hkem₀⟩
  have hinitKeys :
      (SignalPqxdh.Model.initiateKeys P_a3 (initiateInput realPEParams meA₁ b₁ t) = none ∧
       SignalPqxdh.Model.initiateKeys P_a3 (initiateInput realPEParams meA₀ b₀ t) = none) ∨
      (∃ dk,
        SignalPqxdh.Model.initiateKeys P_a3 (initiateInput realPEParams meA₁ b₁ t) = some (dk, shiftHdrUp hdr₀) ∧
        SignalPqxdh.Model.initiateKeys P_a3 (initiateInput realPEParams meA₀ b₀ t) = some (dk, hdr₀)) := by
    unfold SignalPqxdh.Model.initiateKeys initiateInput
    rw [hkp]
    dsimp only [b₁, b₀]
    rw [vecU8_u8Vec_of_len hidB_len, vecU8_u8Vec_of_len hspkB_len, vecU8_u8Vec_of_len hpq_len,
      hsig₁_spk, hsig₁_kpk, hsig₀_spk, hsig₀_kpk, hkem_app, hek_app, hkem₀]
    simp only [guard, Option.pure_def, Bind.bind, Option.bind_some, Option.map_map, Function.comp_def, ↓reduceIte]
    split
    · split
      · split
        · split
          · simp only [Option.bind_some]
            have hik_eq : vecU8 (keyPairOf realPEParams.C meA₀.idPriv).publicKey.bytes = hdr₀.ikAPk := by
              rw [h_idA_pk, vecU8_u8Vec_of_len (hhdr_ik ▸ hP.x25519Base_len _)]
            have hopk_ids : (opk₀.map fun x => u32 (x.1 + 1).toBitVec) = hdr₀.opkId?.map (· + 1) ∧
                (opk₀.map fun x => u32 (BitVec.ofNat 32 x.1.toNat)) = hdr₀.opkId? := by
              rw [hhdr_opk]
              cases opk₀ with
              | none => exact ⟨rfl, rfl⟩
              | some _ => exact ⟨rfl, congrArg some (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [u32])))⟩
            cases hdr₀ with
            | mk ik ek spk opk pq ct =>
                dsimp only [shiftHdrUp] at hik_eq hhdr_ek hhdr_spk hhdr_pq hopk_ids ⊢
                subst hhdr_spk hhdr_pq
                rw [hik_eq, ← hhdr_ek, hopk_ids.1, hopk_ids.2]
                exact Or.inr ⟨_, rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  unfold initiateState
  rw [show modelPrims X_a3 realPEParams = P_a3 from rfl]
  rcases hinitKeys with ⟨hn1, hn0⟩ | ⟨dk, hs1, hs0⟩
  · exact Or.inl ⟨by rw [hn1], by rw [hn0]⟩
  · rw [hs1, hs0]
    dsimp only
    rw [hkp]
    cases hsess : initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C meA₀.idPriv).publicKey⟩ ⟨⟨b₀.idPub⟩⟩ ⟨b₀.spkPub⟩
        (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
        (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) with
    | error _ => exact Or.inl ⟨rfl, rfl⟩
    | ok st =>
        have hst_props : st.sessionVersion = 4 ∧
            st.localIdentity = ⟨(keyPairOf realPEParams.C meA₀.idPriv).publicKey⟩ ∧
            st.remoteIdentity = some ⟨⟨b₀.idPub⟩⟩ := by
          unfold initializeInitiatorSession at hsess
          cases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b₀.spkPub⟩
              (KeyPair.generate realPEParams.C (bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
          | error _ => simp [hrc, bind, Except.bind] at hsess
          | ok _ =>
              simp only [hrc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hsess
              exact hsess ▸ ⟨rfl, rfl, rfl⟩
        have hx1 : initiatorRecordExtras meA₁ b₁
            ⟨u8Vec 32 (shiftHdrUp hdr₀).ekAPk⟩ (u8Vec 1568 (shiftHdrUp hdr₀).kemCt) =
            keygenExtrasA regIdA₁ regIdB₁ (shiftHdrUp hdr₀) := by
          simp only [initiatorRecordExtras, keygenExtrasA, meA₁, b₁, shiftHdrUp, hhdr_opk, hhdr_spk, hhdr_pq,
            Option.map_map, Function.comp_def]
          cases opk₀ with
          | none => rfl
          | some _ =>
              simp only [Option.map_some]
              congr 3
              exact BitVec.eq_of_toNat_eq (by simp)
        refine Or.inr ⟨_, ⟨.A, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩, by rw [hx1], rfl,
          rfl, rfl, hst_props.1, (hst_props.2.1.trans (congrArg IdentityKey.mk h_idA_pk)),
          hst_props.2.2, rfl, by simp [initiatorRecordExtras, b₀, hhdr_opk, Option.map_map, Function.comp_def],
          by simp [initiatorRecordExtras, b₀, hhdr_spk], rfl,
          by simp [initiatorRecordExtras, b₀, hhdr_pq, kyberCtLen]⟩

private theorem recvPrekeyState_keygen_equiv_a3 {S : Setup} {l : Nat}
    (bi₂ : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (randRegIdA randRegIdB : BitVec 32)
    (hspk0 : bi₂.hdr.spkId = 0) (hpq0 : bi₂.hdr.pqspkId = 0)
    (hkeysSpk0 : bi₂.keysB.spkId = 0#32) (hkeysKpk0 : bi₂.keysB.kpkId = 0#32)
    (hopkMatch : bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = bi₂.keysB.opk.map Prod.fst)
    (hopkLt : ∀ i sk, bi₂.keysB.opk = some (i, sk) → i.toNat < 100)
    (stB₁ : PqParty) (hp₁ : stB₁.party = .B) (hme₁ : stB₁.me = ⟨clampScalar bi₂.meB.idPriv, randRegIdB⟩)
    (hpeer₁ : stB₁.peerId = some (bhIdKeyOf bi₂.hdr.ikAPk)) (hsess₁ : stB₁.session = none)
    (hsigned₁ : stB₁.signed = [(1#32, ⟨clampScalar bi₂.keysB.spkPriv, sigs.1, 0#64⟩)])
    (honeTime₁ : stB₁.oneTime = match bi₂.keysB.opk with
      | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (clampScalar sk))]
      | none => [])
    (hkot₁ : stB₁.kyberOneTime = [])
    (hklr₁ : stB₁.kyberLastResort = [(1#32, ⟨bi₂.keysB.kpkPub, bi₂.keysB.kpkSec, sigs.2, 0#64⟩, [])])
    (inner : Bytes) (rc : BitVec 256) :
    let d0 := cliPqxdhDirBobBeforeAccept bi₂ sigs
    let hdr₁ := shiftHdrUp bi₂.hdr
    let m₁ := bhExpectedPreKeyMsg randRegIdA hdr₁ inner
    let m₀ := bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr inner
    (pqRecvPrekeyModel X_a3 realPEParams stB₁ m₁ rc = none ∧
     pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc = none) ∨
    (pqRecvPrekeyModel X_a3 realPEParams stB₁ m₁ rc = some none ∧
     pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc = some none) ∨
    (∃ stB₁' stB₀' xB₀ gB pt,
      pqRecvPrekeyModel X_a3 realPEParams stB₁ m₁ rc = some (some (stB₁', pt)) ∧
      pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc = some (some (stB₀', pt)) ∧
      stB₁'.party = .B ∧ stB₁'.peerId = some (bhIdKeyOf bi₂.hdr.ikAPk) ∧
      stB₁'.session = some (keygenExtrasB randRegIdB m₁.regId hdr₁, gB) ∧
      stB₀' = { cliPqxdhDirBobAfterAccept bi₂ sigs with session := some (xB₀, gB) } ∧
      gB.party = .B ∧ gB.session.pendingPreKey = false ∧ gB.session.sessionVersion = 4 ∧
      gB.session.remoteIdentity = some (bhIdKeyOf bi₂.hdr.ikAPk) ∧
      xB₀.aliceBaseKey = djbKey (u8Vec 32 bi₂.hdr.ekAPk)) := by
  intro d0 hdr₁ m₁ m₀
  have hm₁_spk : m₁.spkId = 1#32 := by simp [m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, hspk0]
  have hm₁_kpk : m₁.kpkId = 1#32 := by simp [m₁, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, hpq0]
  have hm₀_spk : m₀.spkId = 0#32 := by simp [m₀, bhExpectedPreKeyMsg, hspk0]
  have hm₀_kpk : m₀.kpkId = 0#32 := by simp [m₀, bhExpectedPreKeyMsg, hpq0]
  have hm_opk : m₁.opkId = bi₂.keysB.opk.map (fun (i, _) => BitVec.ofNat 32 (i.toNat + 1)) ∧
      m₀.opkId = bi₂.keysB.opk.map Prod.fst := by
    cases hopk : bi₂.keysB.opk with
    | none =>
        cases h : bi₂.hdr.opkId? with
        | some _ => simp [h, hopk] at hopkMatch
        | none => simp [m₁, m₀, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, h]
    | some p =>
        cases h : bi₂.hdr.opkId? with
        | none => simp [h, hopk] at hopkMatch
        | some id0 =>
            have hilt := hopkLt p.1 p.2 hopk
            simp only [h, hopk, Option.map_some, Option.some.injEq] at hopkMatch
            have hid0 : id0.toNat = p.1.toNat := by
              have := congrArg BitVec.toNat hopkMatch
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt32.toNat_lt id0)] at this
            simp only [m₁, m₀, bhExpectedPreKeyMsg, hdr₁, shiftHdrUp, h, Option.map_some, hopkMatch]
            exact ⟨congrArg some (BitVec.eq_of_toNat_eq (by rw [u32_add_one_toNat_a3 (by omega), hid0])), trivial⟩
  have hpk₁ : preKeysNamedBy stB₁ m₁ =
      some { spkId := 1#32, spkPriv := clampScalar bi₂.keysB.spkPriv,
             kpkId := 1#32, kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec,
             opk := bi₂.keysB.opk.map fun (i, sk) => (BitVec.ofNat 32 (i.toNat + 1), clampScalar sk) } := by
    unfold preKeysNamedBy
    rw [hsigned₁, hkot₁, hklr₁, honeTime₁, hm₁_spk, hm₁_kpk, hm_opk.1]
    cases bi₂.keysB.opk with
    | none => simp
    | some _ => simp [List.lookup]
  have hpk₀ : preKeysNamedBy d0 m₀ =
      some { spkId := 0#32, spkPriv := bi₂.keysB.spkPriv, kpkId := 0#32,
             kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec, opk := bi₂.keysB.opk } := by
    unfold preKeysNamedBy
    dsimp only [d0, cliPqxdhDirBobBeforeAccept]
    rw [hkeysSpk0, hkeysKpk0, hm₀_spk, hm₀_kpk, hm_opk.2]
    cases bi₂.keysB.opk with
    | none => simp
    | some _ => simp [List.lookup]
  have hacc : SignalPqxdh.Model.acceptKeys (modelPrims X_a3 realPEParams)
        (acceptInput realPEParams stB₁.me
          { spkId := 1#32, spkPriv := clampScalar bi₂.keysB.spkPriv,
            kpkId := 1#32, kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec,
            opk := bi₂.keysB.opk.map fun (i, sk) => (BitVec.ofNat 32 (i.toNat + 1), clampScalar sk) } m₁) =
      SignalPqxdh.Model.acceptKeys (modelPrims X_a3 realPEParams)
        (acceptInput realPEParams d0.me
          { spkId := 0#32, spkPriv := bi₂.keysB.spkPriv, kpkId := 0#32,
            kpkPub := bi₂.keysB.kpkPub, kpkSec := bi₂.keysB.kpkSec, opk := bi₂.keysB.opk } m₀) := by
    unfold SignalPqxdh.Model.acceptKeys acceptInput
    rw [hme₁, hm_opk.1, hm_opk.2]
    dsimp only [d0, cliPqxdhDirBobBeforeAccept]
    rw [keyPairOf_clampScalar_a3, keyPairOf_clampScalar_a3]
    cases bi₂.keysB.opk with
    | none => rfl
    | some _ =>
        simp only [Option.map_some, ↓reduceIte, keyPairOf_clampScalar_a3]
        rfl
  have hmk_lr : ∀ (st : PqParty) (m : PreKeyMessageFields) (kid : BitVec 32),
      st.kyberOneTime = [] →
      st.kyberLastResort = [(kid, ⟨bi₂.keysB.kpkPub, bi₂.keysB.kpkSec, sigs.2, 0#64⟩, [])] →
      m.kpkId = kid →
      markKyberUsed st m = some { st with
        kyberLastResort := [(kid, ⟨bi₂.keysB.kpkPub, bi₂.keysB.kpkSec, sigs.2, 0#64⟩, [(m.spkId, m.baseKey)])] } := by
    intro st m kid hkot hklr hk
    unfold markKyberUsed
    rw [hkot, hklr, hk]
    simp [fileCapBytes]
  have hmk₁ := hmk_lr stB₁ m₁ 1#32 hkot₁ hklr₁ hm₁_kpk
  have hmk₀ := hmk_lr d0 m₀ 0#32 rfl (by simp [d0, cliPqxdhDirBobBeforeAccept, hkeysKpk0]) hm₀_kpk
  have hmk₀_after := hmk_lr d0 (bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr []) 0#32 rfl
    (by simp [d0, cliPqxdhDirBobBeforeAccept, hkeysKpk0]) (by simp [bhExpectedPreKeyMsg, hpq0])
  unfold pqRecvPrekeyModel
  rw [show m₁.inner = inner from rfl, show m₀.inner = inner from rfl]
  cases htry : SignalMessage.tryFrom protoSignalCodec inner with
  | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ok msg =>
      dsimp only
      rw [show m₁.idPub = u8Vec 32 hdr₁.ikAPk from rfl, show m₀.idPub = u8Vec 32 bi₂.hdr.ikAPk from rfl,
        show stB₁.trusts { publicKey := { bytes := u8Vec 32 hdr₁.ikAPk } } = true by
          simp [PqParty.trusts, hpeer₁, bhIdKeyOf, hdr₁, shiftHdrUp],
        show d0.trusts { publicKey := { bytes := u8Vec 32 bi₂.hdr.ikAPk } } = true by
          simp [PqParty.trusts, d0, cliPqxdhDirBobBeforeAccept, bhIdKeyOf],
        hsess₁, show d0.session = none from rfl, hpk₁, hpk₀]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, recvPrekeyState,
        show m₁.inner = inner from rfl, show m₀.inner = inner from rfl, htry,
        hm₁_spk, hm₁_kpk, hm₀_spk, hm₀_kpk, ne_eq, not_true_eq_false, or_self, hacc]
      cases SignalPqxdh.Model.acceptKeys (modelPrims X_a3 realPEParams) _ with
      | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | some dk =>
          dsimp only
          rw [hp₁, hme₁, keyPairOf_clampScalar_a3, keyPairOf_clampScalar_a3,
            show d0.party = .B from rfl, show d0.me = bi₂.meB from rfl, show m₁.idPub = m₀.idPub from rfl]
          cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParams realPEParams).expectedAddrs .B) msg .preKey rc _ with
          | mk res st =>
              cases res with
              | error e =>
                  cases e with
                  | panic => exact Or.inl ⟨rfl, rfl⟩
                  | _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | ok pt =>
                  obtain ⟨hver, _, hrem, hpend⟩ := tryDecryptFromRecord_ok_props_a3 realPEParams _ _ _ _ _ _ _ hdec
                  simp only [hmk₁, hmk₀]
                  exact Or.inr (Or.inr ⟨_, _, _, ⟨.B, st, 1, [1]⟩, pt, rfl, rfl,
                    (removeOpk_props_a3 _ m₁).1.trans hp₁, rfl, rfl, by
                      unfold cliPqxdhDirBobAfterAccept
                      dsimp only
                      rw [hmk₀_after]
                      dsimp only [Option.getD_some, m₀, bhExpectedPreKeyMsg]
                      congr 1
                      unfold removeOpk
                      cases bi₂.hdr.opkId? with
                      | none => rfl
                      | some _ => rfl,
                    rfl, hpend, hver, hrem, rfl⟩)

/-! ### 4.3b Per-party `send`, `receive`, and `corrupt` bridges (`PartyInvA`, `PartyInvB`) -/

private structure PartyInvA {S : Setup} {l : Nat} (bi₂ : ModelDriverInstance S l) (wm : WkgInstMeta)
    (s₁ : KgModPartyState) (s₂ : BinState) : Prop where
  hp₁ : s₁.bin.party = .A
  hp₂ : s₂.party = .A
  hep : s₁.bin.epochs = s₂.epochs
  hbody : ∃ xA₀ gA,
    s₁.pq.party = .A ∧ s₁.pq.peerId = some (bhIdKeyOf bi₂.idBBytes) ∧
    s₁.pq.session = some (keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1, gA) ∧
    s₁.bin.bytes = encodeRecordUnderExtras (fun _ => keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1) gA ∧
    s₂.bytes = encodeRecordUnderExtras (fun _ => xA₀) gA ∧
    PqxdhPartyInSpecDomain realPEParams { cliPqDirA bi₂ with session := some (xA₀, gA) } ∧
    InitAProps bi₂.hdr bi₂.idBBytes bi₂.meA.regId wm.aliceAcked xA₀ gA

private structure PartyInvB {S : Setup} {l : Nat} (bi₂ : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (wm : WkgInstMeta) (bobAcc : Bool) (s₁ : KgModPartyState) (s₂ : BinState) : Prop where
  hp₁ : s₁.bin.party = .B
  hp₂ : s₂.party = .B
  hep : s₁.bin.epochs = s₂.epochs
  hbody :
    (bobAcc = false ∧ s₁.bin.bytes = [] ∧ s₂.bytes = [] ∧ s₂.epochs = { epoch := 0, chains := [] } ∧
      s₁.pq.party = .B ∧ s₁.pq.me = ⟨clampScalar bi₂.meB.idPriv, wm.randRegIdB⟩ ∧
      s₁.pq.peerId = some (bhIdKeyOf bi₂.hdr.ikAPk) ∧ s₁.pq.session = none ∧
      s₁.pq.signed = [(1#32, ⟨clampScalar bi₂.keysB.spkPriv, sigs.1, 0#64⟩)] ∧
      s₁.pq.oneTime = (match bi₂.keysB.opk with
        | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (clampScalar sk))]
        | none => []) ∧
      s₁.pq.kyberOneTime = [] ∧
      s₁.pq.kyberLastResort = [(1#32, ⟨bi₂.keysB.kpkPub, bi₂.keysB.kpkSec, sigs.2, 0#64⟩, [])]) ∨
    (bobAcc = true ∧ 0 < s₂.epochs.epoch ∧ ∃ xB₀ gB,
      s₁.pq.party = .B ∧ s₁.pq.peerId = some (bhIdKeyOf bi₂.hdr.ikAPk) ∧
      s₁.pq.session = some (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1, gB) ∧
      s₁.bin.bytes = encodeRecordUnderExtras (fun _ => keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) gB ∧
      s₂.bytes = encodeRecordUnderExtras (fun _ => xB₀) gB ∧
      PqxdhPartyInSpecDomain realPEParams
        { cliPqxdhDirBobAfterAccept bi₂ sigs with session := some (xB₀, gB) } ∧
      gB.party = .B ∧ gB.session.pendingPreKey = false ∧ gB.session.sessionVersion = 4 ∧
      gB.session.remoteIdentity = some (bhIdKeyOf bi₂.hdr.ikAPk) ∧
      xB₀.aliceBaseKey = djbKey (u8Vec 32 bi₂.hdr.ekAPk))

private theorem cliPqRecv_inputs_eq_a3 (W : PEParams) (d : PqParty) (P : Party) (hp : d.party = P)
    (s : Option (RecordExtras × GhostState Bytes)) (hs : s = none → d.session = none)
    (c : Bytes) (rc : BitVec 256) :
    cliPqInputs W d
        (match s with
         | some (x, g) => encodeRecordUnderExtras (fun _ => x) g
         | none => [])
        (.recv (partyAddress P.other)) [] (keyToBytes32 rc) c =
      pqRecvInputs W
        (match s with
         | some xg => { d with session := some xg }
         | none => d) c rc := by
  unfold cliPqInputs pqRecvInputs pqInputs
  cases s with
  | none =>
      have hraw : cliPqDirRaw W d [] = encodeDir W { d with session := none } :=
        cliPqDirRawSpec_nil_eq_encodeDir W d
      have hds : { d with session := none } = d := by
        cases d
        simp only [PqParty.mk.injEq, true_and, and_true]
        exact (hs rfl).symm
      rw [hraw, hds, hp]
  | some xg =>
      have hraw : cliPqDirRaw W d (encodeRecordUnderExtras (fun _ => xg.1) xg.2) =
          encodeDir W { d with session := some xg } := cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d xg.1 xg.2
      rw [hraw, hp]

private abbrev RecvOut (l : ℕ) {α : Type} (x : α × ℕ × ℕ × Bytes) : α × ℕ × ℕ × Plain l :=
  (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)

private def RcvRel {S : Setup} {l : Nat} (run₀ : CliRun) (X : UnreachedPqxdhPrimitives)
    (bi₂ : ModelDriverInstance S l) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (wm : WkgInstMeta) (s₁ : KgModPartyState) (s₂ : BinState) (c₁ c₂ : Bytes)
    (Post : KgModPartyState → BinState → Nat → Nat → Plain l → Prop) (rc : BitVec 256) : Prop :=
  (kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c₁ rc = none ∧
   cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c₂ rc = none) ∨
  (∃ s₁' s₂' t idx pt,
    kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c₁ rc = some (s₁', t, idx, pt) ∧
    cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c₂ rc = some (s₂', t, idx, pt) ∧
    Post s₁' s₂' t idx pt)

section PartyBridges

variable {S : Setup} {l : Nat} {run₀ : CliRun} {X : UnreachedPqxdhPrimitives}
  {bi₂ : ModelDriverInstance S l}
  {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {wm : WkgInstMeta}

@[local simp] private theorem cliKeygenLenOk_eq_a3 (c : Bytes) : cliKeygenLenOk c = cliPqLenOk c := rfl

@[local simp] private theorem bhWireInnerBytes_whisper_a3 (body : Bytes) :
    bhWireInnerBytes (wireWhisper :: body) = some body := by
  simp [bhWireInnerBytes, bhDecodePreKeyMsgE_wireWhisper]

@[local simp] private theorem bhMalformedPreKeyForBob_whisper_a3 (b : Bool) (hdr : HandshakeHdr) (body : Bytes) :
    bhMalformedPreKeyForBob b hdr (wireWhisper :: body) = false := by
  unfold bhMalformedPreKeyForBob
  rw [bhDecodePreKeyMsgE_wireWhisper]
  simp [wireWhisper, wirePrekey]

private theorem plain_len_bounds_a3 {m : Bytes} (hm : m.length ≤ maxPlaintextBytes) :
    ¬(m.length > stdinCapBytes) ∧ ¬(m.length > maxPlaintextBytes) ∧ m.length < 2 ^ 32 := by
  dsimp only [stdinCapBytes, maxPlaintextBytes] at hm ⊢
  omega

private theorem kgModSend_session_core (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (d : PqParty) (P : Party) (hp : d.party = P) (x₁ x₀ : RecordExtras) (g : GhostState Bytes)
    (idPeer : IdentityKey) (s₁ : KgModPartyState) (s₂ : BinState) (hp₁ : s₁.bin.party = P)
    (hp₂ : s₂.party = P) (hpq_sess : s₁.pq.session = some (x₁, g))
    (hpq_peer : s₁.pq.peerId = some idPeer) (hd_peer : d.peerId = some idPeer)
    (hbytes₂ : s₂.bytes = encodeRecordUnderExtras (fun _ => x₀) g)
    (hwf : PqxdhPartyInSpecDomain realPEParams { d with session := some (x₀, g) })
    (hlr : lastResortUses d < 2 ^ 25) (hg_rem : g.session.remoteIdentity = some idPeer)
    (m : Bytes) (hm : m.length ≤ maxPlaintextBytes) (rs : BitVec 512) :
    let r₁ := kgModSend realPEParams s₁ m rs
    let r₂ := cliPqSend run₀ realPEParams d s₂ m rs
    (r₁ = (s₁, []) ∧ r₂ = (s₂, [])) ∨
    (∃ (s' : SessionState Bytes) (msg : SignalMessage),
      let g' : GhostState Bytes := { g with session := s' }
      let wire₁ := if g.session.pendingPreKey then wirePrekey :: firstMessageBody x₁ g.session msg
        else wireWhisper :: msg.serialized
      let wire₂ := if g.session.pendingPreKey then wirePrekey :: firstMessageBody x₀ g.session msg
        else wireWhisper :: msg.serialized
      r₁ = ({ bin := { s₁.bin with
                bytes := encodeRecordUnderExtras (fun _ => x₁) g'
                epochs := s₁.bin.epochs.send P },
              pq := { s₁.pq with peerId := some idPeer, session := some (x₁, g') } }, wire₁) ∧
      r₂ = ({ s₂ with
                bytes := encodeRecordUnderExtras (fun _ => x₀) g'
                epochs := s₂.epochs.send P }, wire₂) ∧
      PqxdhPartyInSpecDomain realPEParams { d with session := some (x₀, g') } ∧
      s'.sessionVersion = g.session.sessionVersion ∧ s'.localIdentity = g.session.localIdentity ∧
      s'.remoteIdentity = g.session.remoteIdentity ∧ s'.pendingPreKey = g.session.pendingPreKey ∧
      msg.serialized ≠ [] ∧ msg.serialized.head? ≠ some wirePrekey ∧ wire₂.length ≤ 1_002_030) := by
  dsimp only
  have hm_b := plain_len_bounds_a3 hm
  set st₂ : PqParty := { d with session := some (x₀, g) }
  have htr₁ : s₁.pq.trusts idPeer = true := by simp [PqParty.trusts, hpq_peer]
  have htr₂ : st₂.trusts idPeer = true := by simp [PqParty.trusts, st₂, hd_peer]
  have hinp : cliPqInputs realPEParams d (encodeRecordUnderExtras (fun _ => x₀) g)
      (.send (partyAddress P.other)) [] (coinBytes rs) m =
      pqSendInputs realPEParams st₂ m (coinBytesVec64 rs) := by
    have hraw : cliPqDirRaw realPEParams d (encodeRecordUnderExtras (fun _ => x₀) g) = encodeDir realPEParams st₂ :=
      cliPqDirRawSpec_encodeRecordX_eq_encodeDir realPEParams d x₀ g
    unfold cliPqInputs pqSendInputs pqInputs
    rw [hraw, hp, coinBytesVec64_toList]
  have hspec_s := (hSpec st₂ hwf).2.1 m (coinBytesVec64 rs) hm_b.2.2
  simp only [hm_b.1, hm_b.2.1, ↓reduceIte, coinBytesVec64_toList] at hspec_s
  unfold kgModSend cliPqSend
  rw [hp₂, hbytes₂, hinp, cliPqAfter_eq_spec, hspec_s]
  simp only [hm_b.1, hm_b.2.1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pqSendModel, hpq_sess]
  dsimp only [st₂]
  cases henc : SessionState.messageEncrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).sendAddrs g.party) m (coinBytes rs) g.session with
  | mk res s' =>
      cases res with
      | error e =>
          cases e with
          | panic => exact Or.inl ⟨rfl, rfl⟩
          | _ => exact Or.inl ⟨rfl, rfl⟩
      | ok msg =>
          obtain ⟨hver', hlid', hrem', hpend', hser_ne, hser_hd⟩ :=
            messageEncrypt_ok_props_a3 realPEParams _ m (coinBytes rs) g.session s' msg henc
          dsimp only [st₂] at htr₂
          simp only [hg_rem, htr₁, htr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp₁]
          set g' : GhostState Bytes := { g with session := s' }
          set st₂' : PqParty := { st₂ with peerId := some idPeer, session := some (x₀, g') }
          have hst₂'_eq : st₂' = { d with session := some (x₀, g') } := by simp [st₂', st₂, hd_peer]
          have hsend₂ : pqSendModel realPEParams st₂ m (coinBytes rs) = some (some (st₂',
              if g.session.pendingPreKey then wirePrekey :: firstMessageBody x₀ g.session msg
              else wireWhisper :: msg.serialized)) := by
            simp [pqSendModel, st₂, henc, hg_rem, htr₂, st₂', g']
          rw [cliPqAfterSpec_pqObserve_eq realPEParams P _ _ fun _ _ hmod => by
            rcases Prod.mk.inj (Option.some.inj (Option.some.inj hmod)) with ⟨rfl, rfl⟩
            exact ⟨hp, x₀, g', rfl⟩]
          simp only [Option.join_some, Option.map_some]
          have hwf' : PqxdhPartyInSpecDomain realPEParams { d with session := some (x₀, g') } :=
            hst₂'_eq ▸ (wfPq_step_r3 (X := X) hwf
              (PqStep.send m (coinBytesVec64 rs) st₂' _ hm_b.2.2 (by simpa [coinBytesVec64_toList] using hsend₂))
              (hst₂'_eq ▸ hlr)).1
          have hlen_cap := honest_send_ciphertext_le_stdinCap (fun x g₀ hs => by
            rcases (hwf.1 x g₀ hs).1 with ⟨g₁, hR, _, hgs⟩
            exact ⟨g₁, hR, hgs⟩) hm hsend₂
          exact Or.inr ⟨s', msg, rfl, rfl, hwf', hver', hlid', hrem'.trans hg_rem, hpend',
            hser_ne, hser_hd, hlen_cap.1⟩

private theorem kgModSend_a3_A (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (horig : wm.origRegIdA = bi₂.meA.regId) (hhdr0 : wm.hdr0 = bi₂.hdr) (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr)
    {s₁ : KgModPartyState} {s₂ : BinState} (hInv : PartyInvA bi₂ wm s₁ s₂)
    (m : Bytes) (hm : m.length ≤ maxPlaintextBytes) (rs : BitVec 512) :
    let r₁ := kgModSend realPEParams s₁ m rs
    let r₂ := cliPqSend run₀ realPEParams (cliPqDirOf bi₂ sigs s₂) s₂ m rs
    PartyInvA bi₂ wm r₁.1 r₂.1 ∧
    ((r₁.2 = [] ∧ r₂.2 = []) ∨
     (wm.aliceAcked = false ∧ ∃ inner,
       r₁.2 = wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes ∧
       r₂.2 = wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes ∧
       inner ≠ [] ∧ inner.head? ≠ some wirePrekey ∧ inner.length ≤ 1_002_030) ∨
     (wm.aliceAcked = true ∧ ∃ inner, r₁.2 = wireWhisper :: inner ∧ r₂.2 = wireWhisper :: inner ∧
       inner ≠ [] ∧ inner.head? ≠ some wirePrekey ∧ inner.length ≤ 1_002_030)) := by
  dsimp only
  rcases hInv.hbody with ⟨xA₀, gA, hpq_p, hpq_peer, hpq_sess, _, hbytes₂, hwf, hA_props⟩
  obtain ⟨hg_p, hg_pend, hg_ver, hg_lid, hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩ := hA_props
  rw [show cliPqDirOf bi₂ sigs s₂ = cliPqDirA bi₂ by simp [cliPqDirOf, hInv.hp₂]]
  rcases kgModSend_session_core hSpec (cliPqDirA bi₂) .A rfl
      (keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1) xA₀ gA (bhIdKeyOf bi₂.idBBytes)
      s₁ s₂ hInv.hp₁ hInv.hp₂ hpq_sess hpq_peer rfl hbytes₂ hwf
      (by simp [cliPqDirA, lastResortUses]) hg_rem m hm rs with
    ⟨hr1, hr2⟩ | ⟨s', msg, hr1, hr2, hwf', hver', hlid', hrem', hpend', hser_ne, hser_hd, hlen_cap⟩
  · exact ⟨hr1 ▸ hr2 ▸ hInv, Or.inl ⟨congrArg Prod.snd hr1, congrArg Prod.snd hr2⟩⟩
  · rw [hr1, hr2]
    refine ⟨⟨hInv.hp₁, hInv.hp₂, by rw [hInv.hep],
      ⟨xA₀, { gA with session := s' }, hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p,
        hpend'.trans hg_pend, hver'.trans hg_ver, hlid'.trans hg_lid,
        hrem'.trans hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩⟩, ?_⟩
    cases hack : wm.aliceAcked with
    | false =>
        have hp_t : gA.session.pendingPreKey = true := by simp [hg_pend, hack]
        simp only [hp_t, ↓reduceIte] at hlen_cap ⊢
        have hfb₁ : firstMessageBody (keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1) gA.session msg =
            (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 msg.serialized).bytes := by
          simp only [firstMessageBody, PreKeySignalMessage.new, bhExpectedPreKeyMsg, PreKeyMessageFields.bytes,
            SessionState.version, hg_ver, hg_lid, hhdr1]
          rfl
        have hfb₀ : firstMessageBody xA₀ gA.session msg =
            (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 msg.serialized).bytes := by
          simp only [firstMessageBody, PreKeySignalMessage.new, bhExpectedPreKeyMsg, PreKeyMessageFields.bytes,
            SessionState.version, hg_ver, hg_lid, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb, horig, hhdr0]
          rfl
        have h2 := whisper_inner_len_le_preKey_wire_a3 (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 msg.serialized)
        rw [hfb₀, List.length_cons] at hlen_cap
        change msg.serialized.length + 1 ≤
          (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 msg.serialized).bytes.length + 1 at h2
        exact Or.inr (Or.inl ⟨trivial, msg.serialized, by rw [hfb₁], by rw [hfb₀], hser_ne, hser_hd, by omega⟩)
    | true =>
        have hp_f : gA.session.pendingPreKey = false := by simp [hg_pend, hack]
        simp only [hp_f, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen_cap ⊢
        exact Or.inr (Or.inr ⟨trivial, msg.serialized, rfl, rfl, hser_ne, hser_hd, by omega⟩)

private theorem kgModSend_a3_B (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {bobAcc : Bool} {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvB bi₂ sigs wm bobAcc s₁ s₂)
    (m : Bytes) (hm : m.length ≤ maxPlaintextBytes) (rs : BitVec 512) :
    let r₁ := kgModSend realPEParams s₁ m rs
    let r₂ := cliPqSend run₀ realPEParams (cliPqDirOf bi₂ sigs s₂) s₂ m rs
    PartyInvB bi₂ sigs wm bobAcc r₁.1 r₂.1 ∧ r₁.2 = r₂.2 := by
  dsimp only
  rcases hInv.hbody with
    ⟨_, _, hb₂, _, _, _, _, hpq_sess, _, _, _, _⟩ |
    ⟨hb_t, hep_pos, xB₀, gB, hpq_p, hpq_peer, hpq_sess, _, hbytes₂, hwf, hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩
  · have hm_b := plain_len_bounds_a3 hm
    set d0 := cliPqxdhDirBobBeforeAccept bi₂ sigs
    have hrun₂ : cliPqAfter .B (run₀ (cliPqInputs realPEParams d0 []
        (.send (partyAddress Party.B.other)) [] (coinBytes rs) m)) = none := by
      have hraw : cliPqDirRaw realPEParams d0 [] = encodeDir realPEParams d0 :=
        cliPqDirRawSpec_nil_eq_encodeDir realPEParams d0
      rw [show cliPqInputs realPEParams d0 [] (.send (partyAddress Party.B.other)) [] (coinBytes rs) m =
          pqSendInputs realPEParams d0 m (coinBytesVec64 rs) by
          unfold cliPqInputs pqSendInputs pqInputs
          rw [hraw, coinBytesVec64_toList]
          rfl,
        cliPqAfter_eq_spec, (hSpec d0 (wfPq_cliPqDirB0_a3 realPEParams bi₂ sigs)).2.1 m
        (coinBytesVec64 rs) hm_b.2.2]
      simp only [hm_b.1, hm_b.2.1, ↓reduceIte]
      rfl
    unfold kgModSend cliPqSend
    rw [show cliPqDirOf bi₂ sigs s₂ = d0 by simp [cliPqDirOf, hInv.hp₂, hb₂, d0], hInv.hp₂, hb₂, hrun₂]
    simp only [hm_b.1, hm_b.2.1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pqSendModel, hpq_sess]
    exact ⟨hInv, trivial⟩
  · set d1 := cliPqxdhDirBobAfterAccept bi₂ sigs
    obtain ⟨hd1_p, _, hd1_peer, _, hd1_lr⟩ := cliPqDirB1_props_a3 bi₂ sigs
    rw [show cliPqDirOf bi₂ sigs s₂ = d1 by
      simp [cliPqDirOf, hInv.hp₂, hbytes₂, encodeRecordX_isEmpty_eq_false, d1]]
    rcases kgModSend_session_core hSpec d1 .B hd1_p
        (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) xB₀ gB (bhIdKeyOf bi₂.hdr.ikAPk)
        s₁ s₂ hInv.hp₁ hInv.hp₂ hpq_sess hpq_peer hd1_peer hbytes₂ hwf
        (Nat.lt_of_le_of_lt hd1_lr (by decide)) hg_rem m hm rs with
      ⟨hr1, hr2⟩ | ⟨s', msg, hr1, hr2, hwf', hver', _, hrem', hpend', _, _, _⟩
    · exact ⟨hr1 ▸ hr2 ▸ hInv, (congrArg Prod.snd hr1).trans (congrArg Prod.snd hr2).symm⟩
    · rw [hr1, hr2]
      simp only [hg_pend, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨hInv.hp₁, hInv.hp₂, by rw [hInv.hep], Or.inr ⟨hb_t, by
        unfold EpochGhost.send
        dsimp only
        split_ifs
        · omega
        · omega,
        ⟨xB₀, { gB with session := s' }, hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p,
          hpend'.trans hg_pend, hver'.trans hg_ver, hrem'.trans hg_rem, hx_abk⟩⟩⟩, trivial⟩

private theorem kgModRecvModel_whisper_join_a3 (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (x : RecordExtras) (g : GhostState Bytes) (idPeer : IdentityKey) (hsess : st.session = some (x, g))
    (hpeer : st.peerId = some idPeer) (hg_rem : g.session.remoteIdentity = some idPeer)
    (body : Bytes) (rc : BitVec 256) (hcap : ¬((wireWhisper :: body).length > stdinCapBytes)) :
    (kgModRecvModel X realPEParams st (wireWhisper :: body) rc).join =
      match SignalMessage.tryFrom protoSignalCodec body with
      | .error _ => none
      | .ok msg =>
          match SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParams realPEParams).expectedAddrs g.party) msg .whisper rc g.session with
          | (.error _, _) => none
          | (.ok pt, s') =>
              some ({ st with peerId := some idPeer, session := some (x, { g with session := s' }) }, pt) := by
  have htr : st.trusts idPeer = true := by simp [PqParty.trusts, hpeer]
  unfold kgModRecvModel pqRecvWhisperModel pqxdhSessionDecryptModel
  simp only [hcap, ↓reduceIte, bhDecodePreKeyMsgE_wireWhisper, beq_self_eq_true, hsess]
  cases SignalMessage.tryFrom protoSignalCodec body with
  | error _ => rfl
  | ok msg =>
      dsimp only
      cases hd : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) msg .whisper rc g.session with
      | mk res s' =>
          cases res with
          | error e =>
              cases e with
              | panic => rfl
              | _ => rfl
          | ok pt =>
              obtain ⟨_, _, hrem', _⟩ :=
                tryDecryptFromRecord_ok_props_a3 realPEParams _ msg .whisper rc g.session s' pt hd
              simp only [hrem', hg_rem, htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.join_some]

private theorem kgModRecv_pair_core (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (d : PqParty) (P : Party) (hp : d.party = P) (x₁ x₀ : RecordExtras) (g : GhostState Bytes)
    (idPeer : IdentityKey) (s₁ : KgModPartyState) (s₂ : BinState) (hp₁ : s₁.bin.party = P)
    (hp₂ : s₂.party = P) (hep : s₁.bin.epochs = s₂.epochs) (hd_peer : d.peerId = some idPeer)
    (hbytes₂ : s₂.bytes = encodeRecordUnderExtras (fun _ => x₀) g)
    (hwf : PqxdhPartyInSpecDomain realPEParams { d with session := some (x₀, g) })
    (hlr : lastResortUses d < 2 ^ 25) (hg_rem : g.session.remoteIdentity = some idPeer)
    (c₁ body : Bytes) (hwi₁ : bhWireInnerBytes c₁ = some body) (hblen : body.length < 2 ^ 32)
    (hcap_iff : (c₁.length > stdinCapBytes) ↔ ((wireWhisper :: body).length > stdinCapBytes))
    (ty₁ : MessageType) (rc : BitVec 256)
    (hjoin₁ : ¬(c₁.length > stdinCapBytes) →
      (kgModRecvModel X realPEParams s₁.pq c₁ rc).join =
      match SignalMessage.tryFrom protoSignalCodec body with
      | .error _ => none
      | .ok msg =>
          match SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParams realPEParams).expectedAddrs g.party) msg ty₁ rc g.session with
          | (.error _, _) => none
          | (.ok pt, s') =>
              some ({ s₁.pq with peerId := some idPeer, session := some (x₁, { g with session := s' }) }, pt)) :
    ((kgModRecv X realPEParams s₁ c₁ rc).map (RecvOut l) = none ∧
     (cliPqRecv run₀ realPEParams d s₂ (wireWhisper :: body) rc).map (RecvOut l) = none) ∨
    (∃ (msg : SignalMessage) (s' : SessionState Bytes) (pt : Bytes),
      let g' : GhostState Bytes := { g with session := s' }
      let ep' := (s₂.epochs.recv msg.senderRatchetKey).2
      let s₁' : KgModPartyState :=
        { bin := { party := P, bytes := encodeRecordUnderExtras (fun _ => x₁) g', epochs := ep' }
          pq := { s₁.pq with peerId := some idPeer, session := some (x₁, g') } }
      let s₂' : BinState :=
        { party := P, bytes := encodeRecordUnderExtras (fun _ => x₀) g', epochs := ep' }
      (kgModRecv X realPEParams s₁ c₁ rc).map (RecvOut l) =
        some (s₁', (s₂.epochs.recv msg.senderRatchetKey).1, msg.counter.toNat + 1, padOrTruncatePlain l pt) ∧
      (cliPqRecv run₀ realPEParams d s₂ (wireWhisper :: body) rc).map (RecvOut l) =
        some (s₂', (s₂.epochs.recv msg.senderRatchetKey).1, msg.counter.toNat + 1, padOrTruncatePlain l pt) ∧
      PqxdhPartyInSpecDomain realPEParams { d with session := some (x₀, g') } ∧
      s'.sessionVersion = g.session.sessionVersion ∧ s'.localIdentity = g.session.localIdentity ∧
      s'.remoteIdentity = g.session.remoteIdentity ∧ s'.pendingPreKey = false ∧
      (0 < s₂.epochs.epoch → 0 < ep'.epoch)) := by
  set st₂ : PqParty := { d with session := some (x₀, g) }
  have htr₂ : st₂.trusts idPeer = true := by simp [PqParty.trusts, st₂, hd_peer]
  have hspec_r := (hSpec st₂ hwf).2.2.1 body rc hblen
  have hnone_of : (kgModRecvModel X realPEParams s₁.pq c₁ rc).join = none →
      kgModRecv X realPEParams s₁ c₁ rc = none := fun hj => by
    unfold kgModRecv
    rcases hm : kgModRecvModel X realPEParams s₁.pq c₁ rc with _ | (_ | _)
    · rfl
    · rfl
    · simp [hm] at hj
  by_cases hcap : (wireWhisper :: body).length > stdinCapBytes
  · unfold kgModRecv kgModRecvModel cliPqRecv
    rw [hp₂, hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams d P hp (some (x₀, g)) (fun h => by cases h) _ rc, hspec_r]
    simp only [hcap, hcap_iff.mpr hcap, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩
  · have hrun₂_base : cliPqAfter P (run₀ (cliPqInputs realPEParams d s₂.bytes
        (.recv (partyAddress P.other)) [] (keyToBytes32 rc) (wireWhisper :: body))) =
        cliPqAfterSpec P (some (pqxdhExpectedOutcome realPEParams
          (pqRecvInputs realPEParams st₂ (wireWhisper :: body) rc)
          (pqRecvWhisperModel realPEParams st₂ body rc))) := by
      rw [hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams d P hp (some (x₀, g)) (fun h => by cases h) _ rc,
        cliPqAfter_eq_spec, hspec_r]
      simp only [hcap, ↓reduceIte]
    have hjoin₁' := hjoin₁ fun h => hcap (hcap_iff.mp h)
    cases htry : SignalMessage.tryFrom protoSignalCodec body with
    | error _ =>
        rw [htry] at hjoin₁'
        exact Or.inl ⟨by simp [hnone_of hjoin₁'], by
          unfold cliPqRecv
          rw [hp₂, hrun₂_base]
          simp [pqRecvWhisperModel, st₂, htry]
          rfl⟩
    | ok msg =>
        rw [htry] at hjoin₁'
        dsimp only at hjoin₁'
        have hmt := tryDecryptFromRecord_toOption_eq realPEParams.C (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) msg ty₁ .whisper rc g.session
        cases hd₁ : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParams realPEParams).expectedAddrs g.party) msg ty₁ rc g.session with
        | mk res₁ s₁' =>
            cases hd₂ : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
                ((pqxdhSessionParams realPEParams).expectedAddrs g.party) msg .whisper rc g.session with
            | mk res₂ s₂' =>
                rw [hd₁, hd₂] at hmt
                rw [hd₁] at hjoin₁'
                cases res₁ with
                | error _ =>
                    cases res₂ with
                    | ok _ => simp [Except.toOption] at hmt
                    | error e₂ =>
                        refine Or.inl ⟨by simp [hnone_of hjoin₁'], ?_⟩
                        unfold cliPqRecv
                        rw [hp₂, hrun₂_base]
                        simp only [pqRecvWhisperModel, pqxdhSessionDecryptModel, st₂, htry, hd₂]
                        cases e₂ with
                        | panic => rfl
                        | _ => rfl
                | ok pt₁ =>
                    cases res₂ with
                    | error _ => simp [Except.toOption] at hmt
                    | ok pt₂ =>
                        rcases Prod.mk.inj (by simpa only [Except.toOption] using hmt) with ⟨hpt, rfl⟩
                        cases Option.some.inj hpt
                        obtain ⟨hver', hlid', hrem', hpend'⟩ :=
                          tryDecryptFromRecord_ok_props_a3 realPEParams _ msg .whisper rc g.session s₁' pt₁ hd₂
                        set g' : GhostState Bytes := { g with session := s₁' }
                        set st₂' : PqParty := { st₂ with peerId := some idPeer, session := some (x₀, g') }
                        have hst₂'_eq : st₂' = { d with session := some (x₀, g') } := by simp [st₂', st₂, hd_peer]
                        have hmod₂ : pqRecvWhisperModel realPEParams st₂ body rc = some (some (st₂', pt₁)) := by
                          simp [pqRecvWhisperModel, pqxdhSessionDecryptModel, st₂, htry, hd₂, hrem', hg_rem, htr₂,
                            st₂', g']
                        have hkg_some : kgModRecvModel X realPEParams s₁.pq c₁ rc =
                            some (some ({ s₁.pq with peerId := some idPeer, session := some (x₁, g') }, pt₁)) := by
                          cases hm : kgModRecvModel X realPEParams s₁.pq c₁ rc with
                          | none => simp [hm] at hjoin₁'
                          | some o => exact congrArg some (by simpa [hm] using hjoin₁')
                        unfold kgModRecv cliPqRecv
                        rw [hkg_some, hp₂, hrun₂_base, hmod₂,
                          cliPqAfterSpec_pqObserve_eq realPEParams P _ _ fun _ _ hmod => by
                            rcases Prod.mk.inj (Option.some.inj (Option.some.inj hmod)) with ⟨rfl, rfl⟩
                            exact ⟨hp, x₀, g', rfl⟩,
                          hwi₁, bhWireInnerBytes_whisper_a3]
                        simp only [Option.join_some, Option.map_some, htry, hep, hp₁]
                        refine Or.inr ⟨msg, s₁', pt₁, rfl, rfl,
                          hst₂'_eq ▸ (wfPq_step_r3 (X := X) hwf
                            (PqStep.recvWhisper body rc st₂' pt₁ hblen hmod₂) (hst₂'_eq ▸ hlr)).1,
                          hver', hlid', hrem', hpend', fun hpos => ?_⟩
                        unfold EpochGhost.recv
                        cases s₂.epochs.chains.find? (·.1 == msg.senderRatchetKey) with
                        | some _ => exact hpos
                        | none => exact Nat.succ_pos _

private theorem kgModReceive_a3_A (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {s₁ : KgModPartyState} {s₂ : BinState} (hInv : PartyInvA bi₂ wm s₁ s₂)
    (c : Bytes) (hdec : bhDecodePreKeyMsgE c = none) (rc : BitVec 256) :
    RcvRel run₀ X bi₂ sigs wm s₁ s₂ c c (fun s₁' s₂' _ _ _ => PartyInvA bi₂ { wm with aliceAcked := true } s₁' s₂')
      rc := by
  unfold RcvRel kgModReceive cliPqReceive
  rw [cliKeygenLenOk_eq_a3, hInv.hp₁, hInv.hp₂]
  cases hlen : cliPqLenOk c with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hclen : c.length < 2 ^ 32 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
      cases hpk : (c.head? == some wirePrekey) with
      | true => exact Or.inl ⟨by simp [show (c.head? == some msgTypePreKey) = true from hpk], by simp⟩
      | false =>
          have hpk_ne : c.head? ≠ some wirePrekey := fun heq => Bool.false_ne_true (hpk.symm.trans (by simp [heq]))
          simp only [show (c.head? == some msgTypePreKey) = false from hpk, Bool.false_eq_true, ↓reduceIte]
          rcases hInv.hbody with ⟨xA₀, gA, hpq_p, hpq_peer, hpq_sess, _, hbytes₂, hwf,
            hg_p, _, hg_ver, hg_lid, hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩
          set dA := cliPqDirA bi₂
          rw [show cliPqDirOf bi₂ sigs s₂ = dA by simp [cliPqDirOf, hInv.hp₂, dA]]
          by_cases htw : c.head? = some wireWhisper
          · cases hc : c with
            | nil => simp [hc] at htw
            | cons tByte body =>
                obtain rfl : tByte = wireWhisper := Option.some.inj (by simpa [hc] using htw)
                rcases kgModRecv_pair_core (l := l) hSpec dA .A rfl
                    (keygenExtrasA wm.randRegIdA wm.randRegIdB wm.hdr1) xA₀ gA (bhIdKeyOf bi₂.idBBytes)
                    s₁ s₂ hInv.hp₁ hInv.hp₂ hInv.hep rfl hbytes₂ hwf (by simp [dA, cliPqDirA, lastResortUses])
                    hg_rem (wireWhisper :: body) body (bhWireInnerBytes_whisper_a3 body)
                    (by
                      rw [hc] at hclen
                      simp only [List.length_cons] at hclen
                      omega) Iff.rfl .whisper rc
                    (kgModRecvModel_whisper_join_a3 X s₁.pq _ gA _ hpq_sess hpq_peer hg_rem body rc) with
                  ⟨hl, hr⟩ | ⟨_, s', _, hl, hr, hwf', hver', hlid', hrem', hpend', _⟩
                · exact Or.inl ⟨hl, hr⟩
                · exact Or.inr ⟨_, _, _, _, _, hl, hr, ⟨rfl, rfl, rfl, ⟨xA₀, { gA with session := s' },
                    hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p, by simp [hpend'], hver'.trans hg_ver,
                    hlid'.trans hg_lid, hrem'.trans hg_rem, hx_reg, hx_opk, hx_spk, hx_bk, hx_kyb⟩⟩⟩
          · have hrun₂ : cliPqAfter .A (run₀ (cliPqInputs realPEParams dA s₂.bytes
                (.recv (partyAddress Party.A.other)) [] (keyToBytes32 rc) c)) = none := by
              rw [hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams dA .A rfl (some (xA₀, gA)) (fun h => by cases h) c rc,
                (hSpec { dA with session := some (xA₀, gA) } hwf).2.2.2.2.1 c rc hclen htw hpk_ne]
              split_ifs
              · rfl
              · rfl
            refine Or.inl ⟨?_, by
              unfold cliPqRecv
              rw [hInv.hp₂, hrun₂]
              rfl⟩
            unfold kgModRecv kgModRecvModel
            rw [hdec]
            cases hc : c with
            | nil => simp [stdinCapBytes]
            | cons tByte _ =>
                have htw_f : (tByte == wireWhisper) = false := beq_eq_false_iff_ne.mpr fun h => htw (by simp [hc, h])
                simp [htw_f]

private theorem kgModReceive_a3_B_preAccept (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (horig : wm.origRegIdA = bi₂.meA.regId) (hhdr0 : wm.hdr0 = bi₂.hdr) (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr)
    (hspk0 : bi₂.hdr.spkId = 0) (hpq0 : bi₂.hdr.pqspkId = 0)
    (hkeysSpk0 : bi₂.keysB.spkId = 0#32) (hkeysKpk0 : bi₂.keysB.kpkId = 0#32)
    (hopkMatch : bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = bi₂.keysB.opk.map Prod.fst)
    (hopkLt : ∀ i sk, bi₂.keysB.opk = some (i, sk) → i.toNat < 100)
    {s₁ : KgModPartyState} {s₂ : BinState} (hInv : PartyInvB bi₂ sigs wm false s₁ s₂)
    (inner : Bytes) (hinner_len : inner.length ≤ 1_002_030) (rc : BitVec 256) :
    let c₁ := wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes
    let c₀ := wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes
    RcvRel run₀ X_a3 bi₂ sigs wm s₁ s₂ c₁ c₀
      (fun s₁' s₂' _ _ _ => PartyInvB bi₂ sigs { wm with bobRemoteRegId := wm.randRegIdA, bobAcc := true } true s₁' s₂')
      rc := by
  intro c₁ c₀
  unfold RcvRel
  rcases hInv.hbody with
    ⟨_, hb₁, hb₂, hep0, hpq_p, hpq_me, hpq_peer, hpq_sess, hsigned, hot, hkot, hklr⟩ | ⟨hfalse, _⟩
  · set m₁ := bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner
    set m₀ := bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner
    have hdec₁ : bhDecodePreKeyMsgE c₁ = some m₁ := bhDecodePreKeyMsgE_wirePrekey_kg m₁
    have hdec₀ : bhDecodePreKeyMsgE c₀ = some m₀ := bhDecodePreKeyMsgE_wirePrekey_kg m₀
    obtain ⟨hcap₁, _, hlen₁, _⟩ := preKey_lenOk_of_inner_a3 m₁ hinner_len
    obtain ⟨hcap₀, _, hlen₀, hinner_lt₀⟩ := preKey_lenOk_of_inner_a3 m₀ hinner_len
    set d0 := cliPqxdhDirBobBeforeAccept bi₂ sigs
    set d1 := cliPqxdhDirBobAfterAccept bi₂ sigs
    have hwf0 := wfPq_cliPqDirB0_a3 realPEParams bi₂ sigs
    have hrec := recvPrekeyState_keygen_equiv_a3 bi₂ sigs wm.randRegIdA wm.randRegIdB
      hspk0 hpq0 hkeysSpk0 hkeysKpk0 hopkMatch hopkLt s₁.pq hpq_p hpq_me hpq_peer hpq_sess
      hsigned hot hkot hklr inner rc
    have hrun₂ : cliPqAfter .B (run₀ (cliPqInputs realPEParams d0 []
        (.recv (partyAddress Party.B.other)) [] (keyToBytes32 rc) c₀)) =
        cliPqAfterSpec .B (some (pqxdhExpectedOutcome realPEParams
          (pqRecvInputs realPEParams d0 c₀ rc) (pqRecvPrekeyModel X_a3 realPEParams d0 m₀ rc))) := by
      rw [cliPqRecv_inputs_eq_a3 realPEParams d0 .B rfl none (fun _ => rfl) c₀ rc, cliPqAfter_eq_spec,
        (hSpec d0 hwf0).2.2.2.1 m₀ rc hinner_lt₀
          (fun _ _ hs => by simp [d0, cliPqxdhDirBobBeforeAccept] at hs)]
      simp only [show ¬((wirePrekey :: m₀.bytes).length > stdinCapBytes) from Nat.not_lt.mpr hcap₀, ↓reduceIte]
      rfl
    unfold kgModReceive cliPqReceive
    rw [cliKeygenLenOk_eq_a3, hlen₁, hlen₀,
      hInv.hp₁, hInv.hp₂, hdec₁, hdec₀, hb₁, hb₂,
      show cliPqDirOf bi₂ sigs s₂ = d0 by simp [cliPqDirOf, hInv.hp₂, hb₂, d0]]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.true_or,
      show (c₁ == msgTypePreKey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 m₁.inner).bytes) = true by
        simp [c₁, m₁, msgTypePreKey, wirePrekey, bhExpectedPreKeyMsg],
      show (c₀ == wirePrekey :: (bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr m₀.inner).bytes) = true by
        simp [c₀, m₀, horig, hhdr0, bhExpectedPreKeyMsg]]
    unfold kgModRecv kgModRecvModel cliPqRecv
    rw [hInv.hp₂, hb₂, hrun₂, hdec₁]
    simp only [show ¬(c₁.length > stdinCapBytes) from Nat.not_lt.mpr hcap₁, ↓reduceIte]
    rw [show m₁ = bhExpectedPreKeyMsg wm.randRegIdA (shiftHdrUp bi₂.hdr) inner by simp [m₁, hhdr1],
      show m₀ = bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr inner by simp [m₀, horig, hhdr0]]
    rcases hrec with ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨stB₁', stB₀', xB₀, gB, pt, h1, h2, hp₁', hpeer₁', hsess₁', hst0_eq, hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩
    · rw [h1, h2]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2, cliPqAfterSpec_pqObserve_eq realPEParams .B _ _ fun _ _ hmod => by
        rcases Prod.mk.inj (Option.some.inj (Option.some.inj hmod)) with ⟨rfl, rfl⟩
        exact ⟨hst0_eq ▸ (cliPqDirB1_props_a3 bi₂ sigs).1, xB₀, gB, hst0_eq ▸ rfl⟩]
      dsimp only
      rw [hsess₁', hst0_eq]
      simp only [Option.join_some, Option.map_some]
      cases htry : SignalMessage.tryFrom protoSignalCodec inner with
      | error _ => simp [pqRecvPrekeyModel, bhExpectedPreKeyMsg, htry] at h2
      | ok msg =>
          rw [show bhWireInnerBytes c₁ = some inner by simp [bhWireInnerBytes, hdec₁, m₁, bhExpectedPreKeyMsg],
            show bhWireInnerBytes c₀ = some inner by simp [bhWireInnerBytes, hdec₀, m₀, bhExpectedPreKeyMsg],
            Option.map_some, htry, hInv.hep, hep0]
          have hwf' : PqxdhPartyInSpecDomain realPEParams { d1 with session := some (xB₀, gB) } :=
            hst0_eq ▸ (wfPq_step_r3 hwf0 (PqStep.recvPrekey (bhExpectedPreKeyMsg bi₂.meA.regId bi₂.hdr inner) rc
              stB₀' pt hinner_lt₀
              (fun _ _ hs => by simp [cliPqxdhDirBobBeforeAccept] at hs) h2)
              (hst0_eq ▸ Nat.lt_of_le_of_lt (cliPqDirB1_props_a3 bi₂ sigs).2.2.2.2 (by decide))).1
          exact Or.inr ⟨_, _, _, msg.counter.toNat + 1, padOrTruncatePlain l pt, rfl, rfl,
            ⟨hInv.hp₁, rfl, rfl, Or.inr ⟨rfl, by simp [EpochGhost.recv],
              ⟨xB₀, gB, hp₁', hpeer₁', by simpa [hhdr1, bhExpectedPreKeyMsg] using hsess₁',
                by simp [hhdr1, bhExpectedPreKeyMsg], rfl, hwf', hg_p, hg_pend, hg_ver, hg_rem, hx_abk⟩⟩⟩⟩
  · cases hfalse

private theorem kgModReceive_a3_B_malformed (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr) {bobAcc : Bool} {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvB bi₂ sigs wm bobAcc s₁ s₂)
    (c : Bytes) (hmal : bhMalformedPreKeyForBob bobAcc bi₂.hdr c = true) (rc : BitVec 256) :
    kgModReceive X realPEParams l wm.randRegIdA wm.hdr1 s₁ c rc = none ∧
    cliPqReceive run₀ realPEParams l bi₂ sigs s₂ c rc = none := by
  have hdec := bhMalformedPreKeyForBob_imp_decode_none hmal
  unfold kgModReceive cliPqReceive
  rw [cliKeygenLenOk_eq_a3, hInv.hp₁, hInv.hp₂, hdec]
  dsimp only
  cases hlen : cliPqLenOk c with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hclen : c.length < 2 ^ 32 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
      have hblen : ∀ body, c = wirePrekey :: body → body.length < 2 ^ 32 := fun _ hc => by
        simp only [hc, List.length_cons] at hclen
        omega
      have hbody : ∃ body, c = wirePrekey :: body ∧ (!s₁.bin.bytes.isEmpty) = bobAcc ∧
          (!s₂.bytes.isEmpty) = bobAcc ∧
          cliPqAfter .B (run₀ (cliPqInputs realPEParams (cliPqDirOf bi₂ sigs s₂) s₂.bytes
            (.recv (partyAddress Party.B.other)) [] (keyToBytes32 rc) c)) = none := by
        rcases hInv.hbody with
          ⟨rfl, hb₁, hb₂, _, _, _, _, _, _, _, _, _⟩ |
          ⟨rfl, _, xB₀, gB, _, _, _, hbytes₁, hbytes₂, hwf, _, _, hg_ver, _, hx_abk⟩
        · set d0 := cliPqxdhDirBobBeforeAccept bi₂ sigs
          obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob (st := d0) hmal
            (fun _ => rfl) (fun h => by cases h)
          refine ⟨body, hc_eq, by simp [hb₁], by simp [hb₂], ?_⟩
          rw [show cliPqDirOf bi₂ sigs s₂ = d0 by simp [cliPqDirOf, hInv.hp₂, hb₂, d0], hb₂, hc_eq,
            cliPqRecv_inputs_eq_a3 realPEParams d0 .B rfl none (fun _ => rfl) (wirePrekey :: body) rc,
            (hSpec d0 (wfPq_cliPqDirB0_a3 realPEParams bi₂ sigs)).2.2.2.2.2 body rc (hblen body hc_eq) hrej]
          split_ifs
          · rfl
          · rfl
        · set d1 := cliPqxdhDirBobAfterAccept bi₂ sigs
          obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob
            (st := { d1 with session := some (xB₀, gB) }) hmal (fun h => by cases h) (fun _ x g hs => by
              rcases Option.some.inj hs with ⟨rfl, rfl⟩
              exact ⟨hx_abk, by simp [hg_ver]⟩)
          refine ⟨body, hc_eq, by simp [hbytes₁, encodeRecordX_isEmpty_eq_false],
            by simp [hbytes₂, encodeRecordX_isEmpty_eq_false], ?_⟩
          rw [show cliPqDirOf bi₂ sigs s₂ = d1 by
              simp [cliPqDirOf, hInv.hp₂, hbytes₂, encodeRecordX_isEmpty_eq_false, d1],
            hc_eq, hbytes₂, cliPqRecv_inputs_eq_a3 realPEParams d1 .B (cliPqDirB1_props_a3 bi₂ sigs).1
              (some (xB₀, gB)) (fun h => by cases h) _ rc,
            (hSpec _ hwf).2.2.2.2.2 body rc (hblen body hc_eq) hrej]
          split_ifs
          · rfl
          · rfl
      rcases hbody with ⟨body, hc_eq, he₁, he₂, hrun₂⟩
      simp only [he₁, he₂, hhdr1, hmal,
        show bhMalformedPreKeyForBob bobAcc (shiftHdrUp bi₂.hdr) c = true from hmal, ↓reduceIte]
      refine ⟨?_, by
        unfold cliPqRecv
        rw [hInv.hp₂, hrun₂]
        rfl⟩
      unfold kgModRecv kgModRecvModel
      split_ifs
      · rfl
      · rw [hdec, hc_eq]
        simp [wirePrekey, wireWhisper]

private theorem kgModReceive_a3_B_postAccept (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr) {s₁ : KgModPartyState} {s₂ : BinState}
    (hInv : PartyInvB bi₂ sigs wm true s₁ s₂) (c₁ c₂ : Bytes)
    (hmode : (c₁ = c₂ ∧ bhDecodePreKeyMsgE c₁ = none) ∨
      (∃ m, bhDecodePreKeyMsgE c₁ = some m ∧ c₂ = wireWhisper :: m.inner ∧
        bhHdrOfPreKeyMsg m = wm.hdr1 ∧ c₁.length ≤ stdinCapBytes ∧ shortCiphertext c₁ = true ∧
        m.inner.length + 2048 < 2 ^ 32)) (rc : BitVec 256) :
    RcvRel run₀ X bi₂ sigs wm s₁ s₂ c₁ c₂ (fun s₁' s₂' _ _ _ => PartyInvB bi₂ sigs wm true s₁' s₂') rc := by
  unfold RcvRel
  rcases hInv.hbody with ⟨hfalse, _⟩ |
    ⟨_, hep_pos, xB₀, gB, hpq_p, hpq_peer, hpq_sess, hbytes₁, hbytes₂, hwf, hg_p, _, hg_ver, hg_rem, hx_abk⟩
  · cases hfalse
  set d1 := cliPqxdhDirBobAfterAccept bi₂ sigs
  obtain ⟨hd1_p, _, hd1_peer, _, hd1_lr⟩ := cliPqDirB1_props_a3 bi₂ sigs
  have he₁ : s₁.bin.bytes.isEmpty = false := by rw [hbytes₁, encodeRecordX_isEmpty_eq_false]
  have he₂ : s₂.bytes.isEmpty = false := by rw [hbytes₂, encodeRecordX_isEmpty_eq_false]
  have hne₁ : (s₁.bin.bytes.isEmpty || s₁.bin.epochs.epoch == 0) = false := by
    simp [he₁, hInv.hep, Nat.ne_of_gt hep_pos]
  have hne₂ : (s₂.bytes.isEmpty || s₂.epochs.epoch == 0) = false := by simp [he₂, Nat.ne_of_gt hep_pos]
  have hdirOf : cliPqDirOf bi₂ sigs s₂ = d1 := by simp [cliPqDirOf, hInv.hp₂, he₂, d1]
  have hwrap : ∀ c₁' body hwi₁ hblen hcap_iff ty₁ hjoin₁,
      ((kgModRecv X realPEParams s₁ c₁' rc).map (RecvOut l) = none ∧
       (cliPqRecv run₀ realPEParams d1 s₂ (wireWhisper :: body) rc).map (RecvOut l) = none) ∨
      (∃ s₁' s₂' t idx pt,
        (kgModRecv X realPEParams s₁ c₁' rc).map (RecvOut l) = some (s₁', t, idx, pt) ∧
        (cliPqRecv run₀ realPEParams d1 s₂ (wireWhisper :: body) rc).map (RecvOut l) = some (s₂', t, idx, pt) ∧
        PartyInvB bi₂ sigs wm true s₁' s₂') := fun c₁' body hwi₁ hblen hcap_iff ty₁ hjoin₁ =>
    (kgModRecv_pair_core (l := l) hSpec d1 .B hd1_p (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) xB₀ gB
      (bhIdKeyOf bi₂.hdr.ikAPk) s₁ s₂ hInv.hp₁ hInv.hp₂ hInv.hep hd1_peer hbytes₂ hwf
      (Nat.lt_of_le_of_lt hd1_lr (by decide)) hg_rem c₁' body hwi₁ hblen hcap_iff ty₁ rc hjoin₁).imp_right
      fun ⟨_, s', _, hl, hr, hwf', hver', _, hrem', hpend', hep_pos'⟩ =>
        ⟨_, _, _, _, _, hl, hr, PartyInvB.mk rfl rfl rfl (Or.inr ⟨rfl, hep_pos' hep_pos,
          ⟨xB₀, { gB with session := s' }, hpq_p, rfl, rfl, rfl, rfl, hwf', hg_p, hpend',
            hver'.trans hg_ver, hrem'.trans hg_rem, hx_abk⟩⟩)⟩
  rcases hmode with ⟨rfl, hdec⟩ | ⟨m, hdec, rfl, hhdr_m, hcap_c, hshort_c, hinner_lt⟩
  · by_cases hmal : bhMalformedPreKeyForBob true bi₂.hdr c₁ = true
    · exact Or.inl (kgModReceive_a3_B_malformed hSpec hhdr1 hInv c₁ hmal rc)
    have hmal_f : bhMalformedPreKeyForBob true bi₂.hdr c₁ = false := Bool.eq_false_iff.mpr hmal
    unfold kgModReceive cliPqReceive
    rw [cliKeygenLenOk_eq_a3, hInv.hp₁, hInv.hp₂, hdec, hne₁, hne₂, hdirOf]
    simp only [he₁, he₂, Bool.not_false, hhdr1, hmal_f, show bhMalformedPreKeyForBob true (shiftHdrUp bi₂.hdr) c₁ =
      false from hmal_f, Bool.false_eq_true, ↓reduceIte]
    cases hlen : cliPqLenOk c₁ with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hclen : c₁.length < 2 ^ 32 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
        cases hc : c₁ with
        | nil => simp [msgTypeWhisper, wireWhisper]
        | cons tByte body =>
            by_cases htw : tByte = wireWhisper
            · subst htw
              simp only [show ((wireWhisper :: body).head? == some msgTypeWhisper) = true from rfl,
                show ((wireWhisper :: body).head? == some wireWhisper) = true from rfl, ↓reduceIte]
              exact hwrap (wireWhisper :: body) body (bhWireInnerBytes_whisper_a3 body)
                (by
                  simp only [hc, List.length_cons] at hclen
                  omega) Iff.rfl .whisper
                (kgModRecvModel_whisper_join_a3 X s₁.pq _ gB _ hpq_sess hpq_peer hg_rem body rc)
            · have htw_f : (tByte == wireWhisper) = false := beq_eq_false_iff_ne.mpr htw
              simp [htw_f, show (tByte == msgTypeWhisper) = false from htw_f]
  · have hc₂_le : (wireWhisper :: m.inner).length ≤ c₁.length :=
      (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1 ▸ whisper_inner_len_le_preKey_wire_a3 m
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have mid_eq : (⟨⟨m.idPub⟩⟩ : IdentityKey) = bhIdKeyOf bi₂.hdr.ikAPk := by
      have hik := congrArg HandshakeHdr.ikAPk (hhdr1 ▸ hhdr_m)
      dsimp only [bhHdrOfPreKeyMsg, shiftHdrUp] at hik
      exact congrArg (fun v => (⟨⟨v⟩⟩ : IdentityKey)) (by rw [← hik, u8Vec_vecU8_eq])
    have hmatch₁ : PqSessionMatches (keygenExtrasB wm.randRegIdB wm.bobRemoteRegId wm.hdr1) gB m := by
      refine ⟨?_, hg_ver⟩
      have hek := congrArg HandshakeHdr.ekAPk hhdr_m
      dsimp only [bhHdrOfPreKeyMsg] at hek
      simp only [keygenExtrasB, PublicKey.serialize, djbKey,
        show m.baseKey = u8Vec 32 wm.hdr1.ekAPk by rw [← hek, u8Vec_vecU8_eq]]
      rfl
    unfold kgModReceive cliPqReceive
    rw [cliKeygenLenOk_eq_a3,
      show cliPqLenOk c₁ = true by
        simp [cliPqLenOk, hshort_c, hdec]
        omega,
      show cliPqLenOk (wireWhisper :: m.inner) = true by
        simp [cliPqLenOk, shortCiphertext, bhDecodePreKeyMsgE_wireWhisper]
        omega,
      hInv.hp₁, hInv.hp₂, hdec, bhDecodePreKeyMsgE_wireWhisper, hne₁, hne₂, hdirOf]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhdr_m, beq_self_eq_true,
      show ((wireWhisper :: m.inner).head? == some wireWhisper) = true from rfl,
      bhMalformedPreKeyForBob_whisper_a3]
    exact hwrap c₁ m.inner (by simp [bhWireInnerBytes, hdec]) (by omega) (by omega) .preKey fun hcap => by
      unfold kgModRecvModel pqRecvPrekeyModel
      simp only [hcap, ↓reduceIte, hdec, hpq_sess]
      cases SignalMessage.tryFrom protoSignalCodec m.inner with
      | error _ => rfl
      | ok msg =>
          dsimp only
          simp only [show s₁.pq.trusts ⟨⟨m.idPub⟩⟩ = true by simp [PqParty.trusts, mid_eq, hpq_peer],
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmatch₁,
            show ¬(gB.session.remoteIdentity ≠ some ⟨⟨m.idPub⟩⟩) by simp [hg_rem, mid_eq]]
          cases SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParams realPEParams).expectedAddrs gB.party) msg .preKey rc gB.session with
          | mk res _ =>
              cases res with
              | error e =>
                  cases e with
                  | panic => rfl
                  | _ => rfl
              | ok _ => simp only [mid_eq, Option.join_some]

end PartyBridges

/-! ### 4.4 `GameState` relation (`TransRel`, `InstGsRel`) and local SM oracle bridges -/

private def TransRel {l : Nat} (wm : WkgInstMeta) (r₁ r₂ : Record (Plain l) Bytes) : Prop :=
  r₁.pos = r₂.pos ∧ r₁.msg = r₂.msg ∧
  ((r₁.ct = r₂.ct ∧ (r₁.pos.sender = .A → r₁.ct = [] ∨
      ∃ inner, r₁.ct = wireWhisper :: inner ∧
        inner ≠ [] ∧ inner.head? ≠ some wirePrekey ∧ inner.length ≤ 1_002_030)) ∨
   (r₁.pos.sender = .A ∧ ∃ inner,
      r₁.ct = wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes ∧
      r₂.ct = wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes ∧
      inner ≠ [] ∧ inner.head? ≠ some wirePrekey ∧ inner.length ≤ 1_002_030))

section TransRelLemmas

variable {l : Nat} {wm : WkgInstMeta}

private theorem transRel_bhWireInnerBytes {r₁ r₂ : Record (Plain l) Bytes} (h : TransRel wm r₁ r₂) :
    bhWireInnerBytes r₁.ct = bhWireInnerBytes r₂.ct := by
  rcases h.2.2 with ⟨hct, _⟩ | ⟨_, _, hc₁, hc₂, _⟩
  · rw [hct]
  · unfold bhWireInnerBytes
    rw [hc₁, hc₂, bhDecodePreKeyMsgE_wirePrekey_kg, bhDecodePreKeyMsgE_wirePrekey_kg]
    rfl

private theorem transRel_inner_props {r₁ r₂ : Record (Plain l) Bytes} (h : TransRel wm r₁ r₂)
    (hA : r₁.pos.sender = .A) {inner : Bytes} (hin : bhWireInnerBytes r₁.ct = some inner) :
    inner ≠ [] ∧ inner.head? ≠ some wirePrekey ∧ inner.length ≤ 1_002_030 := by
  rcases h.2.2 with ⟨_, hA_ct⟩ | ⟨_, _, hc₁, _, hne, hhd, hlen⟩
  · rcases hA_ct hA with hnil | ⟨_, hw, hne, hhd, hlen⟩
    · simp [hnil, bhWireInnerBytes, bhDecodePreKeyMsgE, bhDecodePreKeyMsgERaw] at hin
    · simp only [hw, bhWireInnerBytes, bhDecodePreKeyMsgE_wireWhisper, beq_self_eq_true,
        ↓reduceIte, Option.some.injEq] at hin
      exact hin ▸ ⟨hne, hhd, hlen⟩
  · simp only [hc₁, bhWireInnerBytes, bhDecodePreKeyMsgE_wirePrekey_kg, Option.some.injEq] at hin
    exact hin ▸ ⟨hne, hhd, hlen⟩

private theorem list_forall2_find?_a3 {α β : Type} {R : α → β → Prop} {p₁ : α → Bool} {p₂ : β → Bool}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hp : ∀ a b, R a b → p₁ a = p₂ b) :
    (l₁.find? p₁ = none ∧ l₂.find? p₂ = none) ∨
    (∃ a b, l₁.find? p₁ = some a ∧ l₂.find? p₂ = some b ∧ R a b ∧ p₁ a = true ∧ p₂ b = true) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a b _ _ hr _ ih =>
      have hm := hp a b hr
      simp only [List.find?_cons, hm]
      cases hhit : p₂ b with
      | false => exact ih
      | true => exact Or.inr ⟨a, b, rfl, rfl, hr, hm.trans hhit, hhit⟩

private theorem list_forall2_mem_a3 {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hp : ∀ a b, R a b → P a ∧ Q b) :
    (∀ a ∈ l₁, P a) ∧ (∀ b ∈ l₂, Q b) := by
  induction h with
  | nil => exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | cons hr _ ih =>
      exact ⟨fun _ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ (hp _ _ hr).1) (ih.1 _),
        fun _ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ (hp _ _ hr).2) (ih.2 _)⟩

private theorem inTransit_A_none_of_malformed_a3 {t₁ t₂ : List (Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) t₁ t₂) {b : Bool} {hdr : HandshakeHdr} {c : Bytes}
    (hmal : bhMalformedPreKeyForBob b hdr c = true) :
    t₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none ∧
    t₂.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none := by
  have hdec := bhMalformedPreKeyForBob_imp_decode_none hmal
  have hhd_c : c.head? = some wirePrekey := by
    unfold bhMalformedPreKeyForBob at hmal
    rw [hdec] at hmal
    cases c with
    | nil => cases hmal
    | cons _ _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hmal
        simp [hmal.1]
  have hct_ne : ∀ ct : Bytes, (ct = [] ∨ (∃ inner, ct = wireWhisper :: inner) ∨
      ∃ reg hdr' inner', ct = wirePrekey :: (bhExpectedPreKeyMsg reg hdr' inner').bytes) → ct ≠ c := fun _ hct heq => by
    rcases hct with rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp [← heq] at hhd_c
    · simp [← heq, wireWhisper, wirePrekey] at hhd_c
    · have := congrArg bhDecodePreKeyMsgE heq
      rw [bhDecodePreKeyMsgE_wirePrekey_kg, hdec] at this
      cases this
  have hall := list_forall2_mem_a3 h
    (P := fun r => (r.pos.sender == .A && decide (r.ct = c)) = false)
    (Q := fun r => (r.pos.sender == .A && decide (r.ct = c)) = false) fun r₁ r₂ hr => by
      cases hs₁ : r₁.pos.sender with
      | B => simp [(congrArg Pos.sender hr.1).symm.trans hs₁]
      | A =>
          have hs₂ : r₂.pos.sender = .A := (congrArg Pos.sender hr.1).symm.trans hs₁
          rcases hr.2.2 with ⟨hct, hA_ct⟩ | ⟨_, inner, hc₁, hc₂, _⟩
          · rcases hA_ct hs₁ with hnil | ⟨inner, hw, _⟩
            · simp [hs₂, hct_ne r₁.ct (Or.inl hnil), hct_ne r₂.ct (Or.inl (hct ▸ hnil))]
            · simp [hs₂, hct_ne r₁.ct (Or.inr (Or.inl ⟨inner, hw⟩)),
                hct_ne r₂.ct (Or.inr (Or.inl ⟨inner, hct ▸ hw⟩))]
          · simp [hs₂, hct_ne r₁.ct (Or.inr (Or.inr ⟨_, _, _, hc₁⟩)), hct_ne r₂.ct (Or.inr (Or.inr ⟨_, _, _, hc₂⟩))]
  exact ⟨List.find?_eq_none.mpr fun r hm hp => Bool.false_ne_true ((hall.1 r hm).symm.trans hp),
    List.find?_eq_none.mpr fun r hm hp => Bool.false_ne_true ((hall.2 r hm).symm.trans hp)⟩

private theorem list_forall2_filter_pos_a3 {ts₁ ts₂ : List (Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (p : Pos → Bool) :
    List.Forall₂ (TransRel wm) (ts₁.filter fun r => p r.pos) (ts₂.filter fun r => p r.pos) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
      simp only [List.filter_cons, hr.1]
      split_ifs
      · exact .cons hr ih
      · exact ih

private theorem list_forall2_pos_map_a3 {ts₁ ts₂ : List (Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) ts₁ ts₂) : ts₁.map Record.pos = ts₂.map Record.pos := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, ih]

private theorem list_forall2_any_inner_a3 {ts₁ ts₂ : List (Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (inner : Bytes) :
    ts₁.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) =
      ts₂.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, transRel_bhWireInnerBytes hr, ih]

private theorem list_forall2_find_bob_a3 {ts₁ ts₂ : List (Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (c : Bytes) :
    (ts₁.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = none ∧
     ts₂.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = none) ∨
    (∃ r₁ r₂, ts₁.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = some r₁ ∧
      ts₂.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = some r₂ ∧ r₁.pos = r₂.pos) := by
  rcases list_forall2_find?_a3 h (p₁ := fun r : Record (Plain l) Bytes => r.pos.sender == .B && decide (r.ct = c))
      (p₂ := fun r : Record (Plain l) Bytes => r.pos.sender == .B && decide (r.ct = c)) (fun r₁ r₂ hr => by
        rw [hr.1]
        cases hs : r₂.pos.sender with
        | A => rfl
        | B =>
            rcases hr.2.2 with ⟨hct, _⟩ | ⟨hA, _⟩
            · rw [hct]
            · exact absurd ((congrArg Pos.sender hr.1.symm).trans hA) (hs.symm ▸ by decide)) with
    hnone | ⟨r₁, r₂, hs1, hs2, hr, _, _⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨r₁, r₂, hs1, hs2, hr.1⟩

private theorem list_forall2_find_preAccept_a3 {ts₁ ts₂ : List (Record (Plain l) Bytes)}
    (h : List.Forall₂ (TransRel wm) ts₁ ts₂) (inner : Bytes) :
    let c₁ := wirePrekey :: (bhExpectedPreKeyMsg wm.randRegIdA wm.hdr1 inner).bytes
    let c₀ := wirePrekey :: (bhExpectedPreKeyMsg wm.origRegIdA wm.hdr0 inner).bytes
    (ts₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c₁)) = none ∧
     ts₂.find? (fun r => r.pos.sender == .A && decide (r.ct = c₀)) = none) ∨
    (∃ r₁ r₂, ts₁.find? (fun r => r.pos.sender == .A && decide (r.ct = c₁)) = some r₁ ∧
      ts₂.find? (fun r => r.pos.sender == .A && decide (r.ct = c₀)) = some r₂ ∧
      r₁.pos = r₂.pos ∧ inner.length ≤ 1_002_030) := by
  intro c₁ c₀
  rcases list_forall2_find?_a3 h (p₁ := fun r : Record (Plain l) Bytes => r.pos.sender == .A && decide (r.ct = c₁))
      (p₂ := fun r : Record (Plain l) Bytes => r.pos.sender == .A && decide (r.ct = c₀)) (fun r₁ r₂ hr => by
        rw [hr.1]
        cases hs : r₂.pos.sender with
        | B => rfl
        | A =>
            simp only [beq_self_eq_true, Bool.true_and]
            rcases hr.2.2 with ⟨hct, hA_ct⟩ | ⟨_, _, hc₁, hc₂, _⟩
            · rcases hA_ct ((congrArg Pos.sender hr.1).trans hs) with hnil | ⟨inner', hw, _⟩
              · simp [hnil, ← hct, c₁, c₀]
              · simp [hw, ← hct, show wireWhisper :: inner' ≠ c₁ by simp [c₁, wireWhisper, wirePrekey],
                  show wireWhisper :: inner' ≠ c₀ by simp [c₀, wireWhisper, wirePrekey]]
            · have hinj : ∀ reg hdr a b, (wirePrekey :: (bhExpectedPreKeyMsg reg hdr a).bytes =
                  wirePrekey :: (bhExpectedPreKeyMsg reg hdr b).bytes) ↔ a = b := fun _ _ _ _ =>
                ⟨fun heq => by
                  simpa [bhDecodePreKeyMsgE_wirePrekey_kg, bhExpectedPreKeyMsg] using
                    congrArg (Option.map PreKeyMessageFields.inner ∘ bhDecodePreKeyMsgE) heq, fun heq => heq ▸ rfl⟩
              rw [hc₁, hc₂]
              exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, c₁, c₀, hinj])) with
    hnone | ⟨r₁, r₂, hs1, hs2, hr, hp1, _⟩
  · exact Or.inl hnone
  · have hp := (Bool.and_eq_true _ _).mp hp1
    obtain ⟨_, _, hlen⟩ := transRel_inner_props hr (beq_iff_eq.mp hp.1) (by
      rw [of_decide_eq_true hp.2]
      unfold bhWireInnerBytes
      rw [bhDecodePreKeyMsgE_wirePrekey_kg])
    exact Or.inr ⟨r₁, r₂, hs1, hs2, hr.1, hlen⟩

private theorem find_bhAlignTransList_a3 (inner c : Bytes)
    (hc_inner : bhWireInnerBytes c = some inner) (ts : List (Record (Plain l) Bytes)) :
    (bhAlignTransList inner c ts).find? (fun r => r.pos.sender == .A && decide (r.ct = c)) =
      (ts.find? (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner)).map
        (fun r => { r with ct := c }) := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
      unfold bhAlignTransList
      by_cases hmatch : (hd.pos.sender == .A && bhWireInnerBytes hd.ct == some inner) = true
      · have hp := (Bool.and_eq_true _ _).mp hmatch
        simp [hp.1, hp.2]
      · have hct_ne : (hd.pos.sender == .A && decide (hd.ct = c)) = false := by
          by_contra hne
          have hp := (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false hne)
          exact hmatch (by simp [hp.1, of_decide_eq_true hp.2, hc_inner])
        simpa [Bool.eq_false_iff.mpr hmatch, List.find?_cons, hct_ne] using ih

end TransRelLemmas

private structure InstGsRel {S : Setup} {l : Nat} (bi₂ : ModelDriverInstance S l)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (wm : WkgInstMeta) (bobAcc : Bool)
    (gs₁ : GameState KgModPartyState (Plain l) Bytes) (gs₂ : GameState BinState (Plain l) Bytes) : Prop where
  hepoch : gs₁.epoch = gs₂.epoch
  hidx : gs₁.idx = gs₂.idx
  htL : gs₁.tL = gs₂.tL
  htrans : List.Forall₂ (TransRel wm) gs₁.trans gs₂.trans
  hchall : gs₁.chall = gs₂.chall
  hcomp : gs₁.comp = gs₂.comp
  hmaxAcc : gs₁.maxAcc = gs₂.maxAcc
  hb : gs₁.b = gs₂.b
  hwin : gs₁.win = gs₂.win
  hleaks : gs₁.leaks = gs₂.leaks
  hcorrs : gs₁.corrs = gs₂.corrs
  hA : PartyInvA bi₂ wm (gs₁.st .A) (gs₂.st .A)
  hB : PartyInvB bi₂ sigs wm bobAcc (gs₁.st .B) (gs₂.st .B)
  hepochB0 : bobAcc = false → gs₁.epoch .B = 0

private theorem instGsRel_accept_B_withTrans {S : Setup} {l : Nat} {bi₂ : ModelDriverInstance S l}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {wm wm' : WkgInstMeta} {bobAcc : Bool}
    {gs₁ : GameState KgModPartyState (Plain l) Bytes} {gs₂ : GameState BinState (Plain l) Bytes}
    (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂)
    (hA_eq : wm'.randRegIdA = wm.randRegIdA ∧ wm'.randRegIdB = wm.randRegIdB ∧
      wm'.hdr1 = wm.hdr1 ∧ wm'.aliceAcked = wm.aliceAcked)
    {s₁' : KgModPartyState} {s₂' : BinState} (hsB : PartyInvB bi₂ sigs wm' true s₁' s₂')
    (pos : Pos) {tr₁ tr₂ : List (Record (Plain l) Bytes)} (htr : List.Forall₂ (TransRel wm') tr₁ tr₂) :
    InstGsRel bi₂ sigs wm' true
      { gs₁.accept .B s₁' pos with trans := tr₁ } { gs₂.accept .B s₂' pos with trans := tr₂ } :=
  { h with
    hepoch := by simp [GameState.accept, GameState.delete, h.hepoch], htrans := htr,
    hchall := by simp [GameState.accept, GameState.delete, h.hchall],
    hcomp := by simp [GameState.accept, GameState.delete, h.hcomp],
    hmaxAcc := by simp [GameState.accept, GameState.delete, h.hmaxAcc],
    hA := by
      dsimp only [GameState.accept, GameState.delete, Function.update]
      exact ⟨h.hA.hp₁, h.hA.hp₂, h.hA.hep, by
        rw [hA_eq.1, hA_eq.2.1, hA_eq.2.2.1, hA_eq.2.2.2]
        exact h.hA.hbody⟩,
    hB := by simpa [GameState.accept] using hsB,
    hepochB0 := fun hf => by cases hf }

private theorem instGsRel_with_gs {S : Setup} {l : Nat} {bi₂ : ModelDriverInstance S l}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64} {wm : WkgInstMeta} {bobAcc : Bool}
    {gs₁ : GameState KgModPartyState (Plain l) Bytes} {gs₂ : GameState BinState (Plain l) Bytes}
    {gs_opt : Option (GameState BinState (Plain l) Bytes)}
    (h : InstGsRel bi₂ sigs wm bobAcc gs₁ gs₂) : InstGsRel { bi₂ with gs := gs_opt } sigs wm bobAcc gs₁ gs₂ :=
  { h with
    hA := ⟨h.hA.hp₁, h.hA.hp₂, h.hA.hep, h.hA.hbody⟩
    hB := ⟨h.hB.hp₁, h.hB.hp₂, h.hB.hep, h.hB.hbody⟩ }

private theorem sendRM_run_a3 {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sch : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : Nat) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (r : Option (BitVec 512)) (isChall : Bool) (m₀ m₁ : Msg) :
    ((if isChall then challRM (smSchemeCoinLogged sch) Δ qep cfg (P, m₀, m₁, r)
      else transmitRM (smSchemeCoinLogged sch) Δ qep cfg (P, m₀, r)).run gs).run =
      if !(cfg.sendOK gs P) || gs.win then pure ((none, gs), [])
      else (samIfNec r : ProbComp (BitVec 512 × Bool)) >>= fun (coins, bad) =>
        match gs.epMgmt Δ qep P bad with
        | none => pure ((none, gs), [])
        | some s₁ =>
            if isChall && (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) then
              pure ((none, gs), [])
            else
              let m := if isChall then (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀) else m₀
              let out := sch.send (s₁.st P) m coins
              pure ((some out.2, s₁.record Δ P out.1
                ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChall), [coins]) := by
  cases hok : cfg.sendOK gs P with
  | false =>
      cases isChall with
      | false => simp [transmitRM, hok]
      | true => simp [challRM, hok]
  | true =>
      cases hwin : gs.win with
      | true =>
          cases isChall with
          | false => simp [transmitRM, hok, hwin]
          | true => simp [challRM, hok, hwin]
      | false =>
          cases isChall with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, transmitRM, hok, hwin, Bool.not_true, Bool.false_or,
                StateT.run_bind, StateT.run_get, StateT.run_lift, kgWriterT_run_bind, kgWriterT_run_liftM,
                map_eq_bind_pure_comp, Function.comp_apply, pure_bind, bind_assoc, List.nil_append]
              refine bind_congr fun ⟨coins, bad⟩ => ?_
              cases gs.epMgmt Δ qep P bad with
              | none => simp
              | some _ => simp [smSchemeCoinLogged, map_eq_bind_pure_comp, bind_assoc]
          | true =>
              simp only [↓reduceIte, challRM, hok, hwin, Bool.false_eq_true, Bool.not_true, Bool.false_or,
                StateT.run_bind, StateT.run_get, StateT.run_lift, kgWriterT_run_bind, kgWriterT_run_liftM,
                map_eq_bind_pure_comp, Function.comp_apply, pure_bind, bind_assoc, List.nil_append]
              refine bind_congr fun ⟨coins, bad⟩ => ?_
              cases gs.epMgmt Δ qep P bad with
              | none => simp
              | some s₁ =>
                  by_cases hch : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
                  · simp [hch]
                  · simp [hch, smSchemeCoinLogged, map_eq_bind_pure_comp, bind_assoc]

private theorem deliverRM_run_a3 {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (cfg : ConfigR St Msg C)
    (hmust : ∀ s P r, cfg.must s P r = false) (gs : GameState St Msg C) (P : Party) (c : C) :
    ((deliverRM (smSchemeCoinLogged sch) cfg (P, c)).run gs).run =
      if gs.win then pure ((none, gs), [])
      else match gs.inTransit P.other c with
        | none => pure ((none, gs), [])
        | some r => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
            match sch.receive (gs.st P) c rc with
            | none => pure ((some .rejected, gs), [])
            | some (st', t', i', m') =>
                pure ((some (.accepted t' i' (if gs.chall.contains r.pos then none else some m')),
                  gs.accept P st' r.pos), []) := by
  unfold deliverRM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hwin : gs.win = true
  · simp [hwin]
  simp only [hwin, Bool.false_eq_true, ↓reduceIte]
  cases gs.inTransit P.other c with
  | none => simp
  | some _ =>
      simp only [hmust, Bool.and_false, smSchemeCoinLogged, StateT.run_bind, StateT.run_lift, kgWriterT_run_bind,
        kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, List.nil_append]
      refine bind_congr fun rc => ?_
      cases sch.receive (gs.st P) c rc with
      | none => simp
      | some _ => simp

private theorem injectRM_run_a3 {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (Δ qep : Nat) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (P : Party) (c : C) :
    ((injectRM (smSchemeCoinLogged sch) Δ qep cfg (P, c)).run gs).run =
      if gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c) then pure ((none, gs), [])
      else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        match sch.receive (gs.st P) c rc with
        | none => pure ((some .rejected, gs), [])
        | some (st', t', i', m') =>
            if qep + 1 < t' then pure ((some .rejected, gs), [])
            else if gs.trivial Δ ⟨P.other, t', i'⟩ then
              pure ((some (.accepted t' i' (some m')), gs.accept P st' ⟨P.other, t', i'⟩), [])
            else if cfg.base.injectFull t' then pure ((some .rejected, { gs with win := true }), [])
            else pure ((some .rejected, gs), []) := by
  unfold injectRM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hskip : (gs.win || (gs.inTransit P.other c).isSome || !gs.safeInj Δ || !cfg.injOK c) = true
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte, smSchemeCoinLogged, StateT.run_bind, StateT.run_lift,
      kgWriterT_run_bind, kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_apply,
      bind_assoc, pure_bind, List.nil_append]
    refine bind_congr fun rc => ?_
    cases sch.receive (gs.st P) c rc with
    | none => simp
    | some _ =>
        dsimp only
        split_ifs
        · simp
        · simp
        · simp
        · simp

private theorem corrRM_run_a3 {St St' Msg C : Type} (proj : St' → St) (cfg : ConfigR St' Msg C)
    (gs : GameState St' Msg C) (P : Party) :
    ((liftStateT (n := CoinLogM) (Option.map proj <$> corrR cfg P)).run gs).run =
      if gs.win || !(gs.corrAllowed P) || (cfg.r1 && inWindow gs P) || !(cfg.corrOK gs P) then
        pure ((none, gs), [])
      else pure ((some (proj (gs.st P)), gs.afterCorr P), []) := by
  unfold liftStateT
  change (liftM ((Option.map proj <$> corrR cfg P).run gs) : CoinLogM _).run = _
  rw [kgWriterT_run_liftM]
  unfold corrR
  simp only [StateT.run_map, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp
  · simp

private theorem bhWireInnerBytes_of_partnered_a3 (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : HandshakeHdr) (c inner : Bytes)
    (hp : bhPartneredInnerBytes bobAcc regIdA hdr c = some inner) :
    bhWireInnerBytes c = some inner := by
  unfold bhPartneredInnerBytes at hp
  unfold bhWireInnerBytes
  cases hdec : bhDecodePreKeyMsgE c with
  | some _ =>
      rw [hdec] at hp
      dsimp only at hp
      split_ifs at hp
      · exact Option.some.inj hp ▸ rfl
      · exact Option.some.inj hp ▸ rfl
  | none =>
      rw [hdec] at hp
      cases bobAcc with
      | false => cases hp
      | true => exact hp

private theorem bhAlignTransForBob_props_a3 {St Msg : Type} (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : HandshakeHdr) (c : Bytes) (gs : GameState St Msg Bytes) :
    (bhAlignTransForBob bobAcc regIdA hdr c gs).win = gs.win ∧
    (∀ p, (bhAlignTransForBob bobAcc regIdA hdr c gs).st p = gs.st p) ∧
    (bhAlignTransForBob bobAcc regIdA hdr c gs).chall = gs.chall ∧
    { bhAlignTransForBob bobAcc regIdA hdr c gs with trans := gs.trans } = gs ∧
    (∀ (p : Party) (s' : St) (pos : Pos) (t : List (Record Msg Bytes)),
      { (bhAlignTransForBob bobAcc regIdA hdr c gs).accept p s' pos with trans := t } =
      { gs.accept p s' pos with trans := t }) := by
  unfold bhAlignTransForBob
  cases bobAcc with
  | false => exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | true =>
      dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases bhPartneredInnerBytes true regIdA hdr c with
      | none => exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
      | some _ => exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩


/-! ### 4.5 Coupling relations (`InstRel`, `KeyIndDataInv`, `HopA3Rel`), fused RHS, and SM step -/

private structure InstRel {S : Setup} {l : Nat} (kst₂ : SignalPqxdh.KeyIndState S)
    (bi₁ : KgModInst S l) (im₁ : ModelDriverInstanceMeta S)
    (bi₂ : ModelDriverInstance S l) (im₂ : ModelDriverInstanceMeta S) (wm : WkgInstMeta) : Prop where
  hsid : bi₁.sid = bi₂.sid
  hhdr : bi₁.hdr = shiftHdrUp bi₂.hdr
  hidB : bi₁.idBBytes = bi₂.idBBytes
  hrespSlot : bi₁.respSlot = bi₂.respSlot
  hregA : bi₁.regIdA = wm.randRegIdA
  hregB : bi₁.regIdB = wm.randRegIdB
  horigRegA : wm.origRegIdA = bi₂.meA.regId
  hhdr0 : wm.hdr0 = bi₂.hdr
  hhdr1 : wm.hdr1 = shiftHdrUp bi₂.hdr
  hrespPrin : im₁.respPrin = im₂.respPrin
  hrespSpkIdx : im₁.respSpkIdx = im₂.respSpkIdx
  hbobAcc_im : im₁.bobAccepted = im₂.bobAccepted
  hikACorr : im₁.ikACorrAtAccept = im₂.ikACorrAtAccept
  hopkId_im : im₁.instOpkId? = im₂.instOpkId?.map (· + 1)
  hopkId_lt : ∀ id, im₂.instOpkId? = some id → id.toNat < 100
  hspk0 : bi₂.hdr.spkId = 0
  hpq0 : bi₂.hdr.pqspkId = 0
  hkeysSpk0 : bi₂.keysB.spkId = 0#32
  hkeysKpk0 : bi₂.keysB.kpkId = 0#32
  hopkMatch : bi₂.hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = bi₂.keysB.opk.map Prod.fst
  hopkLt : ∀ i sk, bi₂.keysB.opk = some (i, sk) → i.toNat < 100
  hrespSpkSome : (kst₂.spkBundles.find? (fun (idx, _) =>
    idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))).isSome = true
  hgs : ∃ gs₁ gs₂, bi₁.gs = some gs₁ ∧ bi₂.gs = some gs₂ ∧ gs₁.b = gs₂.b ∧ gs₁.win = gs₂.win ∧
    (im₂.ikACorrAtAccept = false → wm.bobAcc = im₂.bobAccepted ∧
      InstGsRel bi₂ (CryptoVerification.E2E.cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted gs₁ gs₂)

private structure KeyIndDataInv (S : Setup) (l : Nat)
    (ds₂ : ModelDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop where
  hprin_wf : ∀ p ∈ kst₂.principals, p.2.secIKA0.length = 32 ∧
    p.2.ikAPk = P_a3.x25519Base p.2.secIKA0 ∧ p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk
  hprins_any : ∀ u : Fin S.N_id,
    ds₂.prins.any (fun (u', _) => u' == u) = kst₂.principals.any (fun (idx, _) => idx == u.val)
  hprins_nodup : (ds₂.prins.map Prod.fst).Nodup
  hprins_mem : ∀ u pk, (u, pk) ∈ ds₂.prins →
    ∃ e, kst₂.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) ∧ e.ikAPk = pk
  hspk_wf : ∀ b ∈ kst₂.spkBundles, b.2.spkSk.length = 32 ∧ b.2.spkPk = P_a3.x25519Base b.2.spkSk ∧
    b.2.pqspkPk.length = 1568 ∧ b.2.pqspkSk.length = 3168 ∧ b.2.spkSig.length = 64 ∧ b.2.pqspkSig.length = 64 ∧
    ∃ pe, kst₂.principals.find? (fun (idx, _) => idx == b.1.1) = some (b.1.1, pe) ∧
      P_a3.sigVerify pe.ikAPk (SignalPqxdh.encodeEC b.2.spkPk) b.2.spkSig = true ∧
      P_a3.sigVerify pe.ikAPk (SignalPqxdh.encodeKEM b.2.pqspkPk) b.2.pqspkSig = true
  hbundles_mem : ∀ u j spkB pqspkB, ((u, j), (spkB, pqspkB)) ∈ ds₂.bundles →
    ∃ e, kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) =
      some ((u.val, j.val), e) ∧ e.spkPk = spkB ∧ e.pqspkPk = pqspkB
  hopk_wf : ∀ o ∈ kst₂.opkEntries, o.2.opkSk.length = 32 ∧ o.2.opkPk = P_a3.x25519Base o.2.opkSk
  hopks_mem : ∀ u j o pk, ((u, j, o), pk) ∈ ds₂.opks →
    ∃ e, kst₂.opkEntries.find? (fun (idx, _) => idx == (u.val, j.val, o.val)) =
      some ((u.val, j.val, o.val), e) ∧ e.opkPk = pk
  htapes_sess : ∀ x ∈ ds₂.initTapes, kst₂.sessions.any (fun e => e.sid == x.1) = true
  hsends_wf : ∀ x ∈ ds₂.sends, ∃ u_init t_init,
    ds₂.initTapes.find? (fun (s, _, _, _) => s == x.1) = some (x.1, u_init, x.2.1, t_init) ∧
    CryptoVerification.E2E.bhDrvSessionInitPrin? x.1 = some u_init ∧
    (∃ pe, kst₂.principals.find? (fun (idx, _) => idx == u_init.val) = some (u_init.val, pe) ∧
      x.2.2.ikAPk = pe.ikAPk) ∧
    x.2.2.ekAPk = P_a3.x25519Base (CryptoVerification.E2E.tapeEkASk t_init) ∧
    x.2.2.spkId = x.2.1.spkId ∧ x.2.2.pqspkId = x.2.1.pqspkId ∧
    x.2.2.opkId? = x.2.1.opkB?.map Prod.fst ∧
    (∃ ss, P_a3.kemEncaps x.2.1.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) = some (ss, x.2.2.kemCt)) ∧
    P_a3.sigVerify x.2.1.ikB (SignalPqxdh.encodeEC x.2.1.spkB) x.2.1.spkSig = true ∧
    P_a3.sigVerify x.2.1.ikB (SignalPqxdh.encodeKEM x.2.1.pqspkB) x.2.1.pqspkSig = true

private structure HopA3Rel (S : Setup) (l qStart qRem : Nat)
    (ds₁ : KgModDriverState S l) (kst₁ : SignalPqxdh.KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop where
  hkst : kst₁ = liftKst kst₂
  hprins : ds₁.prins = ds₂.prins
  hprins_σ : σ.prins.map (fun (u, pk, _) => (u, pk)) = ds₂.prins
  hregIds : ds₁.prinRegIds = σ.prins.map (fun (u, _, r) => (u, r))
  hbundles : ds₁.bundles = ds₂.bundles
  hbundles_σ : σ.bundles = ds₂.bundles
  hopks : ds₁.opks = ds₂.opks
  hopks_σ : σ.opks = ds₂.opks
  hsends : ds₁.sends = ds₂.sends.map (fun (s, b, h) => (s, shiftBundleUp b, shiftHdrUp h))
  hsends_σ : σ.sends = ds₂.sends
  hinitTapes : ds₁.initTapes = ds₂.initTapes.map (fun (s, u, b, t) => (s, u, shiftBundleUp b, t))
  hcorrPrins : ds₁.corrPrins = ds₂.corrPrins
  hrevSpks : ds₁.revealedSpks = ds₂.revealedSpks
  hconsumedOpks : ds₁.consumedOpks = ds₂.consumedOpks
  hinsts_len : ds₁.insts.length = ds₂.bhInsts.length
  hmeta1_len : ds₁.instMeta.length = ds₂.bhInsts.length
  hmeta2_len : ds₂.instMeta.length = ds₂.bhInsts.length
  hqStart_le : ds₂.bhInsts.length + qRem ≤ qStart
  hσ_none : ∀ j, ds₂.bhInsts.length ≤ j → σ.insts j = none
  hinstRel : ∀ (j : Nat) (hj : j < ds₂.bhInsts.length), ∃ wm, σ.insts j = some wm ∧
    InstRel kst₂ (ds₁.insts[j]'(by omega)) (ds₁.instMeta[j]'(by omega))
      (ds₂.bhInsts[j]'hj) (ds₂.instMeta[j]'(by omega)) wm
  hdata : KeyIndDataInv S l ds₂ kst₂

private noncomputable def rhsFusedImplOf {S : Setup} {ℓ : ℕ} (qStart : ℕ)
    (cliImpl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (preStep : QueryImpl (CliSpec S ℓ) (OracleComp (CliSpec S ℓ))) :
    QueryImpl (CliSpec S ℓ)
      (StateT (WkgState S × ModelDriverState S ℓ) (StateT (KeyIndState S) CoinLogM)) :=
  QueryImpl.mk fun q ⟨σ, ds₂⟩ kst₂ =>
    (fun x => ((x.1.1.1, (x.1.1.2, x.1.2)), x.2)) <$>
      (((simulateQ cliImpl ((simulateQ (wkgHandle S ℓ qStart) (preStep q)).run σ)).run ds₂).run kst₂)

private noncomputable abbrev rhsFusedImpl (S : Setup) (ℓ qStart : ℕ) {Pt : Type}
    (P : Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool) :=
  rhsFusedImplOf qStart
    (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
    (QueryImpl.mk fun q => query (spec := CliSpec S ℓ) q)

@[local simp] private theorem rhs_sim_pure_a3 {S : Setup} {ℓ : ℕ} {α : Type}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (a : α) (ds : ModelDriverState S ℓ) (kst : KeyIndState S) :
    (((simulateQ impl (pure a)).run ds).run kst).run = pure (((a, ds), kst), []) := by
  simp [simulateQ_pure]

private theorem rhs_sim_bind_a3 {S : Setup} {ℓ : ℕ} {α β : Type}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (m : OracleComp (CliSpec S ℓ) α) (k : α → OracleComp (CliSpec S ℓ) β)
    (ds : ModelDriverState S ℓ) (kst : KeyIndState S) :
    (((simulateQ impl (m >>= k)).run ds).run kst).run =
      ((((simulateQ impl m).run ds).run kst).run >>= fun (((a, ds'), kst'), w₁) =>
        (((simulateQ impl (k a)).run ds').run kst').run >>= fun (res, w₂) => pure (res, w₁ ++ w₂)) := by
  simp only [simulateQ_bind, StateT.run_bind, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_def]

@[local simp] private theorem rhs_sim_query_a3 {S : Setup} {ℓ : ℕ}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ)) (q : (CliSpec S ℓ).Domain)
    (ds : ModelDriverState S ℓ) (kst : KeyIndState S) :
    (((simulateQ impl (query (spec := CliSpec S ℓ) q)).run ds).run kst).run = (((impl q).run ds).run kst).run := by
  simp [simulateQ_query]

private theorem rhsFusedImplOf_run_a3 {S : Setup} {ℓ qStart : ℕ}
    (cliImpl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (preStep : QueryImpl (CliSpec S ℓ) (OracleComp (CliSpec S ℓ))) (q : (CliSpec S ℓ).Domain)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S) :
    (((rhsFusedImplOf qStart cliImpl preStep q).run (σ, ds₂)).run kst₂).run =
      (((simulateQ cliImpl ((simulateQ (wkgHandle S ℓ qStart) (preStep q)).run σ)).run ds₂).run kst₂).run >>=
          fun ((((r, σ'), ds₂'), kst₂'), w) => pure (((r, (σ', ds₂')), kst₂'), w) := by
  unfold rhsFusedImplOf
  dsimp only [StateT.run]
  rw [map_eq_bind_pure_comp, kgWriterT_run_bind]
  simp only [Function.comp_def, kgWriterT_run_pure, map_pure, List.append_nil]

@[local simp] private theorem simulateQ_wkgHandle_query {S : Setup} {ℓ qStart : ℕ}
    (q : (CliSpec S ℓ).Domain) :
    simulateQ (wkgHandle S ℓ qStart) (query (spec := CliSpec S ℓ) q) = wkgHandle S ℓ qStart q := by
  simp [simulateQ_query]

private theorem rhsFusedImpl_run_a3 {S : Setup} {ℓ qStart : ℕ} {Pt : Type}
    (P : Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool) (q : (CliSpec S ℓ).Domain)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S) :
    (((rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b q).run (σ, ds₂)).run kst₂).run =
      (((simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
        ((wkgHandle S ℓ qStart q).run σ)).run ds₂).run kst₂).run >>=
          fun ((((r, σ'), ds₂'), kst₂'), w) => pure (((r, (σ', ds₂')), kst₂'), w) := by
  rw [rhsFusedImpl, rhsFusedImplOf_run_a3, simulateQ_wkgHandle_query]

private theorem wkgState_update_self_a3 {S : Setup} (σ : WkgState S) (i : ℕ) {wm : WkgInstMeta}
    (hwm : σ.insts i = some wm) :
    ({ σ with insts := fun j => if j = i then some wm else σ.insts j } : WkgState S) = σ := by
  cases σ
  simp only [WkgState.mk.injEq, true_and]
  funext j
  split_ifs with hji
  · subst hji
    exact hwm.symm
  · rfl

section HopA3RelHelpers

variable {S : Setup} {l qStart qRem : Nat}
  {ds₁ : KgModDriverState S l} {kst₁ : KeyIndState S}
  {σ : WkgState S} {ds₂ : ModelDriverState S l} {kst₂ : KeyIndState S}

private theorem hopA3Rel_clean_eq (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (i : Nat) :
    kgModDrvInstClean ds₁ i = bhDrvInstClean ds₂ i := by
  have hl1 := hRel.hinsts_len
  have hm1 := hRel.hmeta1_len
  have hm2 := hRel.hmeta2_len
  unfold kgModDrvInstClean bhDrvInstClean
  by_cases hi : i < ds₂.bhInsts.length
  · obtain ⟨wm, _, hI⟩ := hRel.hinstRel i hi
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
    dsimp only
    rw [hI.hsid, hI.hikACorr, hI.hbobAcc_im, hI.hrespSlot, hRel.hrevSpks]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem hopA3Rel_ikACorr_eq (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
    {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm) :
    kgModInstIkACorrupted ds₁ bi₁ = bhInstIkACorrupted ds₂ bi₂ := by
  unfold kgModInstIkACorrupted bhInstIkACorrupted
  rw [hI.hsid, show bi₁.hdr.ikAPk = bi₂.hdr.ikAPk from (congrArg HandshakeHdr.ikAPk hI.hhdr).trans rfl,
    hRel.hcorrPrins, hRel.hprins]
  rfl

private theorem hopA3Rel_update_inst (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    (i : Nat) (hi : i < ds₂.bhInsts.length)
    (bi₁' : KgModInst S l) (im₁' : ModelDriverInstanceMeta S)
    (bi₂' : ModelDriverInstance S l) (im₂' : ModelDriverInstanceMeta S) (wm' : WkgInstMeta)
    (hI' : InstRel kst₂ bi₁' im₁' bi₂' im₂' wm') :
    HopA3Rel S l qStart qRem
      { ds₁ with insts := ds₁.insts.set i bi₁', instMeta := ds₁.instMeta.set i im₁' } kst₁
      { σ with insts := fun j => if j = i then some wm' else σ.insts j }
      { ds₂ with bhInsts := ds₂.bhInsts.set i bi₂', instMeta := ds₂.instMeta.set i im₂' } kst₂ :=
  { hRel with
    hinsts_len := by simp [hRel.hinsts_len], hmeta1_len := by simp [hRel.hmeta1_len],
    hmeta2_len := by simp [hRel.hmeta2_len], hqStart_le := by simpa using hRel.hqStart_le,
    hσ_none := fun j hj => by
      have hne : j ≠ i := by
        simp only [List.length_set] at hj
        omega
      simp [hne, hRel.hσ_none j (by simpa using hj)],
    hinstRel := fun j hj => by
      simp only [List.length_set] at hj
      by_cases hji : j = i
      · subst hji
        exact ⟨wm', by simp, by simpa [List.getElem_set_self] using hI'⟩
      · obtain ⟨wm, hwm, hIj⟩ := hRel.hinstRel j hj
        exact ⟨wm, by simp [hji, hwm], by simpa [List.getElem_set_ne (Ne.symm hji)] using hIj⟩,
    hdata := { hRel.hdata with } }

private theorem hopA3Rel_insts_any (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    {p₁ : KgModInst S l → Bool} {p₂ : ModelDriverInstance S l → Bool}
    (hp : ∀ (bi₁ : KgModInst S l) (im₁ : ModelDriverInstanceMeta S) (bi₂ : ModelDriverInstance S l)
      (im₂ : ModelDriverInstanceMeta S) (wm : WkgInstMeta), InstRel kst₂ bi₁ im₁ bi₂ im₂ wm → p₁ bi₁ = p₂ bi₂) :
    ds₁.insts.any p₁ = ds₂.bhInsts.any p₂ :=
  list_any_iff_of_len hRel.hinsts_len fun idx hidx => by
    obtain ⟨wm, _, hI⟩ := hRel.hinstRel idx hidx
    exact hp _ _ _ _ wm hI

private theorem hopA3Rel_instMeta_any (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    {p₁ p₂ : ModelDriverInstanceMeta S → Bool}
    (hp : ∀ (bi₁ : KgModInst S l) (im₁ : ModelDriverInstanceMeta S) (bi₂ : ModelDriverInstance S l)
      (im₂ : ModelDriverInstanceMeta S) (wm : WkgInstMeta), InstRel kst₂ bi₁ im₁ bi₂ im₂ wm → p₁ im₁ = p₂ im₂) :
    ds₁.instMeta.any p₁ = ds₂.instMeta.any p₂ :=
  list_any_iff_of_len (hRel.hmeta1_len.trans hRel.hmeta2_len.symm) fun idx hidx => by
    obtain ⟨wm, _, hI⟩ := hRel.hinstRel idx (hRel.hmeta2_len ▸ hidx)
    exact hp _ _ _ _ wm hI

private theorem kgModDrvGuard_eq_bhDrvGuard_a3 (hSetup : SetupMatchesKeygen S)
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (sid : SessionId S) :
    kgModDrvGuard ds₁ sid = (bhDrvGuard ds₂ sid).map
      fun (hdr, bnd, (u, j)) => (shiftHdrUp hdr, shiftBundleUp bnd, (u, j)) := by
  have hsid_any : ds₁.insts.any (fun bi => bi.sid == sid) = ds₂.bhInsts.any (fun bi => bi.sid == sid) :=
    hopA3Rel_insts_any hRel fun _ _ _ _ _ hI => by simp [hI.hsid]
  unfold kgModDrvGuard bhDrvGuard
  rw [hsid_any]
  cases ds₂.bhInsts.any (fun bi => bi.sid == sid) with
  | true => rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hRel.hsends,
        list_find?_map_pred (fun (s, b, h) => (s, shiftBundleUp b, shiftHdrUp h))
          (fun (s, _, _) => s == sid) (fun (s, _, _) => s == sid) (fun _ => rfl) ds₂.sends]
      cases ds₂.sends.find? (fun (s, _, _) => s == sid) with
      | none => rfl
      | some sb =>
          rcases sb with ⟨_, bnd, hdr⟩
          simp only [Option.map_some]
          rw [show ds₁.insts.any (fun bi => bi.hdr.ekAPk == (shiftHdrUp hdr).ekAPk) =
              ds₂.bhInsts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) from
            hopA3Rel_insts_any hRel fun _ _ _ _ _ hI => by simp [hI.hhdr, shiftHdrUp]]
          cases ds₂.bhInsts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) with
          | true => rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hRel.hbundles]
              rw [show ds₂.bundles.find? (fun x => x.2.1 == (shiftBundleUp bnd).spkB &&
                    x.2.2 == (shiftBundleUp bnd).pqspkB &&
                    (shiftHdrUp hdr).spkId == UInt32.ofNat (x.1.2.val + 1) &&
                    (shiftHdrUp hdr).pqspkId == UInt32.ofNat (x.1.2.val + 1)) =
                  ds₂.bundles.find? (fun x => x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
                    hdr.spkId == UInt32.ofNat x.1.2.val && hdr.pqspkId == UInt32.ofNat x.1.2.val) by
                congr 1
                funext ⟨⟨_, _⟩, ⟨_, _⟩⟩
                simp only [shiftBundleUp, shiftHdrUp, u32_ofNat_add_one_a3, u32_add_one_eq_iff_a3]]
              cases ds₂.bundles.find? (fun x => x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
                  hdr.spkId == UInt32.ofNat x.1.2.val && hdr.pqspkId == UInt32.ofNat x.1.2.val) with
              | none => rfl
              | some ub =>
                  rcases ub with ⟨⟨u, j⟩, _⟩
                  have hopk : keygenBaseOpkOk ds₁.toModelDriverBase u j (shiftBundleUp bnd) =
                      bhBaseOpkOk ds₂.toModelDriverBase u j bnd := by
                    unfold keygenBaseOpkOk bhBaseOpkOk shiftBundleUp
                    rw [hRel.hopks]
                    cases bnd.opkB? with
                    | none => rfl
                    | some p =>
                        rcases p with ⟨opkId, opkPk⟩
                        simp only [Option.map_some]
                        congr 1
                        funext ⟨⟨_, _, o⟩, _⟩
                        have ho_lt : o.val < 100 := lt_of_lt_of_le o.isLt hSetup.2.2
                        simp only [u32_ofNat_add_one_a3, u32_add_one_eq_iff_a3]
                        cases heq : (UInt32.ofNat o.val == opkId) with
                        | false => simp
                        | true =>
                            have h2 : opkId.toNat = o.val :=
                              (congrArg UInt32.toNat (beq_iff_eq.mp heq)).symm.trans (Nat.mod_eq_of_lt (by omega))
                            simp [u32_add_one_toNat_a3 (by omega : opkId.toNat < 100), h2]
                  dsimp only
                  rw [hRel.hprins, hopk, hRel.hcorrPrins,
                    show (shiftBundleUp bnd).ikB = bnd.ikB from rfl,
                    show (shiftBundleUp bnd).opkB?.isSome = bnd.opkB?.isSome by simp [shiftBundleUp]]
                  cases hopk_ok : bhBaseOpkOk ds₂.toModelDriverBase u j bnd with
                  | false => simp
                  | true =>
                      have havail : keygenOpkAvailable ds₁.instMeta ds₁.consumedOpks u j (shiftBundleUp bnd) =
                          bhOpkAvailable ds₂.instMeta ds₂.consumedOpks u j bnd := by
                        unfold keygenOpkAvailable bhOpkAvailable
                        cases hbo : bnd.opkB? with
                        | none => simp [shiftBundleUp, hbo]
                        | some p =>
                            rcases p with ⟨opkId, _⟩
                            simp only [shiftBundleUp, hbo, Option.map_some]
                            obtain ⟨o, _, _, honat⟩ := by simpa [bhBaseOpkOk, hbo] using hopk_ok
                            have ho_lt : o.val < 100 := lt_of_lt_of_le o.isLt hSetup.2.2
                            rw [show ds₁.instMeta.any (fun im => im.respPrin == some u &&
                                  im.respSpkIdx == some j && im.instOpkId? == some (opkId + 1)) =
                                ds₂.instMeta.any (fun im => im.respPrin == some u &&
                                  im.respSpkIdx == some j && im.instOpkId? == some opkId) from
                              hopA3Rel_instMeta_any hRel fun _ _ _ im₂ _ hI => by
                                rw [hI.hrespPrin, hI.hrespSpkIdx, hI.hopkId_im]
                                cases im₂.instOpkId? with
                                | none => simp
                                | some id₂ => simp [u32_add_one_eq_iff_a3 id₂ opkId],
                              hRel.hconsumedOpks]
                            congr 3
                            funext ⟨_, _, _⟩
                            simp only [u32_add_one_toNat_a3 (by omega : opkId.toNat < 100)]
                            exact Bool.eq_iff_iff.mpr (by
                              simp only [Bool.and_eq_true, beq_iff_eq]
                              omega)
                      rw [havail]
                      split_ifs
                      · rfl
                      · rfl

end HopA3RelHelpers

private theorem wkgWithInst_run_some_a3 {S : Setup} {ℓ : ℕ} {α : Type}
    {qStart i : ℕ} {d : α} {f : WkgState S → WkgInstMeta → StateT (WkgState S) (OracleComp (CliSpec S ℓ)) α}
    {σ : WkgState S} {wm : WkgInstMeta} (hi : i < qStart) (hwm : σ.insts i = some wm) :
    (wkgWithInst qStart i d f).run σ = (f σ wm).run σ := by
  unfold wkgWithInst
  simp only [hi, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, pure_bind, hwm]

private theorem rhs_sim_lift_query_bind_const_a3 {S : Setup} {ℓ : ℕ} {β : Type}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (σ : WkgState S) (ds₂ ds₂' : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    {q : (CliSpec S ℓ).Domain} {r : (CliSpec S ℓ).Range q}
    (hcli : (((impl q).run ds₂).run kst₂).run = pure (((r, ds₂'), kst₂), []))
    (k : (CliSpec S ℓ).Range q → StateT (WkgState S) (OracleComp (CliSpec S ℓ)) β)
    (b : β) (hk : (k r).run σ = pure (b, σ)) :
    (((simulateQ impl ((StateT.lift (query (spec := CliSpec S ℓ) q) >>= k).run σ)).run ds₂).run kst₂).run >>=
      (fun ((((x, σ'), ds'), kst'), w) => pure (((x, (σ', ds')), kst'), w)) =
    pure (((b, (σ, ds₂')), kst₂), []) := by
  rw [StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_bind_a3, rhs_sim_query_a3, hcli, bind_assoc]
  simp only [pure_bind, rhs_sim_pure_a3, hk, List.append_nil]

private theorem rhs_sim_lift_query_const_a3 {S : Setup} {ℓ : ℕ}
    (impl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (σ : WkgState S) (ds₂ ds₂' : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    {q : (CliSpec S ℓ).Domain} {r : (CliSpec S ℓ).Range q}
    (hcli : (((impl q).run ds₂).run kst₂).run = pure (((r, ds₂'), kst₂), [])) :
    (((simulateQ impl ((StateT.lift (query (spec := CliSpec S ℓ) q)).run σ)).run ds₂).run kst₂).run >>=
      (fun ((((x, σ'), ds'), kst'), w) => pure (((x, (σ', ds')), kst'), w)) =
    pure (((r, (σ, ds₂')), kst₂), []) := by
  rw [StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3, hcli, bind_assoc]
  simp only [pure_bind, rhs_sim_pure_a3, List.append_nil]

private theorem rhsFused_sm_const_a3 {S : Setup} {ℓ qep qStart : ℕ} {Pt : Type}
    (P : Primitives) (run₀ : CliRun) (W : PEParams) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (b : Bool)
    (σ : WkgState S) (ds₂ ds₂' : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (i : ℕ) (hi_lt : i < qStart) (wm : WkgInstMeta) (hwm : σ.insts i = some wm) (sq : (SmSpec ℓ).Domain)
    (hcli_same : ∀ sq', (bhIsBobRecvSMQuery sq = true → bhIsBobRecvSMQuery sq' = true) →
      (sq' = sq ∨ (∃ c', sq' = .inl (.inl (.inr (.B, c')))) ∨ (∃ c', sq' = .inl (.inr (.B, c')))) →
      (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
        (.inr ⟨i, sq'⟩)).run ds₂).run kst₂).run = pure (((bhSmDefaultWithSpqr sq', ds₂'), kst₂), [])) :
    (((rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b (.inr ⟨i, sq⟩)).run (σ, ds₂)).run kst₂).run =
      pure (((bhSmDefaultWithSpqr sq, (σ, ds₂')), kst₂), []) := by
  rw [rhsFusedImpl_run_a3]
  have h1 := hcli_same sq (fun h => h) (Or.inl rfl)
  unfold wkgHandle
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
    exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ h1 _ _ rfl
  · dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
    exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ h1 _ _ rfl
  · cases p with
    | A =>
        dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
        exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ h1 _ _ rfl
    | B =>
        have hdel : ∀ c', (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
            (.inr ⟨i, .inl (.inl (.inr (.B, c')))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂'), kst₂), []) :=
          fun c' => hcli_same _ (fun _ => rfl) (Or.inr (Or.inl ⟨c', rfl⟩))
        dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
        cases bhDecodePreKeyMsgE c with
        | none => exact rhs_sim_lift_query_const_a3 _ _ _ _ _ (hdel c)
        | some _ =>
            cases bhPartneredInnerBytes wm.bobAcc wm.randRegIdA wm.hdr1 c with
            | none => exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hdel []) _ _ rfl
            | some inner =>
                dsimp only; split_ifs
                · exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hdel []) _ _ rfl
                · exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hdel _) _ _ rfl
                · exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hdel []) _ _ rfl
                · exact rhs_sim_lift_query_const_a3 _ _ _ _ _ (hdel _)
  · cases p with
    | A =>
        dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
        exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ h1 _ _ rfl
    | B =>
        have hinj : ∀ c', (((cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
            (.inr ⟨i, .inl (.inr (.B, c'))⟩)).run ds₂).run kst₂).run = pure (((none, ds₂'), kst₂), []) :=
          fun c' => hcli_same _ (fun _ => rfl) (Or.inr (Or.inr ⟨c', rfl⟩))
        dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
        cases bhDecodePreKeyMsgE c with
        | none => exact rhs_sim_lift_query_const_a3 _ _ _ _ _ (hinj c)
        | some _ =>
            dsimp only
            split_ifs
            · exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hinj []) _ _ rfl
            · cases bhPartneredInnerBytes true wm.randRegIdA wm.hdr1 c with
              | none => exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hinj []) _ _ rfl
              | some _ => exact rhs_sim_lift_query_const_a3 _ _ _ _ _ (hinj _)
            · exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ (hinj []) _ _ rfl
  · dsimp only; rw [wkgWithInst_run_some_a3 hi_lt hwm]
    exact rhs_sim_lift_query_bind_const_a3 _ _ _ _ _ h1 _ _ rfl

private noncomputable abbrev lhsRunA3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (q : (CliSpec S ℓ).Domain) (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S) :=
  (((kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) q).run
    ds₁).run kst₁).run

private noncomputable abbrev rhsRunA3 {S : Setup} {ℓ qep qStart : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (q : (CliSpec S ℓ).Domain) (σ : WkgState S) (ds₂ : ModelDriverState S ℓ)
    (kst₂ : KeyIndState S) :=
  (((rhsFusedImpl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b q).run (σ, ds₂)).run kst₂).run

private noncomputable abbrev cliRunA3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (q : (CliSpec S ℓ).Domain) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S) :=
  (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr
    (fun _ _ _ _ _ => some b) q).run ds₂).run kst₂).run

private structure ProbRel {α β : Type} (R : α → β → Prop) (p₁ : ProbComp α) (p₂ : ProbComp β) : Prop where
  run : ∀ {γ : Type} (k₁ : α → ProbComp γ) (k₂ : β → ProbComp γ),
    (∀ a b, R a b → k₁ a = k₂ b) → (p₁ >>= k₁) = (p₂ >>= k₂)

private theorem ProbRel.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    ProbRel R (pure a) (pure b) := ⟨fun _ _ hk => by
  simp only [pure_bind]
  exact hk a b h⟩

private theorem ProbRel.bind {α₁ α₂ β₁ β₂ : Type} {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop}
    {p₁ : ProbComp α₁} {p₂ : ProbComp α₂} {f₁ : α₁ → ProbComp β₁} {f₂ : α₂ → ProbComp β₂}
    (hp : ProbRel R p₁ p₂) (hf : ∀ a b, R a b → ProbRel S (f₁ a) (f₂ b)) :
    ProbRel S (p₁ >>= f₁) (p₂ >>= f₂) := ⟨fun k₁ k₂ hk => by
  simp only [bind_assoc]
  exact hp.run _ _ fun a b hab => (hf a b hab).run k₁ k₂ hk⟩

private theorem ProbRel.sample {α β₁ β₂ : Type} {R : β₁ → β₂ → Prop} (p : ProbComp α)
    {f₁ : α → ProbComp β₁} {f₂ : α → ProbComp β₂} (hf : ∀ a, ProbRel R (f₁ a) (f₂ a)) :
    ProbRel R (p >>= f₁) (p >>= f₂) := ⟨fun k₁ k₂ hk => by
  simp only [bind_assoc]
  congr 1
  funext a
  exact (hf a).run k₁ k₂ hk⟩

private def StepOutRel (S : Setup) (ℓ qStart qRem' : ℕ) (q : (CliSpec S ℓ).Domain)
    (x₁ : (((CliSpec S ℓ).Range q × KgModDriverState S ℓ) × KeyIndState S) × List (BitVec 512))
    (x₂ : (((CliSpec S ℓ).Range q × (WkgState S × ModelDriverState S ℓ)) × KeyIndState S) ×
      List (BitVec 512)) : Prop :=
  x₁.1.1.1 = x₂.1.1.1 ∧ x₁.2 = x₂.2 ∧
  HopA3Rel S ℓ qStart qRem' x₁.1.1.2 x₁.1.2 x₂.1.1.2.1 x₂.1.1.2.2 x₂.1.2

private abbrev HopStepRel (S : Setup) (ℓ qep qStart qRem' : ℕ) {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (q : (CliSpec S ℓ).Domain) (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S) : Prop :=
  ProbRel (StepOutRel S ℓ qStart qRem' q)
    (lhsRunA3 (qep := qep) decT encT b q ds₁ kst₁)
    (rhsRunA3 (qep := qep) (qStart := qStart) run₀ decT encT b q σ ds₂ kst₂)

private theorem rhsRunA3_of_wkg_post {S : Setup} {ℓ qep qStart : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    {q q' : (CliSpec S ℓ).Domain}
    (post : (CliSpec S ℓ).Range q' → (CliSpec S ℓ).Range q × WkgState S)
    (hw : (wkgHandle S ℓ qStart q).run σ =
      query (spec := CliSpec S ℓ) q' >>= fun r => pure (post r)) :
    rhsRunA3 (qep := qep) (qStart := qStart) run₀ decT encT b q σ ds₂ kst₂ =
      cliRunA3 (qep := qep) run₀ decT encT b q' ds₂ kst₂ >>=
        fun (((r, ds₂'), kst₂'), w) =>
          let p := post r
          pure (((p.1, (p.2, ds₂')), kst₂'), w) := by
  unfold rhsRunA3 cliRunA3
  rw [rhsFusedImpl_run_a3, hw, rhs_sim_bind_a3, rhs_sim_query_a3, bind_assoc]
  congr 1
  funext ⟨⟨⟨r, ds₂'⟩, kst₂'⟩, w⟩
  simp only [rhs_sim_pure_a3, pure_bind, List.append_nil]

private theorem cliRunA3_unif_a3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (n : ℕ) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S) :
    (((cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b) (.inl (.inl (.inl n)))).run ds₂).run kst₂).run =
      (QueryImpl.ofLift unifSpec ProbComp n) >>= fun r => pure (((r, ds₂), kst₂), []) := by
  change (((StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp n)) :
    BHDrvMCoinLogged S ℓ _).run ds₂).run kst₂).run = _
  rw [st2_run_lift_prob, map_eq_bind_pure_comp]
  rfl

private structure SmCtx (S : Setup) (ℓ qep qStart qRem : ℕ) {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool) where
  ds₁ : KgModDriverState S ℓ
  kst₁ : KeyIndState S
  σ : WkgState S
  ds₂ : ModelDriverState S ℓ
  kst₂ : KeyIndState S
  hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂
  i : ℕ
  hi : i < ds₂.bhInsts.length
  bi₁ : KgModInst S ℓ
  im₁ : ModelDriverInstanceMeta S
  bi₂ : ModelDriverInstance S ℓ
  im₂ : ModelDriverInstanceMeta S
  wm : WkgInstMeta
  gs₁ : GameState KgModPartyState (Plain ℓ) Bytes
  gs₂ : GameState BinState (Plain ℓ) Bytes
  hbi₁ : ds₁.insts[i]? = some bi₁
  him₁ : ds₁.instMeta[i]? = some im₁
  hbi₂ : ds₂.bhInsts[i]? = some bi₂
  him₂ : ds₂.instMeta[i]? = some im₂
  hwm : σ.insts i = some wm
  hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm
  hgs₁ : bi₁.gs = some gs₁
  hgs₂ : bi₂.gs = some gs₂
  hGs : InstGsRel bi₂ (cliPqSigsOf kst₂ bi₂) wm im₂.bobAccepted gs₁ gs₂
  hwm_acc : wm.bobAcc = im₂.bobAccepted
  hclean : bhDrvInstClean ds₂ i = true

section SmSteps

variable {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt : Type}
  {run₀ : CliRun} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {b : Bool}
  (ctx : SmCtx S ℓ qep qStart qRem run₀ decT encT b)

private abbrev SmCtx.sigs := cliPqSigsOf ctx.kst₂ ctx.bi₂
private noncomputable abbrev SmCtx.kgSch := smSchemeCoinLogged
  (kgModScheme X_a3 realPEParams ℓ ctx.bi₁.regIdA ctx.bi₁.hdr (ctx.gs₁.st .A) (ctx.gs₁.st .B))
private noncomputable abbrev SmCtx.cliSch := smSchemeCoinLogged
  (cliPqScheme run₀ realPEParams ℓ ctx.bi₂ ctx.sigs ctx.bi₂.stA0 ctx.bi₂.stB0)
private abbrev SmCtx.kgCfg (_ : SmCtx S ℓ qep qStart qRem run₀ decT encT b) :=
  kgModConfigSpkS (Msg := Plain ℓ) decT encT
private abbrev SmCtx.cliCfg (_ : SmCtx S ℓ qep qStart qRem run₀ decT encT b) :=
  bhConfigSpkS (Msg := Plain ℓ) decT encT
private abbrev SmCtx.stepRel (sq : (SmSpec ℓ).Domain) :=
  HopStepRel S ℓ qep qStart qRem run₀ decT encT b (.inr ⟨ctx.i, sq⟩) ctx.ds₁ ctx.kst₁ ctx.σ ctx.ds₂ ctx.kst₂
private abbrev SmCtx.wkgRun (sq : (SmSpec ℓ).Domain) := (wkgHandle S ℓ qStart (.inr ⟨ctx.i, sq⟩)).run ctx.σ
private abbrev SmCtx.bobRcvRel (wm' : WkgInstMeta) (c₁ c₂ : Bytes) : Prop :=
  ∀ rc, RcvRel run₀ X_a3 ctx.bi₂ ctx.sigs ctx.wm (ctx.gs₁.st .B) (ctx.gs₂.st .B) c₁ c₂
    (fun s₁' s₂' _ _ _ => PartyInvB ctx.bi₂ ctx.sigs wm' true s₁' s₂') rc

private abbrev SmCtx.ds₁Set (gs' : GameState KgModPartyState (Plain ℓ) Bytes)
    (im' : ModelDriverInstanceMeta S := ctx.im₁) : KgModDriverState S ℓ :=
  { ctx.ds₁ with
    insts := ctx.ds₁.insts.set ctx.i { ctx.bi₁ with gs := some gs' }
    instMeta := ctx.ds₁.instMeta.set ctx.i im' }

private abbrev SmCtx.ds₂Set (gs' : GameState BinState (Plain ℓ) Bytes)
    (im' : ModelDriverInstanceMeta S := ctx.im₂) : ModelDriverState S ℓ :=
  { ctx.ds₂ with
    bhInsts := ctx.ds₂.bhInsts.set ctx.i { ctx.bi₂ with gs := some gs' }
    instMeta := ctx.ds₂.instMeta.set ctx.i im' }

private theorem SmCtx.kgRcv_eq (p : Party) (c : Bytes) (rc : BitVec 256) :
    kgModReceive X_a3 realPEParams ℓ ctx.bi₁.regIdA ctx.bi₁.hdr (ctx.gs₁.st p) c rc =
      kgModReceive X_a3 realPEParams ℓ ctx.wm.randRegIdA ctx.wm.hdr1 (ctx.gs₁.st p) c rc := by
  rw [ctx.hI.hregA, ctx.hI.hhdr, ctx.hI.hhdr1]

private theorem SmCtx.ds₁SetSelf : ctx.ds₁Set ctx.gs₁ = ctx.ds₁ := by
  obtain ⟨hi1, hb1⟩ := List.getElem?_eq_some_iff.mp ctx.hbi₁
  obtain ⟨hm1, hm1_eq⟩ := List.getElem?_eq_some_iff.mp ctx.him₁
  have hbi_eq : ({ ctx.bi₁ with gs := some ctx.gs₁ } : KgModInst S ℓ) = ctx.bi₁ := by
    have hgs := ctx.hgs₁
    generalize ctx.bi₁ = bi at hgs ⊢
    cases bi
    simp_all
  dsimp only [SmCtx.ds₁Set]
  rw [hbi_eq, ← hb1, ← hm1_eq, List.set_getElem_self hi1, List.set_getElem_self hm1]

private theorem SmCtx.relSameGs
    {gs₁' : GameState KgModPartyState (Plain ℓ) Bytes} {gs₂' : GameState BinState (Plain ℓ) Bytes}
    (hGs' : InstGsRel ctx.bi₂ ctx.sigs ctx.wm ctx.im₂.bobAccepted gs₁' gs₂') :
    HopA3Rel S ℓ qStart qRem (ctx.ds₁Set gs₁') ctx.kst₁ ctx.σ (ctx.ds₂Set gs₂') ctx.kst₂ := by
  rw [← wkgState_update_self_a3 ctx.σ ctx.i ctx.hwm]
  exact hopA3Rel_update_inst ctx.hRel ctx.i ctx.hi
    { ctx.bi₁ with gs := some gs₁' } ctx.im₁ { ctx.bi₂ with gs := some gs₂' } ctx.im₂ ctx.wm
    { ctx.hI with hgs := ⟨gs₁', gs₂', rfl, rfl, hGs'.hb, hGs'.hwin, fun _ => ⟨ctx.hwm_acc, instGsRel_with_gs hGs'⟩⟩ }

private theorem SmCtx.lhsLocalRun (sq : (SmSpec ℓ).Domain)
    (hnoEarly : (!ctx.im₂.bobAccepted && bhIsBobRecvSMQuery sq && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false) :
    lhsRunA3 (qep := qep) decT encT b (.inr ⟨ctx.i, sq⟩) ctx.ds₁ ctx.kst₁ =
      (((kgModStepLocalSM S ℓ X_a3 realPEParams qep decT encT ctx.ds₁ ctx.i ctx.bi₁ ctx.im₁ ctx.gs₁ sq).run
        ctx.ds₁).run ctx.kst₁).run := by
  have hclean₁ : kgModDrvInstClean ctx.ds₁ ctx.i = true := by rw [hopA3Rel_clean_eq ctx.hRel ctx.i, ctx.hclean]
  have hnoEarly₁ : (!ctx.im₁.bobAccepted && bhIsBobRecvSMQuery sq && kgModInstIkACorrupted ctx.ds₁ ctx.bi₁) =
      false := by
    rw [ctx.hI.hbobAcc_im, hopA3Rel_ikACorr_eq ctx.hRel ctx.hI]
    exact hnoEarly
  change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨ctx.i, sq⟩).run ctx.ds₁).run ctx.kst₁).run = _
  unfold kgModDrvSM
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean₁, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ctx.hbi₁, ctx.him₁, hnoEarly₁, ctx.hgs₁]

private theorem SmCtx.cliLocalRun (sq : (SmSpec ℓ).Domain)
    (hnoEarly : (!ctx.im₂.bobAccepted && bhIsBobRecvSMQuery sq && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false) :
    cliRunA3 (qep := qep) run₀ decT encT b (.inr ⟨ctx.i, sq⟩) ctx.ds₂ ctx.kst₂ =
      (((cliStepLocalSMCoinLogged S ℓ run₀ realPEParams qep decT encT ctx.ds₂ ctx.i ctx.bi₂ ctx.im₂ ctx.gs₂ sq).run
        ctx.ds₂).run ctx.kst₂).run := by
  change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT
    (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr) ⟨ctx.i, sq⟩).run ctx.ds₂).run ctx.kst₂).run = _
  unfold cliDrvSMCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ctx.hclean, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ctx.hbi₂, ctx.him₂, hnoEarly, ctx.hgs₂]

private def restoreBobTrans {St : Type} {ℓ : ℕ}
    (gsIn gsOrig gsOut : GameState St (Plain ℓ) Bytes) (c : Bytes)
    (r : Option (RecvResult (Plain ℓ))) : GameState St (Plain ℓ) Bytes :=
  match r with
  | some (.accepted _ _ _) =>
      match gsIn.inTransit .A c with
      | some rMatched => { gsOut with trans := gsOrig.trans.filter (fun rec => rec.pos != rMatched.pos) }
      | none => { gsOut with trans := gsOrig.trans }
  | _ => { gsOut with trans := gsOrig.trans }

private theorem SmCtx.wkgWithInst_eq {α : Type} {d : α}
    {f : WkgState S → WkgInstMeta → StateT (WkgState S) (OracleComp (CliSpec S ℓ)) α} :
    (wkgWithInst (S := S) (ℓ := ℓ) qStart ctx.i d f).run ctx.σ = (f ctx.σ ctx.wm).run ctx.σ := by
  have hi_lt : ctx.i < qStart :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ctx.hi (Nat.le_add_right _ _)) ctx.hRel.hqStart_le
  unfold wkgWithInst
  simp only [hi_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, pure_bind, ctx.hwm]

private theorem SmCtx.hne_of (hnoEarly : (!ctx.im₂.bobAccepted && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false)
    (sq : (SmSpec ℓ).Domain) :
    (!ctx.im₂.bobAccepted && bhIsBobRecvSMQuery sq && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false := by
  cases bhIsBobRecvSMQuery sq with
  | false => simp
  | true => simpa using hnoEarly

private theorem SmCtx.kgModRunStd (sq : (SmSpec ℓ).Domain) :
    (((kgModRunStdSM S ℓ X_a3 realPEParams qep decT encT ctx.ds₁ ctx.i ctx.bi₁ ctx.im₁ ctx.gs₁ sq).run
      ctx.ds₁).run ctx.kst₁).run =
      (((cliOracleImplRM KgModPartyState.bin ctx.kgSch (2 + 1) qep ctx.kgCfg sq).run
        (match sq with
         | .inl (.inl (.inr (.B, c))) =>
             bhAlignTransForBob ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁
         | _ => ctx.gs₁)).run) >>=
      fun ((r, gsOut), w) =>
        let gs' := match sq with
          | .inl (.inl (.inr (.B, c))) =>
              restoreBobTrans (bhAlignTransForBob ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁)
                ctx.gs₁ gsOut c r
          | _ => gsOut
        pure (((r, ctx.ds₁Set gs' (kgModMetaAfterSM (PQC := BitVec 512) ctx.ds₁ ctx.bi₁ ctx.im₁ sq r)),
          ctx.kst₁), w) := by
  unfold kgModRunStdSM
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, kgWriterT_run_bind,
    map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]
  refine bind_congr fun ⟨⟨r, _⟩, _⟩ => ?_
  rcases sq with (((_ | _) | ⟨_ | _, _⟩) | _) | _
  · rfl
  · rfl
  · rfl
  · rcases r with _ | (_ | _)
    · rfl
    · rfl
    · rfl
  · rfl
  · rfl

private theorem SmCtx.cliRunStd (sq : (SmSpec ℓ).Domain) :
    (((cliRunStdSMCoinLogged S ℓ run₀ realPEParams qep decT encT ctx.ds₂ ctx.i ctx.bi₂ ctx.im₂ ctx.gs₂ sq).run
      ctx.ds₂).run ctx.kst₂).run =
      (((oracleImplRM ctx.cliSch (2 + 1) qep ctx.cliCfg sq).run
        (match sq with
         | .inl (.inl (.inr (.B, c))) =>
             bhAlignTransForBob ctx.im₂.bobAccepted ctx.bi₂.meA.regId ctx.bi₂.hdr c ctx.gs₂
         | _ => ctx.gs₂)).run) >>=
      fun ((r, gsOut), w) =>
        let gs' := match sq with
          | .inl (.inl (.inr (.B, c))) =>
              restoreBobTrans (bhAlignTransForBob ctx.im₂.bobAccepted ctx.bi₂.meA.regId ctx.bi₂.hdr c ctx.gs₂)
                ctx.gs₂ gsOut c r
          | _ => gsOut
        pure (((r, ctx.ds₂Set gs' (bhMetaAfterSM (PQC := BitVec 512) ctx.ds₂ ctx.bi₂ ctx.im₂ sq r)),
          ctx.kst₂), w) := by
  unfold cliRunStdSMCoinLogged
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, kgWriterT_run_bind,
    map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_pure, List.append_nil, bind_assoc, pure_bind]
  refine bind_congr fun ⟨⟨r, _⟩, _⟩ => ?_
  rcases sq with (((_ | _) | ⟨_ | _, _⟩) | _) | _
  · rfl
  · rfl
  · rfl
  · rcases r with _ | (_ | _)
    · rfl
    · rfl
    · rfl
  · rfl
  · rfl

private theorem SmCtx.stepLocal {sq : (SmSpec ℓ).Domain} (sq₂ : (SmSpec ℓ).Domain)
    (hne₁ : (!ctx.im₂.bobAccepted && bhIsBobRecvSMQuery sq && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false)
    (hne₂ : (!ctx.im₂.bobAccepted && bhIsBobRecvSMQuery sq₂ && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false)
    (post : (SmSpec ℓ).Range sq₂ → (SmSpec ℓ).Range sq × WkgState S)
    (hw : ctx.wkgRun sq = query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, sq₂⟩) >>= fun r => pure (post r))
    (h : ProbRel (StepOutRel S ℓ qStart qRem (.inr ⟨ctx.i, sq⟩))
      ((((kgModStepLocalSM S ℓ X_a3 realPEParams qep decT encT ctx.ds₁ ctx.i ctx.bi₁ ctx.im₁ ctx.gs₁ sq).run
        ctx.ds₁).run ctx.kst₁).run)
      ((((cliStepLocalSMCoinLogged S ℓ run₀ realPEParams qep decT encT ctx.ds₂ ctx.i ctx.bi₂ ctx.im₂ ctx.gs₂
        sq₂).run ctx.ds₂).run ctx.kst₂).run >>= fun (((r, ds₂'), kst₂'), w) =>
          let p := post r
          pure (((p.1, (p.2, ds₂')), kst₂'), w))) : ctx.stepRel sq := by
  unfold SmCtx.stepRel HopStepRel
  rw [ctx.lhsLocalRun sq hne₁,
    rhsRunA3_of_wkg_post (q := .inr ⟨ctx.i, sq⟩) (q' := .inr ⟨ctx.i, sq₂⟩) run₀ decT encT b ctx.σ ctx.ds₂ ctx.kst₂
      post hw,
    ctx.cliLocalRun sq₂ hne₂]
  exact h

private theorem SmCtx.closePureLocal {sq : (SmSpec ℓ).Domain} (sq₂ : (SmSpec ℓ).Domain)
    (hnoEarly : (!ctx.im₂.bobAccepted && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false)
    (u : (SmSpec ℓ).Range sq) (u₂ : (SmSpec ℓ).Range sq₂)
    (post : (SmSpec ℓ).Range sq₂ → (SmSpec ℓ).Range sq × WkgState S) (hpu : post u₂ = (u, ctx.σ))
    (hw : ctx.wkgRun sq = query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, sq₂⟩) >>= fun r => pure (post r))
    (hL : (((kgModStepLocalSM S ℓ X_a3 realPEParams qep decT encT ctx.ds₁ ctx.i ctx.bi₁ ctx.im₁ ctx.gs₁ sq).run
        ctx.ds₁).run ctx.kst₁).run = pure (((u, ctx.ds₁), ctx.kst₁), []))
    (hR : (((cliStepLocalSMCoinLogged S ℓ run₀ realPEParams qep decT encT ctx.ds₂ ctx.i ctx.bi₂ ctx.im₂ ctx.gs₂
        sq₂).run ctx.ds₂).run ctx.kst₂).run = pure (((u₂, ctx.ds₂), ctx.kst₂), [])) : ctx.stepRel sq :=
  ctx.stepLocal sq₂ (ctx.hne_of hnoEarly sq) (ctx.hne_of hnoEarly sq₂) post hw (by
    rw [hL, hR]
    simp only [pure_bind, hpu]
    exact .pure ⟨rfl, rfl, ctx.hRel⟩)

private theorem SmCtx.closeBobNil (hnoEarly : (!ctx.im₂.bobAccepted && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false)
    (isInj : Bool) {sq : (SmSpec ℓ).Domain} (u : (SmSpec ℓ).Range sq)
    (hL : (((kgModStepLocalSM S ℓ X_a3 realPEParams qep decT encT ctx.ds₁ ctx.i ctx.bi₁ ctx.im₁ ctx.gs₁ sq).run
        ctx.ds₁).run ctx.kst₁).run = pure (((u, ctx.ds₁), ctx.kst₁), []))
    (hw : ctx.wkgRun sq = query (spec := CliSpec S ℓ)
      (.inr ⟨ctx.i, if isInj then .inl (.inr (.B, [])) else .inl (.inl (.inr (.B, [])))⟩) >>=
      fun _ => pure (u, ctx.σ)) : ctx.stepRel sq := by
  have hp_nil : ∀ acc, bhPartneredInnerBytes acc ctx.bi₂.meA.regId ctx.bi₂.hdr [] = none := fun acc => by
    cases acc with
    | false => rfl
    | true => rfl
  cases isInj with
  | false =>
      exact ctx.closePureLocal (.inl (.inl (.inr (.B, [])))) hnoEarly u none (fun _ => (u, ctx.σ)) rfl hw hL
        (by simp [cliStepLocalSMCoinLogged, hp_nil])
  | true =>
      refine ctx.closePureLocal (.inl (.inr (.B, []))) hnoEarly u none (fun _ => (u, ctx.σ)) rfl hw hL ?_
      have hmal_nil : ∀ acc, bhMalformedPreKeyForBob acc ctx.bi₂.hdr [] = false := fun _ => rfl
      cases hba : ctx.im₂.bobAccepted with
      | false => simp [cliStepLocalSMCoinLogged, hba, hmal_nil]
      | true => simp [cliStepLocalSMCoinLogged, hba, hmal_nil, hp_nil]

private theorem SmCtx.bobPostPrekey (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (c inner : Bytes) (m : PreKeyMessageFields) (hba : ctx.im₂.bobAccepted = true)
    (hdec : bhDecodePreKeyMsgE c = some m)
    (hp : bhPartneredInnerBytes true ctx.wm.randRegIdA ctx.wm.hdr1 c = some inner) :
    m.inner = inner ∧
    bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr (wireWhisper :: inner) = some inner ∧
    bhMalformedPreKeyForBob true ctx.bi₂.hdr (wireWhisper :: inner) = false ∧
    (c.length ≤ stdinCapBytes → shortCiphertext c = true → m.inner.length + 2048 < 2 ^ 32 →
      ctx.bobRcvRel ctx.wm c (wireWhisper :: inner)) := by
  have hp_m : bhHdrOfPreKeyMsg m = ctx.wm.hdr1 ∧ m.inner = inner := by
    unfold bhPartneredInnerBytes at hp
    rw [hdec] at hp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    split_ifs at hp with heq
    exact ⟨beq_iff_eq.mp heq, Option.some.inj hp⟩
  refine ⟨hp_m.2, ?_, bhMalformedPreKeyForBob_whisper_a3 true ctx.bi₂.hdr inner, fun hcap hshort hlt rc => ?_⟩
  · unfold bhPartneredInnerBytes
    rw [bhDecodePreKeyMsgE_wireWhisper]
    rfl
  · rw [← hp_m.2]
    exact kgModReceive_a3_B_postAccept hSpec ctx.hI.hhdr1 (hba ▸ ctx.hGs.hB) c (wireWhisper :: m.inner)
      (Or.inr ⟨m, hdec, rfl, hp_m.1, hcap, hshort, hlt⟩) rc

private theorem SmCtx.deliverCore (P_p : Party) (c₁ c₂ : Bytes)
    (gsIn₁ : GameState KgModPartyState (Plain ℓ) Bytes) (gsIn₂ : GameState BinState (Plain ℓ) Bytes)
    (hwin₁ : gsIn₁.win = ctx.gs₁.win) (hwin₂ : gsIn₂.win = ctx.gs₂.win)
    (hst₁ : gsIn₁.st P_p = ctx.gs₁.st P_p) (hst₂ : gsIn₂.st P_p = ctx.gs₂.st P_p)
    (hchall₁ : gsIn₁.chall = ctx.gs₁.chall) (hchall₂ : gsIn₂.chall = ctx.gs₂.chall)
    (fgs₁ : Option (RecvResult (Plain ℓ)) → GameState KgModPartyState (Plain ℓ) Bytes →
      GameState KgModPartyState (Plain ℓ) Bytes)
    (fgs₂ : Option (RecvResult (Plain ℓ)) → GameState BinState (Plain ℓ) Bytes → GameState BinState (Plain ℓ) Bytes)
    (fim₁ fim₂ : Option (RecvResult (Plain ℓ)) → ModelDriverInstanceMeta S)
    (fσ : Option (RecvResult (Plain ℓ)) → WkgState S)
    (hskip_same : ∀ r, r = none ∨ r = some .rejected →
      fgs₁ r gsIn₁ = ctx.gs₁ ∧ fgs₂ r gsIn₂ = ctx.gs₂ ∧ fim₁ r = ctx.im₁ ∧ fim₂ r = ctx.im₂ ∧ fσ r = ctx.σ)
    (hinTr : (gsIn₁.inTransit P_p.other c₁ = none ∧ gsIn₂.inTransit P_p.other c₂ = none) ∨
      (∃ r₁ r₂, gsIn₁.inTransit P_p.other c₁ = some r₁ ∧ gsIn₂.inTransit P_p.other c₂ = some r₂ ∧
        r₁.pos = r₂.pos ∧
        ∀ rc, RcvRel run₀ X_a3 ctx.bi₂ ctx.sigs ctx.wm (ctx.gs₁.st P_p) (ctx.gs₂.st P_p) c₁ c₂
          (fun s₁' s₂' t idx pt =>
            let res : Option (RecvResult (Plain ℓ)) :=
              some (.accepted t idx (if ctx.gs₂.chall.contains r₂.pos then none else some pt))
            HopA3Rel S ℓ qStart qRem (ctx.ds₁Set (fgs₁ res (gsIn₁.accept P_p s₁' r₁.pos)) (fim₁ res)) ctx.kst₁
              (fσ res) (ctx.ds₂Set (fgs₂ res (gsIn₂.accept P_p s₂' r₂.pos)) (fim₂ res)) ctx.kst₂) rc)) :
    ProbRel (StepOutRel S ℓ qStart qRem (.inr ⟨ctx.i, .inl (.inl (.inr (P_p, c₁)))⟩))
      ((((deliverRM ctx.kgSch ctx.kgCfg (P_p, c₁)).run gsIn₁).run) >>=
        fun ((r, gsOut), w) => pure (((r, ctx.ds₁Set (fgs₁ r gsOut) (fim₁ r)), ctx.kst₁), w))
      ((((deliverRM ctx.cliSch ctx.cliCfg (P_p, c₂)).run gsIn₂).run) >>=
        fun ((r, gsOut), w) => pure (((r, (fσ r, ctx.ds₂Set (fgs₂ r gsOut) (fim₂ r))), ctx.kst₂), w)) := by
  have hclose_skip : ∀ r, r = none ∨ r = some .rejected →
      ProbRel (StepOutRel S ℓ qStart qRem (.inr ⟨ctx.i, .inl (.inl (.inr (P_p, c₁)))⟩))
        (pure (((r, ctx.ds₁Set (fgs₁ r gsIn₁) (fim₁ r)), ctx.kst₁), []))
        (pure (((r, (fσ r, ctx.ds₂Set (fgs₂ r gsIn₂) (fim₂ r))), ctx.kst₂), [])) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hskip_same r hr
    rw [h1, h2, h3, h4, h5]
    exact .pure ⟨rfl, rfl, ctx.relSameGs ctx.hGs⟩
  rw [deliverRM_run_a3 _ _ (fun _ _ _ => rfl), deliverRM_run_a3 _ _ (fun _ _ _ => rfl),
    hwin₁, hwin₂, ctx.hGs.hwin]
  by_cases hwin : ctx.gs₂.win = true
  · simp only [hwin, ↓reduceIte, pure_bind]
    exact hclose_skip none (Or.inl rfl)
  · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
    rcases hinTr with ⟨hn1, hn2⟩ | ⟨r₁, r₂, hs1, hs2, hpos, hrcv⟩
    · rw [hn1, hn2]
      simp only [pure_bind]
      exact hclose_skip none (Or.inl rfl)
    · rw [hs1, hs2]
      simp only [bind_assoc]
      refine .sample ($ᵗ BitVec 256) fun rc => ?_
      dsimp only [kgModScheme, cliPqScheme]
      rw [hst₁, hst₂, ctx.kgRcv_eq]
      rcases hrcv rc with ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hacc⟩
      · rw [hr1, hr2]
        simp only [pure_bind]
        exact hclose_skip (some .rejected) (Or.inr rfl)
      · rw [hr1, hr2]
        simp only [pure_bind, hchall₁, hchall₂, ctx.hGs.hchall]
        rw [hpos] at hacc ⊢
        exact .pure ⟨rfl, rfl, hacc⟩

private theorem SmCtx.injectCore (P_p : Party) (c₁ c₂ : Bytes)
    (hit_eq : (ctx.gs₁.inTransit P_p.other c₁).isSome = (ctx.gs₂.inTransit P_p.other c₂).isSome)
    (hinj_eq : bhInjOK decT encT c₁ = bhInjOK decT encT c₂)
    (fim₁ fim₂ : Option (RecvResult (Plain ℓ)) → ModelDriverInstanceMeta S)
    (fσ : Option (RecvResult (Plain ℓ)) → WkgState S)
    (hskip_same : ∀ r, r = none ∨ r = some .rejected → fim₁ r = ctx.im₁ ∧ fim₂ r = ctx.im₂ ∧ fσ r = ctx.σ)
    (hrcv : ∀ rc, RcvRel run₀ X_a3 ctx.bi₂ ctx.sigs ctx.wm (ctx.gs₁.st P_p) (ctx.gs₂.st P_p) c₁ c₂
      (fun s₁' s₂' t idx pt =>
        let res : Option (RecvResult (Plain ℓ)) := some (.accepted t idx (some pt))
        HopA3Rel S ℓ qStart qRem (ctx.ds₁Set (ctx.gs₁.accept P_p s₁' ⟨P_p.other, t, idx⟩) (fim₁ res)) ctx.kst₁
          (fσ res) (ctx.ds₂Set (ctx.gs₂.accept P_p s₂' ⟨P_p.other, t, idx⟩) (fim₂ res)) ctx.kst₂) rc) :
    ProbRel (StepOutRel S ℓ qStart qRem (.inr ⟨ctx.i, .inl (.inr (P_p, c₁))⟩))
      ((((injectRM ctx.kgSch (2 + 1) qep ctx.kgCfg (P_p, c₁)).run ctx.gs₁).run) >>=
        fun ((r, gsOut), w) => pure (((r, ctx.ds₁Set gsOut (fim₁ r)), ctx.kst₁), w))
      ((((injectRM ctx.cliSch (2 + 1) qep ctx.cliCfg (P_p, c₂)).run ctx.gs₂).run) >>=
        fun ((r, gsOut), w) => pure (((r, (fσ r, ctx.ds₂Set gsOut (fim₂ r))), ctx.kst₂), w)) := by
  have hclose_skip : ∀ r gs₁' gs₂', r = none ∨ r = some .rejected →
      InstGsRel ctx.bi₂ ctx.sigs ctx.wm ctx.im₂.bobAccepted gs₁' gs₂' →
      ProbRel (StepOutRel S ℓ qStart qRem (.inr ⟨ctx.i, .inl (.inr (P_p, c₁))⟩))
        (pure (((r, ctx.ds₁Set gs₁' (fim₁ r)), ctx.kst₁), []))
        (pure (((r, (fσ r, ctx.ds₂Set gs₂' (fim₂ r))), ctx.kst₂), [])) := by
    intro r gs₁' gs₂' hr hGs'
    obtain ⟨h1, h2, h3⟩ := hskip_same r hr
    rw [h1, h2, h3]
    exact .pure ⟨rfl, rfl, ctx.relSameGs hGs'⟩
  have hsafeInj : ctx.gs₁.safeInj (2 + 1) = ctx.gs₂.safeInj (2 + 1) := by
    simp [GameState.safeInj, ctx.hGs.htL, ctx.hGs.hepoch]
  rw [injectRM_run_a3, injectRM_run_a3, ctx.hGs.hwin, hit_eq, hsafeInj,
    show ctx.kgCfg.injOK c₁ = ctx.cliCfg.injOK c₂ from hinj_eq]
  by_cases hskip : (ctx.gs₂.win || (ctx.gs₂.inTransit P_p.other c₂).isSome || !ctx.gs₂.safeInj (2 + 1) ||
      !ctx.cliCfg.injOK c₂) = true
  · simp only [hskip, ↓reduceIte, pure_bind]
    exact hclose_skip none ctx.gs₁ ctx.gs₂ (Or.inl rfl) ctx.hGs
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine .sample ($ᵗ BitVec 256) fun rc => ?_
    dsimp only [kgModScheme, cliPqScheme]
    rw [ctx.kgRcv_eq]
    rcases hrcv rc with ⟨hr1, hr2⟩ | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hacc⟩
    · rw [hr1, hr2]
      simp only [pure_bind]
      exact hclose_skip (some .rejected) ctx.gs₁ ctx.gs₂ (Or.inr rfl) ctx.hGs
    · rw [hr1, hr2]
      dsimp only
      have htriv : ctx.gs₁.trivial (2 + 1) ⟨P_p.other, t, idx⟩ = ctx.gs₂.trivial (2 + 1) ⟨P_p.other, t, idx⟩ := by
        unfold GameState.trivial
        have hany : (ctx.gs₁.trans.any fun r => r.pos == ⟨P_p.other, t, idx⟩) =
            ctx.gs₂.trans.any fun r => r.pos == ⟨P_p.other, t, idx⟩ := by
          simpa only [List.any_map, Function.comp_def] using
            congrArg (List.any · (fun p => p == ⟨P_p.other, t, idx⟩)) (list_forall2_pos_map_a3 ctx.hGs.htrans)
        rw [ctx.hGs.hcomp, ctx.hGs.htL, hany]
      rw [htriv, show ctx.kgCfg.base = ctx.cliCfg.base from rfl]
      split_ifs
      · simp only [pure_bind]
        exact hclose_skip (some .rejected) ctx.gs₁ ctx.gs₂ (Or.inr rfl) ctx.hGs
      · simp only [pure_bind]
        exact .pure ⟨rfl, rfl, hacc⟩
      · simp only [pure_bind]
        exact hclose_skip (some .rejected) _ _ (Or.inr rfl) { ctx.hGs with hwin := rfl }
      · simp only [pure_bind]
        exact hclose_skip (some .rejected) ctx.gs₁ ctx.gs₂ (Or.inr rfl) ctx.hGs

private theorem SmCtx.transmitChall (hℓ : ℓ < 10 ^ 6) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (P_p : Party) (m₀ m₁ : Plain ℓ) (r : Option (BitVec 512)) (isChall : Bool) :
    ctx.stepRel (match isChall with
      | false => .inl (.inl (.inl (.inl (P_p, m₀, r))))
      | true => .inl (.inl (.inl (.inr (P_p, m₀, m₁, r))))) := by
  have hmlen : ∀ m : Plain ℓ, m.toList.length ≤ maxPlaintextBytes := fun m => by
    simp only [List.Vector.toList_length, maxPlaintextBytes]
    omega
  let wrapOut (optC0 : Option Bytes) : Option Bytes :=
    match optC0 with
    | none => none
    | some c0 =>
        if P_p == .B || ctx.wm.aliceAcked then some c0
        else
          match bhDecodePreKeyMsgE c0 with
          | some m0 => some (wirePrekey :: (bhExpectedPreKeyMsg ctx.wm.randRegIdA ctx.wm.hdr1 m0.inner).bytes)
          | none => some c0
  let SendRel (x₁ : (Option Bytes × GameState KgModPartyState (Plain ℓ) Bytes) × List (BitVec 512))
      (x₂ : (Option Bytes × GameState BinState (Plain ℓ) Bytes) × List (BitVec 512)) : Prop :=
    x₁.1.1 = wrapOut x₂.1.1 ∧ x₁.2 = x₂.2 ∧ InstGsRel ctx.bi₂ ctx.sigs ctx.wm ctx.im₂.bobAccepted x₁.1.2 x₂.1.2
  have hcore_send : ProbRel SendRel
      (((if isChall then challRM ctx.kgSch (2 + 1) qep ctx.kgCfg (P_p, m₀, m₁, r)
        else transmitRM ctx.kgSch (2 + 1) qep ctx.kgCfg (P_p, m₀, r)).run ctx.gs₁).run)
      (((if isChall then challRM ctx.cliSch (2 + 1) qep ctx.cliCfg (P_p, m₀, m₁, r)
        else transmitRM ctx.cliSch (2 + 1) qep ctx.cliCfg (P_p, m₀, r)).run ctx.gs₂).run) := by
    have hsendOK_eq : ctx.kgCfg.sendOK ctx.gs₁ P_p = ctx.cliCfg.sendOK ctx.gs₂ P_p := by
      simp [SmCtx.kgCfg, SmCtx.cliCfg, kgModConfigSpkS, bhConfigSpkS, configRefuseEarlyBobCorr,
        configR1OnCurve, configR1, noBobSendInEpoch0, cliKeygenMapGameState, ctx.hGs.hepoch]
    rw [sendRM_run_a3, sendRM_run_a3]
    dsimp only [kgModScheme, cliPqScheme]
    rw [ctx.hGs.hwin, hsendOK_eq]
    by_cases hskip : (!ctx.cliCfg.sendOK ctx.gs₂ P_p || ctx.gs₂.win) = true
    · simp only [hskip, ↓reduceIte]
      exact .pure ⟨rfl, rfl, ctx.hGs⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      refine .sample (samIfNec r : ProbComp (BitVec 512 × Bool)) fun ⟨coins, bad⟩ => ?_
      have hB_ok : ctx.im₂.bobAccepted = false → P_p ≠ .B := by
        rintro hba rfl
        have hep0 : ctx.gs₂.epoch .B = 0 := ctx.hGs.hepoch ▸ ctx.hGs.hepochB0 hba
        simp [SmCtx.cliCfg, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve, configR1,
          noBobSendInEpoch0, hep0] at hskip
      have hep : (ctx.gs₁.epMgmt (2 + 1) qep P_p bad = none ∧ ctx.gs₂.epMgmt (2 + 1) qep P_p bad = none) ∨
          (∃ s₁ s₂, ctx.gs₁.epMgmt (2 + 1) qep P_p bad = some s₁ ∧ ctx.gs₂.epMgmt (2 + 1) qep P_p bad = some s₂ ∧
            InstGsRel ctx.bi₂ ctx.sigs ctx.wm ctx.im₂.bobAccepted s₁ s₂) := by
        unfold GameState.epMgmt
        rw [ctx.hGs.hepoch, show ctx.gs₁.safeCh (2 + 1) P_p = ctx.gs₂.safeCh (2 + 1) P_p by
          simp [GameState.safeCh, ctx.hGs.htL, ctx.hGs.hepoch]]
        split_ifs
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨_, _, rfl, rfl,
            { ctx.hGs with
              hepoch := by simp [GameState.leak, ctx.hGs.hepoch], hidx := by simp [GameState.leak, ctx.hGs.hidx],
              htL := by simp [GameState.leak, ctx.hGs.htL, ctx.hGs.hepoch],
              hleaks := by simp [GameState.leak, ctx.hGs.htL, ctx.hGs.hepoch, ctx.hGs.hleaks],
              hepochB0 := fun hf => by simp [GameState.leak, Function.update, (hB_ok hf).symm, ctx.hGs.hepochB0 hf] }⟩
        · exact Or.inr ⟨_, _, rfl, rfl,
            { ctx.hGs with
              hepoch := by simp [ctx.hGs.hepoch], hidx := by simp [ctx.hGs.hidx],
              hepochB0 := fun hf => by simp [Function.update, (hB_ok hf).symm, ctx.hGs.hepochB0 hf] }⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨ctx.gs₁, ctx.gs₂, rfl, rfl, ctx.hGs⟩
      rcases hep with ⟨hn1, hn2⟩ | ⟨s₁, s₂, hs1, hs2, hGs'⟩
      · rw [hn1, hn2]
        exact .pure ⟨rfl, rfl, ctx.hGs⟩
      · rw [hs1, hs2]
        dsimp only
        rw [show s₁.safeCh (2 + 1) P_p = s₂.safeCh (2 + 1) P_p by simp [GameState.safeCh, hGs'.htL, hGs'.hepoch],
          hGs'.hepoch, show ctx.kgCfg.base = ctx.cliCfg.base from rfl]
        by_cases hch : (isChall && (!(s₂.safeCh (2 + 1) P_p) || !ctx.cliCfg.base.challAllowedIn (s₂.epoch P_p))) = true
        · simp only [hch, ↓reduceIte]
          exact .pure ⟨rfl, rfl, ctx.hGs⟩
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, ctx.hGs.hb]
          set m := if isChall then (ctx.cliCfg.base.challMsg (s₂.epoch P_p)).getD (if ctx.gs₂.b then m₁ else m₀) else m₀
          have hrec : ∀ {s₁' s₂' r₁ r₂} (hr : TransRel ctx.wm r₁ r₂)
              (hA' : PartyInvA ctx.bi₂ ctx.wm (Function.update s₁.st P_p s₁' .A) (Function.update s₂.st P_p s₂' .A))
              (hB' : PartyInvB ctx.bi₂ ctx.sigs ctx.wm ctx.im₂.bobAccepted
                (Function.update s₁.st P_p s₁' .B) (Function.update s₂.st P_p s₂' .B)),
              InstGsRel ctx.bi₂ ctx.sigs ctx.wm ctx.im₂.bobAccepted
                (s₁.record (2 + 1) P_p s₁' r₁ isChall) (s₂.record (2 + 1) P_p s₂' r₂ isChall) := fun hr hA' hB' =>
            { hGs' with
              hidx := by simp [GameState.record, hGs'.hidx, hr.1], htrans := .cons hr hGs'.htrans,
              hchall := by simp [GameState.record, hGs'.hchall, hr.1],
              hcomp := by
                simp only [GameState.record, GameState.safeCh, hGs'.htL, hGs'.hepoch, hGs'.hcomp, hr.1]
                rfl,
              hA := hA', hB := hB' }
          cases P_p with
          | A =>
              rcases kgModSend_a3_A (sigs := ctx.sigs)
                hSpec ctx.hI.horigRegA ctx.hI.hhdr0 ctx.hI.hhdr1 hGs'.hA m.toList (hmlen m) coins with
                ⟨hA', ⟨hc1, hc2⟩ | ⟨hack, inner, hc1, hc2, hne, hhd, hlen⟩ | ⟨hack, inner, hc1, hc2, hne, hhd, hlen⟩⟩
              · exact .pure ⟨by simp [wrapOut, hc1, hc2, bhDecodePreKeyMsgE, bhDecodePreKeyMsgERaw], rfl,
                  hrec ⟨by simp [hGs'.hidx], rfl, Or.inl ⟨hc1.trans hc2.symm, fun _ => Or.inl hc1⟩⟩
                    (by simpa using hA') (by simpa [Function.update] using hGs'.hB)⟩
              · exact .pure ⟨by simp [wrapOut, hack, hc1, hc2, bhDecodePreKeyMsgE_wirePrekey_kg, bhExpectedPreKeyMsg],
                  rfl, hrec ⟨by simp [hGs'.hidx], rfl, Or.inr ⟨rfl, inner, hc1, hc2, hne, hhd, hlen⟩⟩
                    (by simpa using hA') (by simpa [Function.update] using hGs'.hB)⟩
              · exact .pure ⟨by simp [wrapOut, hack, hc1, hc2], rfl,
                  hrec ⟨by simp [hGs'.hidx], rfl,
                    Or.inl ⟨hc1.trans hc2.symm, fun _ => Or.inr ⟨inner, hc1, hne, hhd, hlen⟩⟩⟩
                    (by simpa using hA') (by simpa [Function.update] using hGs'.hB)⟩
          | B =>
              have hS := kgModSend_a3_B hSpec hGs'.hB m.toList (hmlen m) coins
              exact .pure ⟨by simp [wrapOut, hS.2], rfl,
                hrec ⟨by simp [hGs'.hidx], rfl, Or.inl ⟨hS.2, fun h => by cases h⟩⟩
                  (by simpa [Function.update] using hGs'.hA) (by simpa using hS.1)⟩
  have hfinish_send : ∀ {sq : (SmSpec ℓ).Domain} {p₁ p₂} (hR : (SmSpec ℓ).Range sq = Option Bytes),
      ProbRel SendRel p₁ p₂ →
      ProbRel (StepOutRel S ℓ qStart qRem (.inr ⟨ctx.i, sq⟩))
        (p₁ >>= fun ((r₁, g₁), w₁) => pure (((hR ▸ r₁, ctx.ds₁Set g₁), ctx.kst₁), w₁))
        (p₂ >>= fun ((r₂, g₂), w₂) => pure (((hR ▸ wrapOut r₂, (ctx.σ, ctx.ds₂Set g₂)), ctx.kst₂), w₂)) :=
    fun _ hp => hp.bind fun ⟨⟨r₁, g₁⟩, w₁⟩ ⟨⟨r₂, g₂⟩, w₂⟩ ⟨hct, hw, hGs'⟩ => by
      dsimp only at hct hw hGs'
      subst hct hw
      exact .pure ⟨rfl, rfl, ctx.relSameGs hGs'⟩
  cases isChall with
  | false =>
      refine ctx.stepLocal (.inl (.inl (.inl (.inl (P_p, m₀, r)))))
        (by simp [bhIsBobRecvSMQuery]) (by simp [bhIsBobRecvSMQuery]) (fun optC0 => (wrapOut optC0, ctx.σ)) (by
          unfold SmCtx.wkgRun wkgHandle
          rw [ctx.wkgWithInst_eq]
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          exact bind_congr fun optC0 => by
            cases optC0 with
            | none => rfl
            | some c0 =>
                dsimp only [wrapOut]
                split_ifs
                · rfl
                · cases bhDecodePreKeyMsgE c0 with
                  | none => rfl
                  | some _ => rfl) ?_
      unfold kgModStepLocalSM cliStepLocalSMCoinLogged
      rw [ctx.kgModRunStd, ctx.cliRunStd]
      simp only [bind_assoc, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte] at hcore_send
      exact hfinish_send rfl hcore_send
  | true =>
      refine ctx.stepLocal (.inl (.inl (.inl (.inr (P_p, m₀, m₁, r)))))
        (by simp [bhIsBobRecvSMQuery]) (by simp [bhIsBobRecvSMQuery]) (fun optC0 => (wrapOut optC0, ctx.σ)) (by
          unfold SmCtx.wkgRun wkgHandle
          rw [ctx.wkgWithInst_eq]
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          exact bind_congr fun optC0 => by
            cases optC0 with
            | none => rfl
            | some c0 =>
                dsimp only [wrapOut]
                split_ifs
                · rfl
                · cases bhDecodePreKeyMsgE c0 with
                  | none => rfl
                  | some _ => rfl) ?_
      unfold kgModStepLocalSM cliStepLocalSMCoinLogged
      rw [ctx.kgModRunStd, ctx.cliRunStd]
      simp only [bind_assoc, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [↓reduceIte] at hcore_send
      exact hfinish_send rfl hcore_send

private theorem SmCtx.aliceRecv (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams) (c : Bytes) (isInj : Bool) :
    ctx.stepRel (match isInj with
      | false => .inl (.inl (.inr (.A, c)))
      | true => .inl (.inr (.A, c))) := by
  let σOf (optRr : Option (RecvResult (Plain ℓ))) : WkgState S :=
    match optRr with
    | some (.accepted _ _ _) =>
        { ctx.σ with insts := fun j => if j = ctx.i then some { ctx.wm with aliceAcked := true } else ctx.σ.insts j }
    | _ => ctx.σ
  have hrcv_A : ∀ (hdec : bhDecodePreKeyMsgE c = none) (posOf : ℕ → ℕ → Pos) (rc : BitVec 256),
      RcvRel run₀ X_a3 ctx.bi₂ ctx.sigs ctx.wm (ctx.gs₁.st .A) (ctx.gs₂.st .A) c c
        (fun s₁' s₂' t idx pt =>
          HopA3Rel S ℓ qStart qRem (ctx.ds₁Set (ctx.gs₁.accept .A s₁' (posOf t idx))) ctx.kst₁
            (σOf (some (.accepted t idx (some pt)))) (ctx.ds₂Set (ctx.gs₂.accept .A s₂' (posOf t idx))) ctx.kst₂)
        rc := by
    intro hdec posOf rc
    rcases kgModReceive_a3_A (sigs := ctx.sigs) hSpec ctx.hGs.hA c hdec rc with
      h | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hA'⟩
    · exact Or.inl h
    · have hGs' : InstGsRel ctx.bi₂ ctx.sigs { ctx.wm with aliceAcked := true } ctx.im₂.bobAccepted
          (ctx.gs₁.accept .A s₁' (posOf t idx)) (ctx.gs₂.accept .A s₂' (posOf t idx)) :=
        { ctx.hGs with
          hepoch := by simp [GameState.accept, GameState.delete, ctx.hGs.hepoch],
          htrans := list_forall2_filter_pos_a3 ctx.hGs.htrans (fun p => p != posOf t idx),
          hchall := by simp [GameState.accept, GameState.delete, ctx.hGs.hchall],
          hcomp := by simp [GameState.accept, GameState.delete, ctx.hGs.hcomp],
          hmaxAcc := by simp [GameState.accept, GameState.delete, ctx.hGs.hmaxAcc],
          hA := by simpa [GameState.accept] using hA',
          hB := ⟨ctx.hGs.hB.hp₁, ctx.hGs.hB.hp₂, ctx.hGs.hB.hep, ctx.hGs.hB.hbody⟩,
          hepochB0 := fun hf => by simp [GameState.accept, GameState.delete, ctx.hGs.hepochB0 hf] }
      exact Or.inr ⟨s₁', s₂', t, idx, pt, hr1, hr2,
        hopA3Rel_update_inst ctx.hRel ctx.i ctx.hi { ctx.bi₁ with gs := some _ } ctx.im₁
          { ctx.bi₂ with gs := some _ } ctx.im₂ { ctx.wm with aliceAcked := true }
          { ctx.hI with hgs := ⟨_, _, rfl, rfl, hGs'.hb, hGs'.hwin, fun _ => ⟨ctx.hwm_acc, instGsRel_with_gs hGs'⟩⟩ }⟩
  cases isInj with
  | false =>
      refine ctx.stepLocal (.inl (.inl (.inr (.A, c))))
        (by simp [bhIsBobRecvSMQuery]) (by simp [bhIsBobRecvSMQuery]) (fun r => (r, σOf r)) (by
          unfold SmCtx.wkgRun wkgHandle
          rw [ctx.wkgWithInst_eq]
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          refine bind_congr fun optRr => ?_
          rcases optRr with _ | (_ | _)
          · rfl
          · rfl
          · rfl) ?_
      unfold kgModStepLocalSM cliStepLocalSMCoinLogged
      cases hdec : bhDecodePreKeyMsgE c with
      | some _ =>
          simp only [hdec, Option.isSome_some, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind, σOf]
          exact .pure ⟨rfl, rfl, ctx.hRel⟩
      | none =>
          simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [ctx.kgModRunStd, ctx.cliRunStd]
          simp only [bind_assoc, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          refine ctx.deliverCore .A c c ctx.gs₁ ctx.gs₂ rfl rfl rfl rfl rfl rfl (fun _ g => g) (fun _ g => g)
            (fun _ => ctx.im₁) (fun _ => ctx.im₂) σOf
            (fun _ hr => hr.elim (· ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩) (· ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩)) ?_
          unfold GameState.inTransit
          dsimp only [Party.other]
          rcases list_forall2_find_bob_a3 ctx.hGs.htrans c with ⟨hn1, hn2⟩ | ⟨r₁, r₂, hs1, hs2, hpos⟩
          · exact Or.inl ⟨hn1, hn2⟩
          · exact Or.inr ⟨r₁, r₂, hs1, hs2, hpos, fun rc =>
              (hrcv_A hdec (fun _ _ => r₂.pos) rc).imp_right fun ⟨s₁', s₂', t, idx, pt, hr1, hr2, hacc⟩ =>
                ⟨s₁', s₂', t, idx, pt, hr1, hr2, hpos ▸ hacc⟩⟩
  | true =>
      refine ctx.stepLocal (.inl (.inr (.A, c)))
        (by simp [bhIsBobRecvSMQuery]) (by simp [bhIsBobRecvSMQuery]) (fun r => (r, σOf r)) (by
          unfold SmCtx.wkgRun wkgHandle
          rw [ctx.wkgWithInst_eq]
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          refine bind_congr fun optRr => ?_
          rcases optRr with _ | (_ | _)
          · rfl
          · rfl
          · rfl) ?_
      unfold kgModStepLocalSM cliStepLocalSMCoinLogged
      by_cases hpk : (c.head? == some wirePrekey) = true
      · simp only [show (c.head? == some msgTypePreKey) = true from hpk, hpk, ↓reduceIte, StateT.run_pure,
          kgWriterT_run_pure, pure_bind, σOf]
        exact .pure ⟨rfl, rfl, ctx.hRel⟩
      · have hpk_f : (c.head? == some wirePrekey) = false := Bool.eq_false_iff.mpr hpk
        have hdec : bhDecodePreKeyMsgE c = none := bhDecodePreKeyMsgE_head_ne_kg (fun h => hpk (beq_iff_eq.mpr h))
        simp only [show (c.head? == some msgTypePreKey) = false from hpk_f, hpk_f, Bool.false_eq_true, ↓reduceIte]
        rw [ctx.kgModRunStd, ctx.cliRunStd]
        simp only [bind_assoc, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hit_eq : (ctx.gs₁.inTransit Party.A.other c).isSome = (ctx.gs₂.inTransit Party.A.other c).isSome :=
          (list_forall2_find_bob_a3 ctx.hGs.htrans c).elim
            (fun ⟨h1, h2⟩ => by simp [GameState.inTransit, h1, h2])
            (fun ⟨_, _, h1, h2, _⟩ => by simp [GameState.inTransit, h1, h2])
        exact ctx.injectCore .A c c hit_eq rfl (fun _ => ctx.im₁) (fun _ => ctx.im₂) σOf
          (fun _ hr => hr.elim (· ▸ ⟨rfl, rfl, rfl⟩) (· ▸ ⟨rfl, rfl, rfl⟩))
          (hrcv_A hdec fun t idx => ⟨Party.A.other, t, idx⟩)

private theorem SmCtx.corr (P_p : Party) : ctx.stepRel (.inr P_p) := by
  let x1 : RecordExtras := match P_p with
    | .A => keygenExtrasA ctx.wm.randRegIdA ctx.wm.randRegIdB ctx.wm.hdr1
    | .B => keygenExtrasB ctx.wm.randRegIdB ctx.wm.bobRemoteRegId ctx.wm.hdr1
  let wrapBs (optBs : Option BinState) : Option BinState :=
    optBs.map fun bs => { bs with bytes := rewrapSessionRecord x1 bs.bytes }
  refine ctx.stepLocal (.inr P_p) (by simp [bhIsBobRecvSMQuery]) (by simp [bhIsBobRecvSMQuery])
    (fun optBs => (wrapBs optBs, ctx.σ)) (by
      unfold SmCtx.wkgRun wkgHandle
      rw [ctx.wkgWithInst_eq]
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
      refine bind_congr fun optBs => ?_
      cases optBs with
      | none => rfl
      | some _ =>
          cases P_p with
          | A => rfl
          | B => rfl) ?_
  unfold kgModStepLocalSM cliStepLocalSMCoinLogged
  rw [ctx.kgModRunStd, ctx.cliRunStd]
  simp only [bind_assoc, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  change ProbRel _
    (((liftStateT (n := CoinLogM) (Option.map KgModPartyState.bin <$> corrR _ P_p)).run ctx.gs₁).run >>= _)
    (((liftStateT (n := CoinLogM) (corrR _ P_p)).run ctx.gs₂).run >>= _)
  have hcorrR := corrRM_run_a3 id ctx.cliCfg ctx.gs₂ P_p
  simp only [Option.map_id, id_map] at hcorrR
  have hcorrAllowed : ctx.gs₁.corrAllowed P_p = ctx.gs₂.corrAllowed P_p := by
    unfold GameState.corrAllowed
    rw [ctx.hGs.hchall, ctx.hGs.hcomp]
    congr 2
    simpa only [List.any_map, Function.comp_def] using
      congrArg (List.any · (fun pos => pos.sender == P_p.other && !ctx.gs₂.comp.contains pos))
        (list_forall2_pos_map_a3 ctx.hGs.htrans)
  have hcorrOK_eq : ctx.kgCfg.corrOK ctx.gs₁ P_p = ctx.cliCfg.corrOK ctx.gs₂ P_p := by
    simp [SmCtx.kgCfg, SmCtx.cliCfg, kgModConfigSpkS, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve,
      configR1, noAliceCorrWhileAliceBelowEpoch10, noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10,
      cliKeygenMapGameState, ctx.hGs.hepoch]
  rw [corrRM_run_a3, hcorrR, ctx.hGs.hwin, hcorrAllowed, show ctx.kgCfg.r1 = ctx.cliCfg.r1 from rfl,
    show inWindow ctx.gs₁ P_p = inWindow ctx.gs₂ P_p by simp [inWindow, ctx.hGs.hepoch], hcorrOK_eq]
  by_cases hskip : (ctx.gs₂.win || !ctx.gs₂.corrAllowed P_p || (ctx.cliCfg.r1 && inWindow ctx.gs₂ P_p) ||
      !ctx.cliCfg.corrOK ctx.gs₂ P_p) = true
  · simp only [hskip, ↓reduceIte, pure_bind, wrapBs]
    exact .pure ⟨rfl, rfl, ctx.relSameGs ctx.hGs⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte, pure_bind, wrapBs]
    have hbin_eq : (ctx.gs₁.st P_p).bin =
        { ctx.gs₂.st P_p with bytes := rewrapSessionRecord x1 (ctx.gs₂.st P_p).bytes } := by
      have hrewrap : ∀ (b₁ b₂ : BinState) (x₁' x₀ : RecordExtras) (g : GhostState Bytes),
          b₁.party = b₂.party → b₁.epochs = b₂.epochs →
          b₁.bytes = encodeRecordUnderExtras (fun _ => x₁') g →
          b₂.bytes = encodeRecordUnderExtras (fun _ => x₀) g →
          (encodeRecordUnderExtras (fun _ => x₀) g).length < 2 ^ 31 →
          b₁ = { b₂ with bytes := rewrapSessionRecord x₁' b₂.bytes } := by
        rintro ⟨p₁, s₁, e₁⟩ ⟨p₂, s₂, e₂⟩ x₁' x₀ g rfl rfl rfl rfl hlen
        have hlt : (encStateUnderExtras x₀ g.session).length < 2 ^ 64 := by
          simp only [encodeRecordUnderExtras, msgField, lenField, List.length_append] at hlen
          omega
        exact congrArg (BinState.mk p₁ · e₁) (rewrapSessionRecord_encodeRecordUnderExtras x₀ x₁' g hlt).symm
      cases P_p with
      | A =>
          rcases ctx.hGs.hA.hbody with ⟨xA₀, gA, _, _, _, hb₁, hb₂, hwf, _⟩
          exact hrewrap _ _ _ xA₀ gA (ctx.hGs.hA.hp₁.trans ctx.hGs.hA.hp₂.symm)
            ctx.hGs.hA.hep hb₁ hb₂ (hwf.1 xA₀ gA rfl).2.2
      | B =>
          have hba : ctx.im₂.bobAccepted = true := Bool.eq_true_of_not_eq_false fun hba => by
            have hep0 : ctx.gs₂.epoch .B = 0 := ctx.hGs.hepoch ▸ ctx.hGs.hepochB0 hba
            simp [SmCtx.cliCfg, bhConfigSpkS, configRefuseEarlyBobCorr, noBobCorrInEpoch0, hep0] at hskip
          have hB' : PartyInvB ctx.bi₂ ctx.sigs ctx.wm true (ctx.gs₁.st .B) (ctx.gs₂.st .B) := hba ▸ ctx.hGs.hB
          rcases hB'.hbody with ⟨hf, _⟩ | ⟨_, _, xB₀, gB, _, _, _, hb₁, hb₂, hwf, _⟩
          · cases hf
          · exact hrewrap _ _ _ xB₀ gB (hB'.hp₁.trans hB'.hp₂.symm) hB'.hep hb₁ hb₂ (hwf.1 xB₀ gB rfl).2.2
    have hcomp_eq : (ctx.gs₁.trans.filter fun r => r.pos.sender == P_p.other).map Record.pos =
        (ctx.gs₂.trans.filter fun r => r.pos.sender == P_p.other).map Record.pos :=
      list_forall2_pos_map_a3 (list_forall2_filter_pos_a3 ctx.hGs.htrans (fun pos => pos.sender == P_p.other))
    rw [hbin_eq]
    exact .pure ⟨rfl, rfl, ctx.relSameGs
      { ctx.hGs with
        htL := by simp [GameState.afterCorr, GameState.leak, ctx.hGs.htL, ctx.hGs.hepoch],
        hcomp := by simp [GameState.afterCorr, GameState.leak, hcomp_eq, ctx.hGs.hcomp],
        hleaks := by simp [GameState.afterCorr, GameState.leak, ctx.hGs.htL, ctx.hGs.hepoch, ctx.hGs.hleaks],
        hcorrs := by simp [GameState.afterCorr, ctx.hGs.hepoch, ctx.hGs.hcorrs] }⟩

private theorem SmCtx.deliverB (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (hnoEarly : (!ctx.im₂.bobAccepted && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false) (c : Bytes) :
    ctx.stepRel (.inl (.inl (.inr (.B, c)))) := by
  let align₁ (x : Bytes) := bhAlignTransForBob ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr x ctx.gs₁
  let align₂ (x : Bytes) := bhAlignTransForBob ctx.im₂.bobAccepted ctx.bi₂.meA.regId ctx.bi₂.hdr x ctx.gs₂
  let part₁ (x : Bytes) := bhPartneredInnerBytes ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr x
  let part₂ (x : Bytes) := bhPartneredInnerBytes ctx.im₂.bobAccepted ctx.bi₂.meA.regId ctx.bi₂.hdr x
  let wmAcc : WkgInstMeta :=
    if ctx.im₂.bobAccepted then ctx.wm else { ctx.wm with bobRemoteRegId := ctx.wm.randRegIdA, bobAcc := true }
  let σAcc (r : Option (RecvResult (Plain ℓ))) : WkgState S :=
    if ctx.im₂.bobAccepted then ctx.σ
    else match r with
      | some (.accepted _ _ _) => { ctx.σ with insts := fun j => if j = ctx.i then some wmAcc else ctx.σ.insts j }
      | _ => ctx.σ
  have hclose_invalid : ∀ (inner : Bytes), part₁ c = some inner → bhWireInnerBytes c = some inner →
      (inner = [] ∨ inner.head? = some wirePrekey) →
      ctx.wkgRun (.inl (.inl (.inr (.B, c)))) =
        (query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inl (.inr (.B, [])))⟩) >>= fun _ => pure (none, ctx.σ)) →
      ctx.stepRel (.inl (.inl (.inr (.B, c)))) := fun inner hp1 hc_in hbad hw => by
    have hall := (list_forall2_mem_a3 ctx.hGs.htrans
      (P := fun r => ¬(r.pos.sender = .A ∧ bhWireInnerBytes r.ct = some inner)) (Q := fun _ => True) fun r₁ _ hr =>
      ⟨fun ⟨hA, hin⟩ => hbad.elim (transRel_inner_props hr hA hin).1 (transRel_inner_props hr hA hin).2.1, trivial⟩).1
    have hprops := bhAlignTransForBob_props_a3 ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁
    have hit : (bhAlignTransForBob ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁).inTransit .A c = none := by
      unfold bhAlignTransForBob GameState.inTransit
      cases hba : ctx.im₁.bobAccepted with
      | false =>
          exact List.find?_eq_none.mpr fun r hr hp => hall r hr ⟨beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).1,
            by rw [of_decide_eq_true ((Bool.and_eq_true _ _).mp hp).2, hc_in]⟩
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c = some inner from hba ▸ hp1]
          rw [find_bhAlignTransList_a3 inner c hc_in ctx.gs₁.trans,
            List.find?_eq_none.mpr fun r hr hp => hall r hr ⟨beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).1,
              beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).2⟩]
          rfl
    refine ctx.closeBobNil hnoEarly false none ?_ hw
    unfold kgModStepLocalSM
    dsimp only [part₁] at hp1
    simp only [hp1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [ctx.kgModRunStd]
    dsimp only
    change WriterT.run (StateT.run (deliverRM _ _ (.B, c)) _) >>= _ = _
    rw [deliverRM_run_a3 _ _ (fun _ _ _ => rfl), hprops.1]
    cases hwin : ctx.gs₁.win with
    | true =>
        simp only [↓reduceIte, pure_bind, restoreBobTrans, hprops.2.2.2.1, kgModMetaAfterSM,
          bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ctx.ds₁SetSelf]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show Party.B.other = .A from rfl, hit, pure_bind,
          restoreBobTrans, hprops.2.2.2.1, kgModMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, ctx.ds₁SetSelf]
  have hdeliv_step : ∀ (c₂ : Bytes)
      (hpart₁ : (part₁ c).isNone = false) (hpart₂ : (part₂ c₂).isNone = false)
      (hw : ctx.wkgRun (.inl (.inl (.inr (.B, c)))) =
        query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inl (.inr (.B, c₂)))⟩) >>= fun r => pure (r, σAcc r))
      (hinTr : ((align₁ c).inTransit .A c = none ∧ (align₂ c₂).inTransit .A c₂ = none) ∨
        (∃ r₁ r₂, (align₁ c).inTransit .A c = some r₁ ∧ (align₂ c₂).inTransit .A c₂ = some r₂ ∧
          r₁.pos = r₂.pos ∧ ctx.bobRcvRel wmAcc c c₂)),
      ctx.stepRel (.inl (.inl (.inr (.B, c)))) := by
    intro c₂ hpart₁ hpart₂ hw hinTr
    have hp₁ := bhAlignTransForBob_props_a3 ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁
    have hp₂ := bhAlignTransForBob_props_a3 ctx.im₂.bobAccepted ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ ctx.gs₂
    refine ctx.stepLocal (.inl (.inl (.inr (.B, c₂)))) (ctx.hne_of hnoEarly _) (ctx.hne_of hnoEarly _)
      (fun r => (r, σAcc r)) hw ?_
    unfold kgModStepLocalSM cliStepLocalSMCoinLogged
    dsimp only [part₁, part₂] at hpart₁ hpart₂
    simp only [hpart₁, hpart₂, Bool.false_eq_true, ↓reduceIte]
    rw [ctx.kgModRunStd, ctx.cliRunStd]
    simp only [bind_assoc, pure_bind]
    refine ctx.deliverCore .B c c₂ (align₁ c) (align₂ c₂)
      hp₁.1 hp₂.1 (hp₁.2.1 .B) (hp₂.2.1 .B) hp₁.2.2.1 hp₂.2.2.1
      (fun r gsOut => restoreBobTrans (align₁ c) ctx.gs₁ gsOut c r)
      (fun r gsOut => restoreBobTrans (align₂ c₂) ctx.gs₂ gsOut c₂ r)
      (fun r => kgModMetaAfterSM (PQC := BitVec 512) ctx.ds₁ ctx.bi₁ ctx.im₁ (.inl (.inl (.inr (.B, c)))) r)
      (fun r => bhMetaAfterSM (PQC := BitVec 512) ctx.ds₂ ctx.bi₂ ctx.im₂ (.inl (.inl (.inr (.B, c₂)))) r)
      σAcc (fun _ hr => ⟨hr.elim (· ▸ hp₁.2.2.2.1) (· ▸ hp₁.2.2.2.1),
        hr.elim (· ▸ hp₂.2.2.2.1) (· ▸ hp₂.2.2.2.1),
        hr.elim (fun h => by simp [h, kgModMetaAfterSM, bhIsBobAcceptSMResp])
          (fun h => by simp [h, kgModMetaAfterSM, bhIsBobAcceptSMResp]),
        hr.elim (fun h => by simp [h, bhMetaAfterSM, bhIsBobAcceptSMResp])
          (fun h => by simp [h, bhMetaAfterSM, bhIsBobAcceptSMResp]),
        hr.elim (fun h => by simp [σAcc, h]) (fun h => by simp [σAcc, h])⟩) ?_
    rcases hinTr with h | ⟨r₁, r₂, hs1, hs2, hpos, hrcv⟩
    · exact Or.inl h
    · refine Or.inr ⟨r₁, r₂, hs1, hs2, hpos, fun rc => ?_⟩
      rcases hrcv rc with h | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hB'⟩
      · exact Or.inl h
      · refine Or.inr ⟨s₁', s₂', t, idx, pt, hr1, hr2, ?_⟩
        dsimp only [restoreBobTrans]
        rw [hs1, hs2]
        dsimp only [align₁, align₂]
        rw [hpos, hp₁.2.2.2.2 .B s₁' r₂.pos _, hp₂.2.2.2.2 .B s₂' r₂.pos _]
        cases hba : ctx.im₂.bobAccepted with
        | true =>
            have hba₁ : ctx.im₁.bobAccepted = true := ctx.hI.hbobAcc_im.trans hba
            have hGs_acc := instGsRel_accept_B_withTrans ctx.hGs ⟨rfl, rfl, rfl, rfl⟩
              (by simpa [wmAcc, hba] using hB') r₂.pos
              (list_forall2_filter_pos_a3 ctx.hGs.htrans (fun p => p != r₂.pos))
            simp only [σAcc, kgModMetaAfterSM, bhMetaAfterSM, hba₁, hba, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            exact ctx.relSameGs (hba ▸ hGs_acc)
        | false =>
            have hba₁ : ctx.im₁.bobAccepted = false := ctx.hI.hbobAcc_im.trans hba
            have hne_ik : bhInstIkACorrupted ctx.ds₂ ctx.bi₂ = false := by simpa [hba] using hnoEarly
            have hGs_acc := instGsRel_accept_B_withTrans
              (wm' := { ctx.wm with bobRemoteRegId := ctx.wm.randRegIdA, bobAcc := true }) ctx.hGs
              ⟨rfl, rfl, rfl, rfl⟩ (by simpa [wmAcc, hba] using hB') r₂.pos
              ((list_forall2_filter_pos_a3 ctx.hGs.htrans (fun p => p != r₂.pos)).imp fun _ _ h => h)
            simp only [σAcc, wmAcc, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp, hba₁, hba,
              Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
              (hopA3Rel_ikACorr_eq ctx.hRel ctx.hI).trans hne_ik, hne_ik]
            exact hopA3Rel_update_inst ctx.hRel ctx.i ctx.hi { ctx.bi₁ with gs := some _ }
              { ctx.im₁ with bobAccepted := true, ikACorrAtAccept := false }
              { ctx.bi₂ with gs := some _ } { ctx.im₂ with bobAccepted := true, ikACorrAtAccept := false }
              { ctx.wm with bobRemoteRegId := ctx.wm.randRegIdA, bobAcc := true }
              { ctx.hI with
                hbobAcc_im := rfl, hikACorr := rfl
                hgs := ⟨_, _, rfl, rfl, hGs_acc.hb, hGs_acc.hwin, fun _ => ⟨rfl, instGsRel_with_gs hGs_acc⟩⟩ }
  have hpost_step : ∀ (c₂ inner : Bytes) (hba : ctx.im₂.bobAccepted = true)
      (hp₁_t : bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c = some inner)
      (hp₂_t : bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ = some inner)
      (hc₁_in : bhWireInnerBytes c = some inner) (hc₂_in : bhWireInnerBytes c₂ = some inner)
      (hw : ctx.wkgRun (.inl (.inl (.inr (.B, c)))) =
        query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inl (.inr (.B, c₂)))⟩) >>= fun r => pure (r, ctx.σ))
      (hrcv_all : inner.length ≤ 1_002_030 → ctx.bobRcvRel ctx.wm c c₂),
      ctx.stepRel (.inl (.inl (.inr (.B, c)))) := by
    intro c₂ inner hba hp₁_t hp₂_t hc₁_in hc₂_in hw hrcv_all
    have hba₁ : ctx.im₁.bobAccepted = true := ctx.hI.hbobAcc_im.trans hba
    refine hdeliv_step c₂ (by simp [part₁, hba₁, hp₁_t]) (by simp [part₂, hba, hp₂_t])
      (by simpa [σAcc, hba] using hw) ?_
    unfold align₁ align₂ GameState.inTransit bhAlignTransForBob
    rw [hba₁, hba]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp₁_t, hp₂_t,
      find_bhAlignTransList_a3 inner c hc₁_in, find_bhAlignTransList_a3 inner c₂ hc₂_in]
    rcases list_forall2_find?_a3 ctx.hGs.htrans
        (p₁ := fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner)
        (p₂ := fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner)
        (fun _ _ hr => by simp only [hr.1, transRel_bhWireInnerBytes hr]) with
      ⟨hn1, hn2⟩ | ⟨r₁, r₂, hs1, hs2, hr, hp1, _⟩
    · exact Or.inl ⟨by simp [hn1], by simp [hn2]⟩
    · have hp := (Bool.and_eq_true _ _).mp hp1
      obtain ⟨_, _, hlen_in⟩ := transRel_inner_props hr (beq_iff_eq.mp hp.1) (beq_iff_eq.mp hp.2)
      exact Or.inr ⟨{ r₁ with ct := c }, { r₂ with ct := c₂ }, by simp [hs1], by simp [hs2], hr.1,
        by simpa [wmAcc, hba] using hrcv_all hlen_in⟩
  cases hdec : bhDecodePreKeyMsgE c with
  | none =>
      have hp_eq : part₁ c = part₂ c := by
        unfold part₁ part₂ bhPartneredInnerBytes
        rw [ctx.hI.hbobAcc_im, hdec]
      have hw_pass : ctx.wkgRun (.inl (.inl (.inr (.B, c)))) =
          query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inl (.inr (.B, c)))⟩) >>= fun r => pure (r, ctx.σ) := by
        unfold SmCtx.wkgRun wkgHandle
        rw [ctx.wkgWithInst_eq]
        simp only [hdec, StateT.run_lift]
      cases hp : part₂ c with
      | none =>
          exact ctx.closePureLocal (.inl (.inl (.inr (.B, c)))) hnoEarly none none (fun r => (r, ctx.σ)) rfl hw_pass
            (by simp [kgModStepLocalSM, show bhPartneredInnerBytes ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c =
              none from hp_eq.trans hp])
            (by simp [cliStepLocalSMCoinLogged, show bhPartneredInnerBytes ctx.im₂.bobAccepted ctx.bi₂.meA.regId
              ctx.bi₂.hdr c = none from hp])
      | some inner =>
          have hba : ctx.im₂.bobAccepted = true := Bool.eq_true_of_not_eq_false fun h => by
            simp [part₂, bhPartneredInnerBytes, h, hdec] at hp
          have hc_in := bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp
          exact hpost_step c inner hba ((ctx.hI.hbobAcc_im.trans hba) ▸ hp_eq.trans hp) (hba ▸ hp) hc_in hc_in hw_pass
            (fun _ rc => kgModReceive_a3_B_postAccept hSpec ctx.hI.hhdr1 (hba ▸ ctx.hGs.hB) c c (Or.inl ⟨rfl, hdec⟩) rc)
  | some m =>
      have hp1_eq : part₁ c = bhPartneredInnerBytes ctx.wm.bobAcc ctx.wm.randRegIdA ctx.wm.hdr1 c := by
        unfold part₁
        rw [ctx.hI.hbobAcc_im, ← ctx.hwm_acc, ctx.hI.hregA, ctx.hI.hhdr, ctx.hI.hhdr1]
      cases hp : bhPartneredInnerBytes ctx.wm.bobAcc ctx.wm.randRegIdA ctx.wm.hdr1 c with
      | none =>
          exact ctx.closeBobNil hnoEarly false none
            (by simp [kgModStepLocalSM, show bhPartneredInnerBytes ctx.im₁.bobAccepted ctx.bi₁.regIdA ctx.bi₁.hdr c =
              none from hp1_eq.trans hp])
            (by
              rw [ite_eq_right Bool.false_ne_true]
              unfold SmCtx.wkgRun wkgHandle
              rw [ctx.wkgWithInst_eq]
              simp only [hdec, hp, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind])
      | some inner =>
          have hc_in := bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp
          by_cases hemp : inner.isEmpty = true
          · exact hclose_invalid inner (hp1_eq.trans hp) hc_in (Or.inl (List.isEmpty_iff.mp hemp))
              (by
                unfold SmCtx.wkgRun wkgHandle
                rw [ctx.wkgWithInst_eq]
                simp only [hdec, hp, hemp, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  bind_assoc, pure_bind])
          · have hemp_f : inner.isEmpty = false := Bool.eq_false_iff.mpr hemp
            cases hba : ctx.im₂.bobAccepted with
            | false =>
                have hba₁ : ctx.im₁.bobAccepted = false := ctx.hI.hbobAcc_im.trans hba
                have hba_w : ctx.wm.bobAcc = false := ctx.hwm_acc.trans hba
                have hp_w : bhPartneredInnerBytes false ctx.wm.randRegIdA ctx.wm.hdr1 c = some inner := hba_w ▸ hp
                have hc₁_eq : c = wirePrekey :: (bhExpectedPreKeyMsg ctx.wm.randRegIdA ctx.wm.hdr1 inner).bytes := by
                  simp only [bhPartneredInnerBytes, hdec, Bool.not_false, ↓reduceIte] at hp_w
                  split_ifs at hp_w with heq
                  exact (Option.some.inj hp_w) ▸ (beq_iff_eq.mp heq)
                have hm_reg : m.regId = ctx.wm.randRegIdA :=
                  congrArg PreKeyMessageFields.regId
                    (Option.some.inj (by simpa [hc₁_eq, bhDecodePreKeyMsgE_wirePrekey_kg] using hdec)).symm
                set c₀ := wirePrekey :: (bhExpectedPreKeyMsg ctx.wm.origRegIdA ctx.wm.hdr0 inner).bytes
                have hp₀ : bhPartneredInnerBytes false ctx.bi₂.meA.regId ctx.bi₂.hdr c₀ = some inner := by
                  simp [bhPartneredInnerBytes, c₀, bhDecodePreKeyMsgE_wirePrekey_kg,
                    ctx.hI.horigRegA, ctx.hI.hhdr0, bhExpectedPreKeyMsg]
                have hhw : ctx.wkgRun (.inl (.inl (.inr (.B, c)))) =
                    query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inl (.inr (.B, c₀)))⟩) >>=
                      fun optRr => pure (optRr, σAcc optRr) := by
                  unfold SmCtx.wkgRun wkgHandle
                  rw [ctx.wkgWithInst_eq]
                  simp only [hdec, hba_w, hp_w, hemp_f, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_bind, StateT.run_lift, bind_assoc, hm_reg]
                  refine bind_congr fun optRr => ?_
                  rcases optRr with _ | (_ | _)
                  · simp [σAcc, hba]
                  · simp [σAcc, hba]
                  · simp [σAcc, wmAcc, hba]
                refine hdeliv_step c₀ (by simp [hp1_eq, hp]) (by simp [part₂, hba, hp₀]) hhw ?_
                unfold align₁ align₂ GameState.inTransit bhAlignTransForBob
                rw [hba₁, hba]
                simp only [Bool.not_false, ↓reduceIte]
                rcases list_forall2_find_preAccept_a3 ctx.hGs.htrans inner with
                  ⟨hn1, hn2⟩ | ⟨r₁, r₂, hs1, hs2, hpos, hlen_in⟩
                · exact Or.inl ⟨hc₁_eq.symm ▸ hn1, hn2⟩
                · exact Or.inr ⟨r₁, r₂, hc₁_eq.symm ▸ hs1, hs2, hpos, fun rc => by
                    rw [hc₁_eq]
                    simpa [wmAcc, hba] using kgModReceive_a3_B_preAccept hSpec ctx.hI.horigRegA ctx.hI.hhdr0
                      ctx.hI.hhdr1 ctx.hI.hspk0 ctx.hI.hpq0 ctx.hI.hkeysSpk0 ctx.hI.hkeysKpk0 ctx.hI.hopkMatch
                      ctx.hI.hopkLt (hba ▸ ctx.hGs.hB) inner hlen_in rc⟩
            | true =>
                have hba₁ : ctx.im₁.bobAccepted = true := ctx.hI.hbobAcc_im.trans hba
                have hba_w : ctx.wm.bobAcc = true := ctx.hwm_acc.trans hba
                have hp_t_w : bhPartneredInnerBytes true ctx.wm.randRegIdA ctx.wm.hdr1 c = some inner := hba_w ▸ hp
                by_cases hpk_in : (bhDecodePreKeyMsgE inner).isSome = true
                · obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hpk_in
                  exact hclose_invalid inner (hp1_eq.trans hp) hc_in
                    (Or.inr ((bhDecodePreKeyMsgE_eq_some_imp_kg hm').1.symm ▸ rfl))
                    (by
                      unfold SmCtx.wkgRun wkgHandle
                      rw [ctx.wkgWithInst_eq]
                      simp only [hdec, hba_w, hp_t_w, hemp_f, hpk_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind])
                · have hpk_f : (bhDecodePreKeyMsgE inner).isSome = false := Bool.eq_false_iff.mpr hpk_in
                  obtain ⟨hm_in, hp₂_t, _, hrcv_pk⟩ := ctx.bobPostPrekey hSpec c inner m hba hdec hp_t_w
                  set c₂ := wireWhisper :: inner
                  exact hpost_step c₂ inner hba (hba₁ ▸ hp1_eq.trans hp) hp₂_t hc_in
                    (bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp₂_t) (by
                      unfold SmCtx.wkgRun wkgHandle
                      rw [ctx.wkgWithInst_eq]
                      simp only [hdec, hba_w, hp_t_w, hemp_f, hpk_f, c₂, Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte, StateT.run_lift]
                      rfl)
                    (fun hlen_in rc => by
                      obtain ⟨hc_cap, hc_short, _, hm_lt⟩ := preKey_lenOk_of_inner_a3 m (hm_in.symm ▸ hlen_in)
                      have hc_eq := (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1
                      exact hrcv_pk (hc_eq ▸ hc_cap) (hc_eq ▸ hc_short) hm_lt rc)

private theorem SmCtx.injectB (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (hnoEarly : (!ctx.im₂.bobAccepted && bhInstIkACorrupted ctx.ds₂ ctx.bi₂) = false) (c : Bytes) :
    ctx.stepRel (.inl (.inr (.B, c))) := by
  have hw_pass_of : bhDecodePreKeyMsgE c = none →
      ctx.wkgRun (.inl (.inr (.B, c))) =
        query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inr (.B, c))⟩) >>= fun r => pure (r, ctx.σ) :=
    fun hdec => by
      unfold SmCtx.wkgRun wkgHandle
      rw [ctx.wkgWithInst_eq]
      simp only [hdec, StateT.run_lift]
  by_cases hmal : bhMalformedPreKeyForBob ctx.im₂.bobAccepted ctx.bi₂.hdr c = true
  · have hdec := bhMalformedPreKeyForBob_imp_decode_none hmal
    have hmal₁ : bhMalformedPreKeyForBob ctx.im₁.bobAccepted ctx.bi₁.hdr c = true :=
      ctx.hI.hbobAcc_im ▸ ctx.hI.hhdr ▸ hmal
    refine ctx.stepLocal (.inl (.inr (.B, c))) (ctx.hne_of hnoEarly _) (ctx.hne_of hnoEarly _)
      (fun r => (r, ctx.σ)) (hw_pass_of hdec) ?_
    unfold kgModStepLocalSM cliStepLocalSMCoinLogged
    simp only [hmal₁, hmal, ↓reduceIte, StateT.run_bind, StateT.run_pure, kgWriterT_run_bind,
      kgWriterT_run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.append_nil]
    rw [ctx.kgModRunStd, ctx.cliRunStd]
    simp only [bind_assoc, pure_bind]
    obtain ⟨hit1, hit2⟩ := inTransit_A_none_of_malformed_a3 ctx.hGs.htrans hmal
    change ProbRel _ ((((injectRM ctx.kgSch (2 + 1) qep ctx.kgCfg (.B, c)).run ctx.gs₁).run) >>= _)
      ((((injectRM ctx.cliSch (2 + 1) qep ctx.cliCfg (.B, c)).run ctx.gs₂).run) >>= _)
    rw [injectRM_run_a3, injectRM_run_a3, ctx.hGs.hwin,
      show ctx.gs₁.inTransit Party.B.other c = none from hit1,
      show ctx.gs₂.inTransit Party.B.other c = none from hit2,
      show ctx.gs₁.safeInj (2 + 1) = ctx.gs₂.safeInj (2 + 1) by simp [GameState.safeInj, ctx.hGs.htL, ctx.hGs.hepoch],
      show ctx.kgCfg.injOK c = ctx.cliCfg.injOK c from rfl]
    simp only [Option.isSome_none, Bool.or_false]
    by_cases hskip : (ctx.gs₂.win || !ctx.gs₂.safeInj (2 + 1) || !ctx.cliCfg.injOK c) = true
    · simp only [hskip, ↓reduceIte, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp,
        Bool.and_false, Bool.false_eq_true]
      exact .pure ⟨rfl, rfl, ctx.relSameGs ctx.hGs⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine .sample ($ᵗ BitVec 256) fun rc => ?_
      dsimp only [kgModScheme, cliPqScheme]
      obtain ⟨hr1, hr2⟩ := kgModReceive_a3_B_malformed hSpec ctx.hI.hhdr1 ctx.hGs.hB c hmal rc
      rw [ctx.kgRcv_eq, hr1, hr2]
      simp only [pure_bind, kgModMetaAfterSM, bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact .pure ⟨rfl, rfl, ctx.relSameGs ctx.hGs⟩
  have hmal_f : bhMalformedPreKeyForBob ctx.im₂.bobAccepted ctx.bi₂.hdr c = false := Bool.eq_false_iff.mpr hmal
  have hmal₁_f : bhMalformedPreKeyForBob ctx.im₁.bobAccepted ctx.bi₁.hdr c = false :=
    ctx.hI.hbobAcc_im ▸ ctx.hI.hhdr ▸ hmal_f
  cases hba : ctx.im₂.bobAccepted with
  | false =>
      have hba₁ : ctx.im₁.bobAccepted = false := ctx.hI.hbobAcc_im.trans hba
      have hba_w : ctx.wm.bobAcc = false := ctx.hwm_acc.trans hba
      rw [hba] at hmal_f
      rw [hba₁] at hmal₁_f
      cases hdec : bhDecodePreKeyMsgE c with
      | some _ =>
          exact ctx.closeBobNil hnoEarly true none (by simp [kgModStepLocalSM, hba₁, hmal₁_f])
            (by
              rw [ite_eq_left rfl]
              unfold SmCtx.wkgRun wkgHandle
              rw [ctx.wkgWithInst_eq]
              simp only [hdec, hba_w, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_pure, bind_assoc, pure_bind])
      | none =>
          exact ctx.closePureLocal (.inl (.inr (.B, c))) hnoEarly none none (fun r => (r, ctx.σ)) rfl (hw_pass_of hdec)
            (by simp [kgModStepLocalSM, hba₁, hmal₁_f]) (by simp [cliStepLocalSMCoinLogged, hba, hmal_f])
  | true =>
      have hba₁ : ctx.im₁.bobAccepted = true := ctx.hI.hbobAcc_im.trans hba
      have hba_w : ctx.wm.bobAcc = true := ctx.hwm_acc.trans hba
      rw [hba] at hmal_f
      rw [hba₁] at hmal₁_f
      have hnot_inTr : ∀ {St : Type} (gs : GameState St (Plain ℓ) Bytes) (x inner : Bytes),
          bhWireInnerBytes x = some inner →
          gs.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = false →
          gs.inTransit .A x = none := fun gs x inner hx hnot =>
        List.find?_eq_none.mpr fun r hr hpred => by
          have hp := (Bool.and_eq_true _ _).mp hpred
          exact Bool.false_ne_true (hnot.symm.trans
            (List.any_eq_true.mpr ⟨r, hr, by simp [hp.1, of_decide_eq_true hp.2, hx]⟩))
      have hstep_core : ∀ (c₂ inner : Bytes) (hmal₂ : bhMalformedPreKeyForBob true ctx.bi₂.hdr c₂ = false)
          (hskip₁ : ((bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c).isNone ||
            bhPartneredInTransitA true ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁) = false)
          (hskip₂ : ((bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂).isNone ||
            bhPartneredInTransitA true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ ctx.gs₂) = false)
          (hc₁_in : bhWireInnerBytes c = some inner) (hc₂_in : bhWireInnerBytes c₂ = some inner)
          (hnot2 : ctx.gs₂.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = false)
          (hinj : bhInjOK decT encT c = bhInjOK decT encT c₂)
          (hw : ctx.wkgRun (.inl (.inr (.B, c))) =
            query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inr (.B, c₂))⟩) >>= fun r => pure (r, ctx.σ))
          (hrcv_all : ctx.bobRcvRel ctx.wm c c₂), ctx.stepRel (.inl (.inr (.B, c))) := by
        intro c₂ inner hmal₂ hskip₁ hskip₂ hc₁_in hc₂_in hnot2 hinj hw hrcv_all
        have hit_eq : (ctx.gs₁.inTransit Party.B.other c).isSome = (ctx.gs₂.inTransit Party.B.other c₂).isSome := by
          dsimp only [Party.other]
          rw [hnot_inTr ctx.gs₁ c inner hc₁_in ((list_forall2_any_inner_a3 ctx.hGs.htrans inner).trans hnot2),
            hnot_inTr ctx.gs₂ c₂ inner hc₂_in hnot2]
        refine ctx.stepLocal (.inl (.inr (.B, c₂))) (ctx.hne_of hnoEarly _) (ctx.hne_of hnoEarly _)
          (fun r => (r, ctx.σ)) hw ?_
        unfold kgModStepLocalSM cliStepLocalSMCoinLogged
        simp only [hba₁, hba, hmal₁_f, hmal₂, hskip₁, hskip₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ctx.kgModRunStd, ctx.cliRunStd]
        simp only [bind_assoc, pure_bind, kgModMetaAfterSM, bhMetaAfterSM, hba₁, hba,
          Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ctx.injectCore .B c c₂ hit_eq hinj (fun _ => ctx.im₁) (fun _ => ctx.im₂) (fun _ => ctx.σ)
          (fun _ _ => ⟨rfl, rfl, rfl⟩) fun rc => ?_
        rcases hrcv_all rc with h | ⟨s₁', s₂', t, idx, pt, hr1, hr2, hB'⟩
        · exact Or.inl h
        · have hGs_acc := instGsRel_accept_B_withTrans ctx.hGs ⟨rfl, rfl, rfl, rfl⟩ hB' ⟨Party.A, t, idx⟩
            (list_forall2_filter_pos_a3 ctx.hGs.htrans (fun p => p != ⟨Party.A, t, idx⟩))
          exact Or.inr ⟨s₁', s₂', t, idx, pt, hr1, hr2, ctx.relSameGs (hba ▸ hGs_acc)⟩
      have hpit_of : ∀ {c₂ : Bytes},
          bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c =
            bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ →
          bhPartneredInTransitA true ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁ =
            bhPartneredInTransitA true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ ctx.gs₂ := fun {c₂} hpeq => by
        unfold bhPartneredInTransitA
        rw [hpeq]
        cases bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ with
        | none => rfl
        | some inner => exact list_forall2_any_inner_a3 ctx.hGs.htrans inner
      cases hdec : bhDecodePreKeyMsgE c with
      | none =>
          have hp_eq : bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c =
              bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c := by
            unfold bhPartneredInnerBytes
            rw [hdec]
          have hpit_eq := hpit_of hp_eq
          by_cases hguard : ((bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c).isNone ||
              bhPartneredInTransitA true ctx.bi₂.meA.regId ctx.bi₂.hdr c ctx.gs₂) = true
          · exact ctx.closePureLocal (.inl (.inr (.B, c))) hnoEarly none none (fun r => (r, ctx.σ)) rfl
              (hw_pass_of hdec)
              (by simp [kgModStepLocalSM, hba₁, hmal₁_f, hp_eq, hpit_eq, hguard])
              (by simp [cliStepLocalSMCoinLogged, hba, hmal_f, hguard])
          · have hgf := Bool.eq_false_iff.mpr hguard
            have hparts := Bool.or_eq_false_iff.mp hgf
            cases hp : bhPartneredInnerBytes true ctx.bi₂.meA.regId ctx.bi₂.hdr c with
            | none => simp [hp] at hparts
            | some inner =>
                have hc_in := bhWireInnerBytes_of_partnered_a3 true ctx.bi₂.meA.regId ctx.bi₂.hdr c inner hp
                exact hstep_core c inner hmal_f (by simpa [hp_eq, hpit_eq] using hgf) hgf hc_in hc_in
                  (by simpa [bhPartneredInTransitA, hp] using hparts.2) rfl (hw_pass_of hdec)
                  (fun rc => kgModReceive_a3_B_postAccept hSpec ctx.hI.hhdr1 (hba ▸ ctx.hGs.hB) c c
                    (Or.inl ⟨rfl, hdec⟩) rc)
      | some m =>
          by_cases hlen_ok : (decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
              decide (m.inner.length + 2048 < 2 ^ 32)) = true
          · have hp_eq : bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c =
                bhPartneredInnerBytes true ctx.wm.randRegIdA ctx.wm.hdr1 c := by
              rw [ctx.hI.hregA, ctx.hI.hhdr, ctx.hI.hhdr1]
            cases hp : bhPartneredInnerBytes true ctx.wm.randRegIdA ctx.wm.hdr1 c with
            | none =>
                exact ctx.closeBobNil hnoEarly true none (by simp [kgModStepLocalSM, hba₁, hmal₁_f, hp_eq, hp])
                  (by
                    rw [ite_eq_left rfl]
                    unfold SmCtx.wkgRun wkgHandle
                    rw [ctx.wkgWithInst_eq]
                    simp only [hdec, hba_w, hlen_ok, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind])
            | some inner =>
                obtain ⟨hm_in, hp₂, hmal_c₂, hrcv_pk⟩ := ctx.bobPostPrekey hSpec c inner m hba hdec hp
                set c₂ := wireWhisper :: inner
                have hpit_eq := hpit_of (by rw [hp_eq, hp, hp₂])
                have hw_w : ctx.wkgRun (.inl (.inr (.B, c))) =
                    query (spec := CliSpec S ℓ) (.inr ⟨ctx.i, .inl (.inr (.B, c₂))⟩) >>= fun r => pure (r, ctx.σ) := by
                  unfold SmCtx.wkgRun wkgHandle
                  rw [ctx.wkgWithInst_eq]
                  simp only [hdec, hba_w, hlen_ok, hp, c₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_lift]
                  rfl
                by_cases hpit : bhPartneredInTransitA true ctx.bi₂.meA.regId ctx.bi₂.hdr c₂ ctx.gs₂ = true
                · exact ctx.closePureLocal (.inl (.inr (.B, c₂))) hnoEarly none none (fun r => (r, ctx.σ)) rfl hw_w
                    (by simp [kgModStepLocalSM, hba₁, hmal₁_f, hpit_eq, hpit])
                    (by simp [cliStepLocalSMCoinLogged, hba, hmal_c₂, hpit])
                · have hpit_f := Bool.eq_false_iff.mpr hpit
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen_ok
                  obtain ⟨⟨hcap_c, hshort_c⟩, hinner_lt⟩ := hlen_ok
                  have hinj_eq : bhInjOK decT encT c = bhInjOK decT encT c₂ := by
                    have hc₂_le : c₂.length ≤ c.length :=
                      (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1 ▸ by
                        simpa [c₂, hm_in] using whisper_inner_len_le_preKey_wire_a3 m
                    have hcap_val : stdinCapBytes = 1048576 := rfl
                    simp only [shortCiphertext, decide_eq_true_eq] at hshort_c
                    simp only [c₂, List.length_cons] at hc₂_le
                    simp [bhInjOK, hdec, bhDecodePreKeyMsgE_wireWhisper, shortCiphertext, hcap_c, c₂, hm_in,
                      show c.length < 4294967296 by omega, show inner.length < stdinCapBytes by omega,
                      show inner.length + 1 < 4294967296 by omega, show inner.length + 2048 < 4294967296 by omega]
                  exact hstep_core c₂ inner hmal_c₂ (by simp [hp_eq, hp, hpit_eq, hpit_f])
                    (by simp [hp₂, hpit_f]) (bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp)
                    (bhWireInnerBytes_of_partnered_a3 _ _ _ _ _ hp₂)
                    (by simpa [bhPartneredInTransitA, hp₂] using hpit_f) hinj_eq hw_w
                    (hrcv_pk hcap_c hshort_c hinner_lt)
          · have hinj_f : bhInjOK decT encT c = false := by
              unfold bhInjOK
              rw [hdec, ← Bool.and_assoc, Bool.eq_false_iff.mpr hlen_ok]
              rfl
            refine ctx.closeBobNil hnoEarly true none ?_ (by
              rw [ite_eq_left rfl]
              unfold SmCtx.wkgRun wkgHandle
              rw [ctx.wkgWithInst_eq]
              simp only [hdec, hba_w, Bool.eq_false_iff.mpr hlen_ok, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind])
            by_cases hskip : ((bhPartneredInnerBytes true ctx.bi₁.regIdA ctx.bi₁.hdr c).isNone ||
                  bhPartneredInTransitA true ctx.bi₁.regIdA ctx.bi₁.hdr c ctx.gs₁) = true
            · simp [kgModStepLocalSM, hba₁, hmal₁_f, hskip]
            · unfold kgModStepLocalSM
              simp only [hba₁, hmal₁_f, Bool.eq_false_iff.mpr hskip, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [ctx.kgModRunStd, show cliOracleImplRM KgModPartyState.bin ctx.kgSch (2 + 1) qep ctx.kgCfg
                  (.inl (.inr (.B, c))) = injectRM ctx.kgSch (2 + 1) qep ctx.kgCfg (.B, c) from rfl,
                injectRM_run_a3]
              simp only [show ctx.kgCfg.injOK c = false from hinj_f, Bool.not_false, Bool.or_true, pure_bind,
                kgModMetaAfterSM, hba₁, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                ctx.ds₁SetSelf]

end SmSteps

private theorem hopA3_sm_step {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt : Type}
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) (i : ℕ) (sq : (SmSpec ℓ).Domain) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b (.inr ⟨i, sq⟩) ds₁ kst₁ σ ds₂ kst₂ := by
  by_cases hi : i < ds₂.bhInsts.length
  · have hi_lt : i < qStart := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) hRel.hqStart_le
    obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel i hi
    set bi₁ := ds₁.insts[i]'(hRel.hinsts_len.symm ▸ hi)
    set im₁ := ds₁.instMeta[i]'(hRel.hmeta1_len.symm ▸ hi)
    set bi₂ := ds₂.bhInsts[i]'hi
    set im₂ := ds₂.instMeta[i]'(hRel.hmeta2_len.symm ▸ hi)
    have hbi₁ : ds₁.insts[i]? = some bi₁ := List.getElem?_eq_getElem (hRel.hinsts_len.symm ▸ hi)
    have him₁ : ds₁.instMeta[i]? = some im₁ := List.getElem?_eq_getElem (hRel.hmeta1_len.symm ▸ hi)
    have hbi₂ : ds₂.bhInsts[i]? = some bi₂ := List.getElem?_eq_getElem hi
    have him₂ : ds₂.instMeta[i]? = some im₂ := List.getElem?_eq_getElem (hRel.hmeta2_len.symm ▸ hi)
    cases hclean : bhDrvInstClean ds₂ i with
    | false =>
        have hclean₁ : kgModDrvInstClean ds₁ i = false := (hopA3Rel_clean_eq hRel i).trans hclean
        unfold HopStepRel rhsRunA3
        rw [show lhsRunA3 (qep := qep) decT encT b (.inr ⟨i, sq⟩) ds₁ kst₁ =
            pure (((bhSmDefaultWithSpqr sq, ds₁), kst₁), []) by
          change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, sq⟩).run ds₁).run kst₁).run = _
          simp [kgModDrvSM, hclean₁],
          rhsFused_sm_const_a3 (qep := qep) P_a3 run₀ realPEParams decT encT b σ ds₂ ds₂ kst₂ i hi_lt wm hwm sq
            fun sq' _ _ => by
              change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT
                (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr) ⟨i, sq'⟩).run ds₂).run kst₂).run = _
              simp [cliDrvSMCoinLogged, hclean]]
        exact .pure ⟨rfl, rfl, hRel⟩
    | true =>
        have hclean₁ : kgModDrvInstClean ds₁ i = true := (hopA3Rel_clean_eq hRel i).trans hclean
        have hik_false : im₂.ikACorrAtAccept = false := by
          unfold bhDrvInstClean at hclean
          rw [hbi₂, him₂] at hclean
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclean
          exact hclean.1.2
        obtain ⟨gs₁, gs₂, hgs₁, hgs₂, hgb, hgw, hGs_imp⟩ := hI.hgs
        obtain ⟨hwm_acc, hGs⟩ := hGs_imp hik_false
        by_cases hearly : (!im₂.bobAccepted && bhIsBobRecvSMQuery sq && bhInstIkACorrupted ds₂ bi₂) = true
        · have hep1 := (Bool.and_eq_true _ _).mp hearly
          have hep2 := (Bool.and_eq_true _ _).mp hep1.1
          have hba : im₂.bobAccepted = false := by simpa using hep2.1
          have hba₁ : im₁.bobAccepted = false := hI.hbobAcc_im.trans hba
          have hik₁ : kgModInstIkACorrupted ds₁ bi₁ = true := (hopA3Rel_ikACorr_eq hRel hI).trans hep1.2
          unfold HopStepRel rhsRunA3
          rw [show lhsRunA3 (qep := qep) decT encT b (.inr ⟨i, sq⟩) ds₁ kst₁ =
              pure (((bhSmDefaultWithSpqr sq,
                { ds₁ with instMeta := ds₁.instMeta.set i { im₁ with bobAccepted := true, ikACorrAtAccept := true } }),
                kst₁), []) by
            change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, sq⟩).run ds₁).run kst₁).run = _
            simp [kgModDrvSM, hclean₁, hbi₁, him₁, hba₁, hep2.2, hik₁],
            rhsFused_sm_const_a3 (qep := qep) P_a3 run₀ realPEParams decT encT b σ ds₂
              { ds₂ with instMeta :=
                ds₂.instMeta.set i { im₂ with bobAccepted := true, ikACorrAtAccept := true } } kst₂ i hi_lt wm hwm sq
              fun sq' hbr' _ => by
                change (((cliDrvSMCoinLogged S ℓ run₀ realPEParams qep decT encT
                  (liftQueryImplStateT2 (n := CoinLogM) bhNoExtWithSpqr) ⟨i, sq'⟩).run ds₂).run kst₂).run = _
                simp [cliDrvSMCoinLogged, hclean, hbi₂, him₂, hba, hbr' hep2.2, hep1.2]]
          have hupd := hopA3Rel_update_inst hRel i hi bi₁ { im₁ with bobAccepted := true, ikACorrAtAccept := true }
            bi₂ { im₂ with bobAccepted := true, ikACorrAtAccept := true } wm
            { hI with
              hbobAcc_im := rfl, hikACorr := rfl
              hgs := ⟨gs₁, gs₂, hgs₁, hgs₂, hgb, hgw, fun hf => by cases hf⟩ }
          rw [wkgState_update_self_a3 σ i hwm, List.set_getElem_self (hRel.hinsts_len.symm ▸ hi),
            List.set_getElem_self hi] at hupd
          exact .pure ⟨rfl, rfl, hupd⟩
        · let ctx : SmCtx S ℓ qep qStart qRem run₀ decT encT b :=
            { ds₁, kst₁, σ, ds₂, kst₂, hRel, i, hi, bi₁, im₁, bi₂, im₂, wm, gs₁, gs₂,
              hbi₁, him₁, hbi₂, him₂, hwm, hI, hgs₁, hgs₂, hGs, hwm_acc, hclean }
          rcases sq with (((⟨P_p, m, r⟩ | ⟨P_p, m₀, m₁, r⟩) | ⟨P_p, c⟩) | ⟨P_p, c⟩) | P_p
          · exact ctx.transmitChall hℓ hSpec P_p m m r false
          · exact ctx.transmitChall hℓ hSpec P_p m₀ m₁ r true
          · cases P_p with
            | A => exact ctx.aliceRecv hSpec c false
            | B => exact ctx.deliverB hSpec (Bool.eq_false_iff.mpr (by simpa [bhIsBobRecvSMQuery] using hearly)) c
          · cases P_p with
            | A => exact ctx.aliceRecv hSpec c true
            | B => exact ctx.injectB hSpec (Bool.eq_false_iff.mpr (by simpa [bhIsBobRecvSMQuery] using hearly)) c
          · exact ctx.corr P_p
  · have hl1 := hRel.hinsts_len
    have hnone1 : ds₁.insts[i]? = none := List.getElem?_eq_none (by omega)
    have hnone_σ : σ.insts i = none := hRel.hσ_none i (by omega)
    have hwi : ∀ {α : Type} (d : α) f, (wkgWithInst (S := S) (ℓ := ℓ) qStart i d f).run σ = pure (d, σ) :=
      fun d f => by
        unfold wkgWithInst
        by_cases hlt : i < qStart
        · simp [hlt, hnone_σ]
        · simp [hlt]
    unfold HopStepRel
    rw [show lhsRunA3 (qep := qep) decT encT b (.inr ⟨i, sq⟩) ds₁ kst₁ =
        pure (((bhSmDefaultWithSpqr sq, ds₁), kst₁), []) by
      change (((kgModDrvSM S ℓ X_a3 realPEParams qep decT encT ⟨i, sq⟩).run ds₁).run kst₁).run = _
      simp [kgModDrvSM, kgModDrvInstClean, hnone1],
      show rhsRunA3 (qep := qep) (qStart := qStart) run₀ decT encT b (.inr ⟨i, sq⟩) σ ds₂ kst₂ =
        pure (((bhSmDefaultWithSpqr sq, (σ, ds₂)), kst₂), []) by
      unfold rhsRunA3
      rw [rhsFusedImpl_run_a3]
      rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _ <;>
        (dsimp only [wkgHandle]; rw [hwi]; simp only [bhSmDefaultWithSpqr, rhs_sim_pure_a3, pure_bind])]
    exact .pure ⟨rfl, rfl, hRel⟩

/-! ### 4.5b `KeyInd` step and `startDR` step -/

@[local simp] private theorem stateT_lift_prob_run {S : Setup} {α : Type} (c : ProbComp α)
    (kst : KeyIndState S) :
    (liftM c : StateT (KeyIndState S) ProbComp α).run kst =
      c >>= fun a => pure (a, kst) := by
  change (StateT.lift c).run kst = _
  rw [StateT.run_lift]

private theorem stateT_lift_prob_bind_run {S : Setup} {α β : Type} (p : ProbComp α)
    (f : α → StateT (KeyIndState S) ProbComp β) (kst : KeyIndState S) :
    ((liftM p >>= f).run kst) = p >>= fun a => (f a).run kst := by
  simp only [StateT.run_bind, stateT_lift_prob_run, pure_bind, bind_assoc]

private theorem ProbRel.sampleScalar32 {β₁ β₂ : Type} {R : β₁ → β₂ → Prop}
    {f₁ : SignalPqxdh.Bytes → ProbComp β₁} {f₂ : SignalPqxdh.Bytes → ProbComp β₂}
    (hf : ∀ sk, sk.length = 32 → ProbRel R (f₁ sk) (f₂ sk)) :
    ProbRel R (SignalPqxdh.sampleScalar32 >>= f₁) (SignalPqxdh.sampleScalar32 >>= f₂) := ⟨fun k₁ k₂ hk => by
  unfold SignalPqxdh.sampleScalar32 SignalPqxdh.sampleBytes32
  simp only [bind_assoc, bind_map_left]
  congr 1
  funext w
  exact (hf (SignalPqxdh.word256ToBytes w) (by simp [SignalPqxdh.word256ToBytes])).run k₁ k₂ hk⟩

private theorem sigVerify_len64_a3 {P : SignalPqxdh.Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk msg sig : SignalPqxdh.Bytes} (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold SignalPqxdh.xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

@[local simp] private theorem liftQueryImplStateT2_run_a3 {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp))) (q : spec.Domain) (s₁ : σ₁) (s₂ : σ₂) :
    (((liftQueryImplStateT2 (n := CoinLogM) impl q).run s₁).run s₂).run =
      (((impl q).run s₁).run s₂) >>= fun x => pure (x, []) := by
  unfold liftQueryImplStateT2
  change (liftM (((impl q).run s₁).run s₂) : CoinLogM _).run = _
  rw [kgWriterT_run_liftM, map_eq_bind_pure_comp]
  rfl

section HopA3InvHelpers

variable {S : Setup} {l : Nat} {ds₂ : ModelDriverState S l} {kst₂ kst₂' : KeyIndState S}
  {bi₁ : KgModInst S l} {im₁ : ModelDriverInstanceMeta S}
  {bi₂ : ModelDriverInstance S l} {im₂ : ModelDriverInstanceMeta S} {wm : WkgInstMeta}

private theorem instRel_of_spkBundles_sigs_a3 (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm)
    (hfind : (kst₂'.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))).map
        (fun (_, e) => (e.spkSig, e.pqspkSig)) =
      (kst₂.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))).map
        (fun (_, e) => (e.spkSig, e.pqspkSig))) :
    InstRel kst₂' bi₁ im₁ bi₂ im₂ wm := by
  have hcli : ∀ kst : KeyIndState S, cliPqSigsOf kst bi₂ =
      match (kst.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val))).map
          (fun (_, e) => (e.spkSig, e.pqspkSig)) with
      | some (s1, s2) => (cliPqSig64 s1, cliPqSig64 s2)
      | none => (cliPqSig64 [], cliPqSig64 []) := fun kst => by
    unfold cliPqSigsOf
    cases kst.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val)) with
    | none => rfl
    | some _ => rfl
  exact { hI with
    hrespSpkSome := by
      have := congrArg Option.isSome hfind
      simp only [Option.isSome_map] at this
      exact this ▸ hI.hrespSpkSome
    hgs := (by rw [hcli, hcli, hfind] : cliPqSigsOf kst₂' bi₂ = cliPqSigsOf kst₂ bi₂) ▸ hI.hgs }

private theorem instRel_of_spkBundles_reveal_a3 {u : Fin S.N_id} {j : Fin S.N_recv}
    (hspk : kst₂'.spkBundles = kst₂.spkBundles.map fun (idx, e) =>
      if idx == (u.val, j.val) then (idx, { e with revealed := true }) else (idx, e))
    (hI : InstRel kst₂ bi₁ im₁ bi₂ im₂ wm) : InstRel kst₂' bi₁ im₁ bi₂ im₂ wm :=
  instRel_of_spkBundles_sigs_a3 hI (by
    rw [hspk, list_find?_map_key_upd (upd := fun e : SpkBundleEntry => { e with revealed := true })]
    cases kst₂.spkBundles.find? (fun (idx, _) => idx == (bi₂.respSlot.1.val, bi₂.respSlot.2.val)) with
    | none => rfl
    | some _ =>
        simp only [Option.map_some]
        split_ifs
        · rfl
        · rfl)

private theorem hopA3Rel_instRel_sameSpk {qStart qRem : ℕ}
    {ds₁ : KgModDriverState S l} {kst₁ : KeyIndState S} {σ : WkgState S}
    (hRel : HopA3Rel S l qStart qRem ds₁ kst₁ σ ds₂ kst₂) (hspk : kst₂'.spkBundles = kst₂.spkBundles) :
    ∀ i (hi : i < ds₂.bhInsts.length), ∃ wm, σ.insts i = some wm ∧
      InstRel kst₂' (ds₁.insts[i]'(hRel.hinsts_len.symm ▸ hi))
        (ds₁.instMeta[i]'(hRel.hmeta1_len.symm ▸ hi))
        (ds₂.bhInsts[i]'hi) (ds₂.instMeta[i]'(hRel.hmeta2_len.symm ▸ hi)) wm := fun i hi => by
  obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel i hi
  exact ⟨wm, hwm, instRel_of_spkBundles_sigs_a3 hI (by rw [hspk])⟩

private theorem list_find?_map_key_upd_prop {α β : Type} [BEq α] {l : List (α × β)}
    {k k' : α} {e : β} {upd : β → β} {P : β → Prop}
    (hf : l.find? (fun (idx, _) => idx == k') = some (k', e)) (hPe : P e) (hPu : P (upd e)) :
    ∃ e', (l.map fun (idx, x) => if idx == k then (idx, upd x) else (idx, x)).find?
      (fun (idx, _) => idx == k') = some (k', e') ∧ P e' := by
  rw [list_find?_map_key_upd, hf, Option.map_some]
  dsimp only
  split_ifs
  · exact ⟨upd e, rfl, hPu⟩
  · exact ⟨e, rfl, hPe⟩

private theorem list_mem_map_key_upd {α β : Type} [BEq α] {l : List (α × β)}
    {k : α} {upd : β → β} {P : α × β → Prop}
    (h1 : ∀ p ∈ l, P p) (h2 : ∀ idx e, (idx, e) ∈ l → P (idx, upd e)) :
    ∀ p ∈ l.map (fun (idx, x) => if idx == k then (idx, upd x) else (idx, x)), P p := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hm, rfl⟩
  dsimp only
  split_ifs
  · exact h2 idx e hm
  · exact h1 (idx, e) hm

private theorem keyIndDataInv_of_fields (hdata : KeyIndDataInv S l ds₂ kst₂)
    (hpr : kst₂'.principals = kst₂.principals) (hspk : kst₂'.spkBundles = kst₂.spkBundles)
    (hopk : kst₂'.opkEntries = kst₂.opkEntries) (hsess : kst₂'.sessions = kst₂.sessions) :
    KeyIndDataInv S l ds₂ kst₂' :=
  { hprin_wf := hpr ▸ hdata.hprin_wf, hprins_any := fun u' => hpr ▸ hdata.hprins_any u',
    hprins_nodup := hdata.hprins_nodup, hprins_mem := fun u' pk' hm => hpr ▸ hdata.hprins_mem u' pk' hm,
    hspk_wf := fun b' hb' => hpr ▸ hdata.hspk_wf b' (hspk ▸ hb'),
    hbundles_mem := fun u' j' sB pB hm => hspk ▸ hdata.hbundles_mem u' j' sB pB hm,
    hopk_wf := fun o' ho' => hdata.hopk_wf o' (hopk ▸ ho'),
    hopks_mem := fun u' j' o' pk' hm => hopk ▸ hdata.hopks_mem u' j' o' pk' hm,
    htapes_sess := fun x hx => hsess ▸ hdata.htapes_sess x hx,
    hsends_wf := fun x hx => hpr ▸ hdata.hsends_wf x hx }

private theorem keyIndDataInv_markSpkRevealed (hdata : KeyIndDataInv S l ds₂ kst₂)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    KeyIndDataInv S l ds₂
      { kst₂ with
        spkBundles := kst₂.spkBundles.map fun (idx, e) =>
          if idx == (u.val, j.val) then (idx, { e with revealed := true }) else (idx, e) } :=
  { hdata with
    hspk_wf := list_mem_map_key_upd (upd := fun e => { e with revealed := true })
      hdata.hspk_wf (fun idx e hm => hdata.hspk_wf (idx, e) hm)
    hbundles_mem := fun u' j' sB pB hm => by
      obtain ⟨e, hf, h1, h2⟩ := hdata.hbundles_mem u' j' sB pB hm
      obtain ⟨e', hfm, h1', h2'⟩ := list_find?_map_key_upd_prop
        (upd := fun x => { x with revealed := true })
        (P := fun x => x.spkPk = sB ∧ x.pqspkPk = pB) hf ⟨h1, h2⟩ ⟨h1, h2⟩
      exact ⟨e', hfm, h1', h2'⟩ }

private theorem keyIndDataInv_markOpkConsumed (hdata : KeyIndDataInv S l ds₂ kst₂) (key : ℕ × ℕ × ℕ) :
    KeyIndDataInv S l ds₂
      { kst₂ with
        opkEntries := kst₂.opkEntries.map fun (idx, e) =>
          if idx == key then (idx, { e with consumed := true }) else (idx, e) } :=
  { hdata with
    hopk_wf := list_mem_map_key_upd (upd := fun e => { e with consumed := true })
      hdata.hopk_wf (fun idx e hm => hdata.hopk_wf (idx, e) hm)
    hopks_mem := fun u' j' o' pk' hm => by
      obtain ⟨e, hf, hpk⟩ := hdata.hopks_mem u' j' o' pk' hm
      exact list_find?_map_key_upd_prop (upd := fun x => { x with consumed := true })
        (P := fun x => x.opkPk = pk') hf hpk hpk }

private theorem liftKst_markOpkConsumed {S : Setup} (kst : KeyIndState S) (key : ℕ × ℕ × ℕ) :
    ({ liftKst kst with
      opkEntries := (liftKst kst).opkEntries.map fun (idx, e) =>
        if idx == key then (idx, { e with consumed := true }) else (idx, e) } : KeyIndState S) =
    liftKst { kst with
      opkEntries := kst.opkEntries.map fun (idx, e) =>
        if idx == key then (idx, { e with consumed := true }) else (idx, e) } :=
  congrArg (fun l => { liftKst kst with opkEntries := l })
    (list_map_lift_upd (fun x : (ℕ × ℕ × ℕ) × OpkEntry => (x.1, liftOpkEntry x.2))
      (fun x => x.1 == key) (fun x => (x.1, { x.2 with consumed := true })) (fun _ => rfl) (fun _ => rfl)
      kst.opkEntries)

private theorem keyIndDataInv_updSessions (hdata : KeyIndDataInv S l ds₂ kst₂)
    (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S) (hsid : ∀ s, (f s).sid = s.sid) :
    KeyIndDataInv S l ds₂ { kst₂ with sessions := kst₂.sessions.map f } :=
  { hdata with
    htapes_sess := fun x hx => by
      dsimp only
      rw [List.any_map, ← hdata.htapes_sess x hx]
      exact congrArg (List.any kst₂.sessions) (funext fun s => by simp only [Function.comp_apply, hsid]) }

end HopA3InvHelpers

private def isDefaultKiQ {S : Setup} : KeyIndQuery S → Bool
  | .initPrin _ => false
  | .genOPK _ _ _ => false
  | .roQuery _ => false
  | _ => true

private theorem rhsRunA3_ki_default {S : Setup} {ℓ qep qStart : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (kq : KeyIndQuery S) (hd : isDefaultKiQ kq = true) :
    rhsRunA3 (qep := qep) (qStart := qStart) run₀ decT encT b (.inl (.inl (.inr kq))) σ ds₂ kst₂ =
      (((bhDrvKeyInd S ℓ P_a3 false (translateKeyIndQDown kq)).run ds₂).run kst₂) >>=
        fun ((r0, ds₂'), kst₂') =>
          pure (((translateKeyIndRUp r0,
            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) r0, ds₂')), kst₂'), []) := by
  have hw : (wkgHandle S ℓ qStart (.inl (.inl (.inr kq)))).run σ =
      query (spec := CliSpec S ℓ) (.inl (.inl (.inr (translateKeyIndQDown kq)))) >>= fun r0 =>
        pure (translateKeyIndRUp r0, stepWkgMirrorNonInit σ (translateKeyIndQDown kq) r0) := by
    cases kq with
    | initPrin _ => cases hd
    | genOPK _ _ _ => cases hd
    | roQuery _ => cases hd
    | _ =>
        unfold wkgHandle
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
  rw [rhsRunA3_of_wkg_post run₀ decT encT b σ ds₂ kst₂ _ hw]
  unfold cliRunA3
  change ((((liftQueryImplStateT2 (n := CoinLogM) (bhDrvKeyInd S ℓ P_a3 false)
    (translateKeyIndQDown kq)).run ds₂).run kst₂).run) >>= _ = _
  rw [liftQueryImplStateT2_run_a3]
  simp only [bind_assoc, pure_bind]

private def AccPost {S : Setup} {ℓ : ℕ}
    (expOpk : List ((ℕ × ℕ × ℕ) × OpkEntry))
    (ds₁ : KgModDriverState S ℓ) (kst₂ : KeyIndState S)
    (x₁ : ((KeyIndResponse × KgModDriverState S ℓ) × KeyIndState S) × List (BitVec 512))
    (x₂ : KeyIndResponse × KeyIndState S) : Prop :=
  x₁ = (((x₂.1, ds₁), liftKst x₂.2), []) ∧ translateKeyIndRUp x₂.1 = x₂.1 ∧
  ((x₂.1 = .noneResp ∧ x₂.2 = kst₂) ∨
   ((x₂.1 = .acceptFreshResp ∨ ∃ dk, x₂.1 = .drKeyResp dk) ∧
    x₂.2.principals = kst₂.principals ∧ x₂.2.spkBundles = kst₂.spkBundles ∧
    x₂.2.opkEntries = expOpk ∧ x₂.2.sessions = kst₂.sessions))

private theorem kgModAccept_probRel {S : Setup} {ℓ : ℕ} (hP : CryptoWellFormedPrimitivesδ P_a3)
    (k : Fin S.N_id) (j : Fin S.N_recv) (mode : Fin S.N_opk ⊕ Fin S.N_no_opk)
    (hdr : HandshakeHdr) (ds₁ : KgModDriverState S ℓ) (kst₂ : KeyIndState S) :
    let expOpk := match mode with
      | .inl o => kst₂.opkEntries.map fun (idx, e) =>
          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)
      | .inr _ => kst₂.opkEntries
    ProbRel (AccPost expOpk ds₁ kst₂)
      ((((match mode with
          | .inl o => kgModAcceptOpkM S P_a3 k j o hdr
          | .inr rIdx => kgModAcceptNoOpkM S P_a3 k j rIdx hdr).run ds₁).run (liftKst kst₂)).run)
      ((pqxdhKeyIndImpl false S P_a3 (match mode with
          | .inl o => .acceptOPK k j o (shiftHdrDown hdr)
          | .inr rIdx => .acceptNoOPK k j rIdx (shiftHdrDown hdr))).run kst₂) := by
  intro expOpk
  set hdr0 := shiftHdrDown hdr
  have hhdr_up : shiftHdrUp hdr0 = hdr := by
    cases hdr
    simp [hdr0, shiftHdrUp, shiftHdrDown, Option.map_map, Function.comp_def]
  have hnone : ProbRel (AccPost expOpk ds₁ kst₂)
      (pure (((.noneResp, ds₁), liftKst kst₂), [])) (pure (.noneResp, kst₂)) :=
    .pure ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hite : ∀ {c : Bool} {a₁ : KgModDrvM S ℓ KeyIndResponse} {a₂ : StateT (KeyIndState S) ProbComp KeyIndResponse},
      (c = false → ProbRel (AccPost expOpk ds₁ kst₂) ((a₁.run ds₁).run (liftKst kst₂)).run (a₂.run kst₂)) →
      ProbRel (AccPost expOpk ds₁ kst₂)
        (((if c then pure .noneResp else a₁).run ds₁).run (liftKst kst₂)).run
        ((if c then pure .noneResp else a₂).run kst₂) := by
    intro c _ _ hf
    cases c with
    | true => exact hnone
    | false => exact hf rfl
  have hhdr_chk : ∀ (opk₁ opk₂ : Bool), opk₁ = opk₂ →
      (hdr.spkId == UInt32.ofNat (j.val + 1) && hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
        opk₁ && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) =
      (hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val &&
        opk₂ && hdr0.ikAPk.length == 32 && hdr0.ekAPk.length == 32) := fun _ _ hopk => by
    rw [← u32_sub_one_eq_ofNat_iff_a3 hdr.spkId j.val, ← u32_sub_one_eq_ofNat_iff_a3 hdr.pqspkId j.val, hopk]
    rfl
  have hcm_eq : checkAndMarkKyberBaseKeySeen (liftKst kst₂).seenKyberBaseKeys k.val
      hdr.pqspkId hdr.spkId hdr.ekAPk =
      let res := checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val
        hdr0.pqspkId hdr0.spkId hdr0.ekAPk
      (res.1, res.2.map fun (k', p', s', e') => (k', p' + 1, s' + 1, e')) := by
    have hmem : ((kst₂.seenKyberBaseKeys.map fun (k', p', s', e') => (k', p' + 1, s' + 1, e')).contains
          (k.val, hdr0.pqspkId + 1, hdr0.spkId + 1, hdr0.ekAPk)) =
        kst₂.seenKyberBaseKeys.contains (k.val, hdr0.pqspkId, hdr0.spkId, hdr0.ekAPk) :=
      Bool.eq_iff_iff.mpr (by
        simp only [List.contains_iff_mem, List.mem_map, Prod.mk.injEq,
          show ∀ a b : UInt32, a + 1 = b + 1 ↔ a = b from fun a b => by
            simpa only [beq_iff_eq] using iff_of_eq (congrArg (· = true) (u32_add_one_eq_iff_a3 a b))]
        exact ⟨fun ⟨⟨_, _, _, _⟩, hm, rfl, rfl, rfl, rfl⟩ => hm, fun hm => ⟨_, hm, rfl, rfl, rfl, rfl⟩⟩)
    rw [show hdr.pqspkId = hdr0.pqspkId + 1 from congrArg HandshakeHdr.pqspkId hhdr_up.symm,
      show hdr.spkId = hdr0.spkId + 1 from congrArg HandshakeHdr.spkId hhdr_up.symm,
      show hdr.ekAPk = hdr0.ekAPk from rfl]
    unfold checkAndMarkKyberBaseKeySeen liftKst
    dsimp only
    rw [hmem]
    cases kst₂.seenKyberBaseKeys.contains (k.val, hdr0.pqspkId, hdr0.spkId, hdr0.ekAPk) with
    | false => rfl
    | true => rfl
  have hacc_eq : ∀ ikBSk ikBPk spkBSk spkBPk opk₁ opk₂ pqspkBSk pqspkBPk tr rep,
      opk₁ = opk₂.map clampScalar25519_32 →
      SignalPqxdh.Model.acceptKeys P_a3
        { ikBSk := clampScalar25519_32 ikBSk, ikBPk := ikBPk, spkBSk := clampScalar25519_32 spkBSk,
          spkBPk := spkBPk, opkBSk? := opk₁, pqspkBSk := pqspkBSk,
          pqspkBPk := pqspkBPk, trustedPeer := tr, replayOk := rep, hdr := hdr } =
      SignalPqxdh.Model.acceptKeys P_a3
        { ikBSk := ikBSk, ikBPk := ikBPk, spkBSk := spkBSk, spkBPk := spkBPk, opkBSk? := opk₂,
          pqspkBSk := pqspkBSk, pqspkBPk := pqspkBPk, trustedPeer := tr, replayOk := rep, hdr := hdr0 } := by
    intro ikBSk ikBPk spkBSk spkBPk opk₁ opk₂ pqspkBSk pqspkBPk tr rep hopk
    subst hopk
    rw [← hhdr_up]
    unfold SignalPqxdh.Model.acceptKeys
    dsimp only [shiftHdrUp]
    rw [modelPrimsWithKeygen_x25519_clamp32_a3 hP, modelPrimsWithKeygen_x25519_clamp32_a3 hP,
      modelPrimsWithKeygen_x25519_clamp32_a3 hP]
    cases hdr0.opkId? with
    | none =>
        cases opk₂ with
        | none => rfl
        | some _ => rfl
    | some _ =>
        cases opk₂ with
        | none => rfl
        | some _ =>
            simp only [Option.map_some, modelPrimsWithKeygen_x25519_clamp32_a3 hP]
            rfl
  have hpost_kem : ∀ (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkOpt : Option OpkEntry)
      (ss : SignalPqxdh.Bytes) (sid : SessionId S) (kst₂_mid : KeyIndState S),
      kst₂_mid.principals = kst₂.principals → kst₂_mid.spkBundles = kst₂.spkBundles →
      kst₂_mid.opkEntries = expOpk → kst₂_mid.sessions = kst₂.sessions →
      let drKey := P_a3.hkdfDerive96 (buildSecrets
        (P_a3.x25519 bEntry.spkSk hdr0.ikAPk) (P_a3.x25519 kEntry.secIKA0 hdr0.ekAPk)
        (P_a3.x25519 bEntry.spkSk hdr0.ekAPk) (opkOpt.map fun e => P_a3.x25519 e.opkSk hdr0.ekAPk) ss)
      let rEntry0 : KeyIndRespEntry S :=
        { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkOpt.map OpkEntry.opkPk,
          pqspkPk := bEntry.pqspkPk, hdr := hdr0,
          senderHonest := (findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk).isSome,
          drKeyReal := drKey, drKeyRand := drKey }
      ProbRel (AccPost expOpk ds₁ kst₂)
        (((recordKeyIndResp S P_a3 (liftRespEntry rEntry0)).run (liftKst kst₂_mid)) >>= fun (_, k1) =>
          (((match (findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk).map
              fun x => (x.1, liftPrinEntry x.2) with
            | some _ => pure .acceptFreshResp
            | none => pure (.drKeyResp drKey) : KgModDrvM S ℓ KeyIndResponse).run ds₁).run k1).run)
        (((recordKeyIndResp S P_a3 rEntry0).run kst₂_mid) >>= fun (_, k2) =>
          (match findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk with
           | some _ => pure .acceptFreshResp
           | none => pure (.drKeyResp drKey) : StateT (KeyIndState S) ProbComp KeyIndResponse).run k2) := by
    intro kEntry bEntry opkOpt ss sid kst₂_mid hpr hspk hopk hsess drKey rEntry0
    have hrec : ProbRel (fun (_, k₁) (_, k₂) => k₁ = liftKst k₂ ∧
          k₂.principals = kst₂_mid.principals ∧ k₂.spkBundles = kst₂_mid.spkBundles ∧
          k₂.opkEntries = kst₂_mid.opkEntries ∧ k₂.sessions = kst₂_mid.sessions)
        ((recordKeyIndResp S P_a3 (liftRespEntry rEntry0)).run (liftKst kst₂_mid))
        ((recordKeyIndResp S P_a3 rEntry0).run kst₂_mid) := by
      unfold recordKeyIndResp
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      rw [show (liftKst kst₂_mid).sessions.find? (fun s => keyIndPartner P_a3 s (liftRespEntry rEntry0)) =
        (kst₂_mid.sessions.find? (fun s => keyIndPartner P_a3 s rEntry0)).map liftInitEntry from
        list_find?_map_pred _ _ _ (fun _ => rfl) _]
      cases kst₂_mid.sessions.find? (fun s => keyIndPartner P_a3 s rEntry0) with
      | some _ =>
          simp only [Option.map_some, StateT.run_set]
          exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
      | none =>
          simp only [Option.map_none, StateT.run_bind, stateT_lift_prob_run, StateT.run_set, bind_assoc, pure_bind]
          exact .sample sampleDRKey96 fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine hrec.bind fun ⟨_, k1⟩ ⟨_, k2⟩ ⟨hk, hp', hs', ho', hse'⟩ => by
      subst hk
      cases findHonestPrincipal P_a3 kst₂.principals hdr0.ikAPk with
      | some _ =>
          simp only [Option.map_some, StateT.run_pure, kgWriterT_run_pure]
          exact .pure ⟨rfl, rfl, Or.inr ⟨Or.inl rfl, hp'.trans hpr, hs'.trans hspk, ho'.trans hopk, hse'.trans hsess⟩⟩
      | none =>
          simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure]
          exact .pure ⟨rfl, rfl,
            Or.inr ⟨Or.inr ⟨drKey, rfl⟩, hp'.trans hpr, hs'.trans hspk, ho'.trans hopk, hse'.trans hsess⟩⟩
  cases mode with
  | inl o =>
      dsimp only [expOpk]
      unfold kgModAcceptOpkM pqxdhKeyIndImpl
      rw [st2_run_lift_get_bind]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      rw [hhdr_chk (hdr.opkId? == some (UInt32.ofNat (o.val + 1))) (hdr0.opkId? == some (UInt32.ofNat o.val)) (by
        cases h : hdr.opkId? with
        | none => simp [hdr0, shiftHdrDown, h]
        | some v =>
            simp only [hdr0, shiftHdrDown, h, Option.map_some]
            exact (u32_sub_one_eq_ofNat_iff_a3 v o.val).symm)]
      refine hite fun _ => ?_
      rw [show (liftKst kst₂).usedRecvOPK = kst₂.usedRecvOPK from rfl]
      refine hite fun _ => ?_
      rw [show hdr.ikAPk = hdr0.ikAPk from rfl, koskSenderOk_liftKst]
      refine hite fun _ => ?_
      rw [liftKst_find?_principals]
      cases kst₂.principals.find? (fun (idx, _) => idx == k.val) with
      | none => exact hnone
      | some kp =>
          simp only [Option.map_some, liftPrinEntry, liftKst_find?_spkBundles]
          cases kst₂.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => exact hnone
          | some bp =>
              simp only [Option.map_some, liftSpkEntry, liftKst_find?_opkEntries]
              cases kst₂.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
              | none => exact hnone
              | some op =>
                  simp only [Option.map_some, liftOpkEntry]
                  refine hite fun _ => ?_
                  rw [hcm_eq]
                  set cm := checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId hdr0.spkId hdr0.ekAPk
                  rw [hacc_eq kp.2.secIKA0 kp.2.ikAPk bp.2.spkSk bp.2.spkPk
                    (some (clampScalar25519_32 op.2.opkSk)) (some op.2.opkSk) bp.2.pqspkSk bp.2.pqspkPk true cm.1 rfl]
                  cases SignalPqxdh.Model.acceptKeys P_a3 _ with
                  | none => exact hnone
                  | some _ =>
                      rw [show P_a3.kemDecaps bp.2.pqspkSk hdr.kemCt =
                        P_a3.kemDecaps bp.2.pqspkSk hdr0.kemCt from rfl]
                      cases P_a3.kemDecaps bp.2.pqspkSk hdr0.kemCt with
                      | none => exact hnone
                      | some ss =>
                          simp only [show hdr.ekAPk = hdr0.ekAPk from rfl, modelPrimsWithKeygen_x25519_clamp32_a3 hP,
                            liftKst_roCache, evalHkdfOrRo, Bool.not_false, ↓reduceIte]
                          rw [st2_run_lift_prob_bind, pure_bind, st2_run_lift_set_bind, st2_run_lift_liftStateT_bind]
                          simp only [StateT.run_bind, stateT_lift_prob_run, StateT.run_set, pure_bind,
                            findHonestPrincipal_liftKst P_a3 kst₂ hdr0.ikAPk, Option.isSome_map,
                            ← hhdr_up]
                          exact (liftKst_markOpkConsumed
                            { kst₂ with
                              usedRecvOPK := (k.val, j.val, o.val) :: kst₂.usedRecvOPK,
                              seenKyberBaseKeys := cm.2, roCache := kst₂.roCache }
                            (k.val, j.val, o.val)) ▸
                            hpost_kem kp.2 bp.2 (some op.2) ss (.recvOPK k j o) _ rfl rfl rfl rfl
  | inr rIdx =>
      dsimp only [expOpk]
      unfold kgModAcceptNoOpkM pqxdhKeyIndImpl
      rw [st2_run_lift_get_bind]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      rw [hhdr_chk (hdr.opkId? == none) (hdr0.opkId? == none) (by
        cases h : hdr.opkId? with
        | none => simp [hdr0, shiftHdrDown, h]
        | some _ => simp [hdr0, shiftHdrDown, h])]
      refine hite fun _ => ?_
      rw [show (liftKst kst₂).usedRecvNoOPK = kst₂.usedRecvNoOPK from rfl]
      refine hite fun _ => ?_
      rw [show hdr.ikAPk = hdr0.ikAPk from rfl, koskSenderOk_liftKst]
      refine hite fun _ => ?_
      rw [liftKst_find?_principals]
      cases kst₂.principals.find? (fun (idx, _) => idx == k.val) with
      | none => exact hnone
      | some kp =>
          simp only [Option.map_some, liftPrinEntry, liftKst_find?_spkBundles]
          cases kst₂.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => exact hnone
          | some bp =>
              simp only [Option.map_some, liftSpkEntry]
              rw [hcm_eq]
              set cm := checkAndMarkKyberBaseKeySeen kst₂.seenKyberBaseKeys k.val hdr0.pqspkId hdr0.spkId hdr0.ekAPk
              rw [hacc_eq kp.2.secIKA0 kp.2.ikAPk bp.2.spkSk bp.2.spkPk none none
                bp.2.pqspkSk bp.2.pqspkPk true cm.1 rfl]
              cases SignalPqxdh.Model.acceptKeys P_a3 _ with
              | none => exact hnone
              | some _ =>
                  rw [show P_a3.kemDecaps bp.2.pqspkSk hdr.kemCt =
                    P_a3.kemDecaps bp.2.pqspkSk hdr0.kemCt from rfl]
                  cases P_a3.kemDecaps bp.2.pqspkSk hdr0.kemCt with
                  | none => exact hnone
                  | some ss =>
                      simp only [show hdr.ekAPk = hdr0.ekAPk from rfl, modelPrimsWithKeygen_x25519_clamp32_a3 hP,
                        liftKst_roCache, evalHkdfOrRo, Bool.not_false, ↓reduceIte]
                      rw [st2_run_lift_prob_bind, pure_bind, st2_run_lift_set_bind, st2_run_lift_liftStateT_bind]
                      simp only [StateT.run_bind, stateT_lift_prob_run, StateT.run_set, pure_bind,
                        findHonestPrincipal_liftKst P_a3 kst₂ hdr0.ikAPk, Option.isSome_map, ← hhdr_up]
                      exact hpost_kem kp.2 bp.2 none ss (.recvNoOPK k j rIdx)
                        { kst₂ with
                          usedRecvNoOPK := (k.val, j.val, rIdx.val) :: kst₂.usedRecvNoOPK,
                          seenKyberBaseKeys := cm.2, roCache := kst₂.roCache } rfl rfl rfl rfl

private theorem list_find?_pair_eq_of_nodup_a3 {S : Setup}
    (l : List (Fin S.N_id × SignalPqxdh.Bytes × BitVec 32)) (hnd : (l.map Prod.fst).Nodup)
    (u : Fin S.N_id) (pk : SignalPqxdh.Bytes) (r : BitVec 32) (hmem : (u, pk, r) ∈ l) :
    l.find? (fun x => x.1 == u) = some (u, pk, r) ∧
    l.find? (fun x => x.1 == u && x.2.1 == pk) = some (u, pk, r) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨u', pk', r'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with h1 | htl
      · cases h1
        simp
      · have hne : (u' == u) = false := beq_eq_false_iff_ne.mpr fun h =>
          hnd.1 (List.mem_map.mpr ⟨(u, pk, r), htl, h.symm⟩)
        simpa [List.find?_cons, hne] using ih hnd.2 htl

private theorem fitU8VecStrict_of_len_a3 {n : ℕ} {bs : SignalPqxdh.Bytes} (h : bs.length = n) :
    fitU8VecStrict n bs = some (u8Vec n bs) := fitU8VecStrict_some_iff.mpr ⟨h, rfl⟩

section KiSteps

variable {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt : Type}
  (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
  (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
  (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
  (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂)

include hRel

private theorem hopA3_ki_initPrin (hP : CryptoWellFormedPrimitivesδ P_a3) (u : Fin S.N_id) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b
      (.inl (.inl (.inr (.initPrin u)))) ds₁ kst₁ σ ds₂ kst₂ := by
  have hkst := hRel.hkst
  subst hkst
  have hlift_unif : ∀ {α : Type} (c : ProbComp α) (ds : ModelDriverState S ℓ) (kst : KeyIndState S),
      (((simulateQ (cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b)) (wkgLiftUnif (S := S) (ℓ := ℓ) c)).run ds).run kst).run =
      (c >>= fun a => pure (((a, ds), kst), [])) := by
    intro α c ds kst
    unfold wkgLiftUnif
    induction c using OracleComp.inductionOn with
    | pure a => simp [simulateQ_pure]
    | query_bind n cont ih =>
        rw [simulateQ_query_bind, rhs_sim_bind_a3]
        simp only [liftM, monadLift, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        rw [rhs_sim_query_a3, cliRunA3_unif_a3 run₀ decT encT b n ds kst]
        simp only [bind_assoc, pure_bind, List.nil_append]
        exact bind_congr fun u => by simpa [bind_pure] using ih u
  unfold HopStepRel rhsRunA3
  rw [rhsFusedImpl_run_a3]
  unfold wkgHandle
  simp only [StateT.run_bind, StateT.run_lift, rhs_sim_bind_a3, rhs_sim_query_a3, bind_assoc]
  change ProbRel _ ((((kgLazyDrvKeygenKiM S ℓ P_a3 (.initPrin u)).run ds₁).run (liftKst kst₂)).run)
    (((((liftQueryImplStateT2 (n := CoinLogM) (bhDrvKeyInd S ℓ P_a3 false)
      (.initPrin u)).run ds₂).run kst₂).run) >>= _)
  rw [liftQueryImplStateT2_run_a3]
  unfold kgLazyDrvKeygenKiM bhDrvKeyInd
  rw [st2_run_lift_get_bind, liftKst_any_principals]
  simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_get,
    StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
  by_cases hany : kst₂.principals.any (fun (idx, _) => idx == u.val) = true
  · simp only [hany, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, rhs_sim_pure_a3, pure_bind,
      List.nil_append, translateKeyIndRUp]
    exact .pure ⟨rfl, rfl, hRel⟩
  · have hany_f : kst₂.principals.any (fun (idx, _) => idx == u.val) = false := Bool.eq_false_iff.mpr hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    rw [st2_run_lift_prob_bind, stateT_lift_prob_bind_run, bind_assoc]
    refine .sampleScalar32 fun rawSk hraw_len => ?_
    rw [st2_run_lift_prob_bind]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify, StateT.run_pure,
      rhs_sim_bind_a3, hlift_unif, rhs_sim_pure_a3, pure_bind, bind_assoc, List.nil_append]
    refine .sample ($ᵗ BitVec 256) fun r256 => ?_
    simp only [kgWriterT_run_pure, modelPrimsWithKeygen_x25519Base_clamp32_a3 hP rawSk]
    set ikPk := P_a3.x25519Base rawSk
    set e₂ : PrincipalEntry :=
      { secIKA0 := rawSk, ikAPk := ikPk, secIKAsign := rawSk, ikSignPk := ikPk, corrupted := false }
    set kst₂' : KeyIndState S := { kst₂ with principals := (u.val, e₂) :: kst₂.principals }
    exact .pure ⟨rfl, rfl, { hRel with
      hkst := rfl, hprins := by simpa [kgModDrvMirror, bhDrvMirror, bhBaseMirror] using hRel.hprins
      hprins_σ := by simp [bhDrvMirror, bhBaseMirror, hRel.hprins_σ]
      hregIds := by simp [hRel.hregIds], hinstRel := hopA3Rel_instRel_sameSpk hRel rfl
      hdata := { hRel.hdata with
        hprin_wf := fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hraw_len, rfl, rfl, rfl⟩)
          (hRel.hdata.hprin_wf p)
        hprins_any := fun u' => by
          dsimp only [bhDrvMirror, bhBaseMirror, kst₂']
          simp only [List.any_cons, hRel.hdata.hprins_any u']
          rfl
        hprins_nodup := List.nodup_cons.mpr ⟨fun hmem => by
          rcases List.mem_map.mp hmem with ⟨⟨u', pk'⟩, hm, rfl⟩
          have h1 : ds₂.prins.any (fun (a, _) => a == u') = true :=
            List.any_eq_true.mpr ⟨(u', pk'), hm, beq_self_eq_true _⟩
          rw [hRel.hdata.hprins_any u', hany_f] at h1
          exact Bool.noConfusion h1, hRel.hdata.hprins_nodup⟩
        hprins_mem := fun u' pk' hm => by
          dsimp only [bhDrvMirror, bhBaseMirror, kst₂'] at hm ⊢
          rcases List.mem_cons.mp hm with h1 | htl
          · cases h1
            exact ⟨e₂, by simp, rfl⟩
          · obtain ⟨e, hf, hpk⟩ := hRel.hdata.hprins_mem u' pk' htl
            exact ⟨e, list_find?_cons_of_any_false hany_f hf, hpk⟩
        hspk_wf := fun b' hb' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, pe, hf, hv1, hv2⟩ := hRel.hdata.hspk_wf b' hb'
          exact ⟨h1, h2, h3, h4, h5, h6, pe, list_find?_cons_of_any_false hany_f hf, hv1, hv2⟩
        hsends_wf := fun x hx => by
          obtain ⟨ui, ti, h1, h2, ⟨pe, hf, hik⟩, hrest⟩ := hRel.hdata.hsends_wf x hx
          exact ⟨ui, ti, h1, h2, ⟨pe, list_find?_cons_of_any_false hany_f hf, hik⟩, hrest⟩ } }⟩

private theorem hopA3_ki_genSPK (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b
      (.inl (.inl (.inr (.genSPK u j)))) ds₁ kst₁ σ ds₂ kst₂ := by
  have hkst := hRel.hkst
  subst hkst
  have hj0 : j.val = 0 := Nat.lt_one_iff.mp (hSetup.2.1 ▸ j.isLt)
  unfold HopStepRel
  rw [rhsRunA3_ki_default run₀ decT encT b σ ds₂ kst₂ (.genSPK u j) rfl]
  change ProbRel _ ((((kgLazyDrvKeygenKiM S ℓ P_a3 (.genSPK u j)).run ds₁).run (liftKst kst₂)).run) _
  unfold kgLazyDrvKeygenKiM bhDrvKeyInd pqxdhKeyIndImpl
  rw [st2_run_lift_get_bind, show (liftKst kst₂).spkBundles.any (fun (k, _) => k == (u.val, j.val)) =
    kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) by simp [liftKst, List.any_map, Function.comp_def],
    liftKst_find?_principals]
  simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc]
  by_cases hany : kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true
  · simp only [hany, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind,
      stepWkgMirrorNonInit, translateKeyIndRUp]
    exact .pure ⟨rfl, rfl, hRel⟩
  · have hany_f : kst₂.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false := Bool.eq_false_iff.mpr hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    cases hfp : kst₂.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
        simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure, pure_bind,
          stepWkgMirrorNonInit, translateKeyIndRUp]
        exact .pure ⟨rfl, rfl, hRel⟩
    | some p =>
        rcases p with ⟨uIdx, uEntry⟩
        have hu_idx : uIdx = u.val := by simpa using List.find?_some hfp
        subst hu_idx
        have hu_wf := hRel.hdata.hprin_wf (u.val, uEntry) (List.mem_of_find?_eq_some hfp)
        have hsec_len : uEntry.secIKAsign.length = 32 := hu_wf.2.2.1 ▸ hu_wf.1
        simp only [Option.map_some, liftPrinEntry]
        rw [st2_run_lift_prob_bind, stateT_lift_prob_bind_run, bind_assoc]
        refine .sampleScalar32 fun spkSk hspk_len => ?_
        rw [st2_run_lift_prob_bind, stateT_lift_prob_bind_run, bind_assoc]
        refine .sample sampleRandom64 fun rSpk => ?_
        rw [st2_run_lift_prob_bind, stateT_lift_prob_bind_run, bind_assoc]
        simp only [sampleKemKeyGen, pure_bind, bind_assoc]
        refine .sample sampleRandom64 fun seed => ?_
        have hv := hP.kemKeyGen_valid seed
        generalize P_a3.kemKeyGen seed = pqPair at hv ⊢
        rcases pqPair with ⟨pqspkPk, pqspkSk⟩
        rw [st2_run_lift_prob_bind, stateT_lift_prob_bind_run, bind_assoc]
        refine .sample sampleRandom64 fun rLr => ?_
        rw [st2_run_lift_set_bind, st2_run_modify_bind]
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, kgWriterT_run_pure, pure_bind,
          translateKeyIndRUp, modelPrimsWithKeygen_x25519Base_clamp32_a3 hP spkSk,
          modelPrimsWithKeygen_sigSign_clamp32_a3 uEntry.secIKAsign _ rSpk hsec_len,
          modelPrimsWithKeygen_sigSign_clamp32_a3 uEntry.secIKAsign _ rLr hsec_len]
        set spkPk := P_a3.x25519Base spkSk
        set spkSig := P_a3.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
        set pqspkSig := P_a3.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rLr
        set bEntry₂ : SpkBundleEntry :=
          { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk,
            pqspkPk := pqspkPk, pqspkSig := pqspkSig }
        set bnd0 : PreKeyBundleInput :=
          { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
            opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
        rw [show ({ bnd0 with spkId := 1, pqspkId := 1 } : PreKeyBundleInput) = shiftBundleUp bnd0 by
          simp [bnd0, shiftBundleUp, hj0]]
        set kst₂' : KeyIndState S := { kst₂ with spkBundles := ((u.val, j.val), bEntry₂) :: kst₂.spkBundles }
        exact .pure ⟨rfl, rfl, { hRel with
          hkst := rfl
          hbundles := by simpa [kgModDrvMirror, bhDrvMirror, bhBaseMirror, shiftBundleUp] using hRel.hbundles
          hbundles_σ := by simpa [stepWkgMirrorNonInit, bhDrvMirror, bhBaseMirror] using hRel.hbundles_σ
          hinstRel := fun idx hidx => by
            obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
            obtain ⟨p, hf⟩ := Option.isSome_iff_exists.mp hI.hrespSpkSome
            exact ⟨wm, hwm, instRel_of_spkBundles_sigs_a3 hI (by
              dsimp only [kst₂', bhDrvMirror, bhBaseMirror]
              rw [list_find?_cons_of_any_false hany_f hf, hf])⟩
          hdata := { hRel.hdata with
            hspk_wf := fun b' hb' => (List.mem_cons.mp hb').elim (fun h => h ▸ by
              have hsig1 := hP.sig_corr uEntry.secIKAsign (encodeEC spkPk) rSpk
              have hsig2 := hP.sig_corr uEntry.secIKAsign (encodeKEM pqspkPk) rLr
              have hik_eq : uEntry.ikAPk = P_a3.x25519Base uEntry.secIKAsign := hu_wf.2.2.1 ▸ hu_wf.2.1
              exact ⟨hspk_len, rfl, hv.1, hv.2, sigVerify_len64_a3 hP hsig1, sigVerify_len64_a3 hP hsig2,
                uEntry, hfp, hik_eq.symm ▸ hsig1, hik_eq.symm ▸ hsig2⟩) (hRel.hdata.hspk_wf b')
            hbundles_mem := fun u' j' sB pB hm => by
              dsimp only [bhDrvMirror, bhBaseMirror, kst₂'] at hm ⊢
              rcases List.mem_cons.mp hm with h1 | htl
              · cases h1
                exact ⟨bEntry₂, by simp, rfl, rfl⟩
              · obtain ⟨e, hf, h1, h2⟩ := hRel.hdata.hbundles_mem u' j' sB pB htl
                exact ⟨e, list_find?_cons_of_any_false hany_f hf, h1, h2⟩ } }⟩

private theorem hopA3_ki_genOPK (hP : CryptoWellFormedPrimitivesδ P_a3)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b
      (.inl (.inl (.inr (.genOPK u j o)))) ds₁ kst₁ σ ds₂ kst₂ := by
  have hkst := hRel.hkst
  subst hkst
  have hσ_prin : σ.prins.any (fun (u', _, _) => u' == u) =
      kst₂.principals.any (fun (idx, _) => idx == u.val) := by
    rw [← hRel.hdata.hprins_any u, ← hRel.hprins_σ, List.any_map]
    rfl
  unfold HopStepRel
  change ProbRel _ ((((kgLazyDrvKeygenKiM S ℓ P_a3 (.genOPK u j o)).run ds₁).run (liftKst kst₂)).run) _
  unfold kgLazyDrvKeygenKiM
  rw [st2_run_lift_get_bind,
    show (liftKst kst₂).opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) =
      kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) by simp [liftKst, List.any_map, Function.comp_def],
    liftKst_any_principals]
  by_cases hp : (!kst₂.principals.any (fun (idx, _) => idx == u.val)) = true
  · rw [show rhsRunA3 (qep := qep) (qStart := qStart) run₀ decT encT b
        (.inl (.inl (.inr (.genOPK u j o)))) σ ds₂ kst₂ = pure (((.noneResp, (σ, ds₂)), kst₂), []) by
      unfold rhsRunA3
      rw [rhsFusedImpl_run_a3]
      simp [wkgHandle, hσ_prin, hp]]
    split_ifs
    · exact .pure ⟨rfl, rfl, hRel⟩
    · simp only [StateT.run_pure, kgWriterT_run_pure]
      exact .pure ⟨rfl, rfl, hRel⟩
  · rw [rhsRunA3_of_wkg_post (q := .inl (.inl (.inr (.genOPK u j o)))) (q' := .inl (.inl (.inr (.genOPK u j o))))
      run₀ decT encT b σ ds₂ kst₂
      (fun kr0 => (translateKeyIndRUp kr0, stepWkgMirrorNonInit σ (.genOPK u j o) kr0)) (by
        unfold wkgHandle
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hσ_prin, hp, Bool.false_eq_true, ↓reduceIte,
          StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc])]
    unfold cliRunA3
    change ProbRel _ _ (((((liftQueryImplStateT2 (n := CoinLogM) (bhDrvKeyInd S ℓ P_a3 false)
      (.genOPK u j o)).run ds₂).run kst₂).run) >>= _)
    rw [liftQueryImplStateT2_run_a3]
    unfold bhDrvKeyInd pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_modify, StateT.run_pure,
      pure_bind, bind_assoc]
    by_cases ho : kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true
    · simp only [ho, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind,
        stepWkgMirrorNonInit, translateKeyIndRUp]
      exact .pure ⟨rfl, rfl, hRel⟩
    · have ho_f : kst₂.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false :=
        Bool.eq_false_iff.mpr ho
      simp only [ho, hp, Bool.false_eq_true, ↓reduceIte]
      rw [st2_run_lift_prob_bind, stateT_lift_prob_bind_run, bind_assoc]
      refine .sampleScalar32 fun opkSk hopk_len => ?_
      rw [st2_run_lift_set_bind, st2_run_modify_bind]
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, kgWriterT_run_pure, pure_bind,
        translateKeyIndRUp, modelPrimsWithKeygen_x25519Base_clamp32_a3 hP opkSk]
      set oEntry₂ : OpkEntry := { opkSk := opkSk, opkPk := P_a3.x25519Base opkSk, consumed := false }
      set kst₂' : KeyIndState S := { kst₂ with opkEntries := ((u.val, j.val, o.val), oEntry₂) :: kst₂.opkEntries }
      exact .pure ⟨rfl, rfl, { hRel with
        hkst := rfl, hopks := by simpa [kgModDrvMirror, bhDrvMirror, bhBaseMirror] using hRel.hopks
        hopks_σ := by simpa [stepWkgMirrorNonInit, bhDrvMirror, bhBaseMirror] using hRel.hopks_σ
        hinstRel := hopA3Rel_instRel_sameSpk hRel rfl
        hdata := { hRel.hdata with
          hopk_wf := fun o' ho' => (List.mem_cons.mp ho').elim (fun h => h ▸ ⟨hopk_len, rfl⟩)
            (hRel.hdata.hopk_wf o')
          hopks_mem := fun u' j' o' pk' hm => by
            dsimp only [bhDrvMirror, bhBaseMirror, kst₂'] at hm ⊢
            rcases List.mem_cons.mp hm with h1 | htl
            · cases h1
              exact ⟨oEntry₂, by simp, rfl⟩
            · obtain ⟨e, hf, hpk⟩ := hRel.hdata.hopks_mem u' j' o' pk' htl
              exact ⟨e, list_find?_cons_of_any_false ho_f hf, hpk⟩ } }⟩

private theorem hopA3_ki_initiate_core (hP : CryptoWellFormedPrimitivesδ P_a3)
    (u : Fin S.N_id) (mode : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk) (bnd : PreKeyBundleInput) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b
      (.inl (.inl (.inr (mode.elim (.initiateOPK u · bnd) (.initiateNoOPK u · bnd))))) ds₁ kst₁ σ ds₂ kst₂ := by
  have hkst := hRel.hkst
  subst hkst
  set sid : SessionId S := mode.elim (.sendOPK u) (.sendNoOPK u)
  set kq : KeyIndQuery S := mode.elim (.initiateOPK u · bnd) (.initiateNoOPK u · bnd)
  set bnd0 := shiftBundleDown bnd
  have hbnd_up : shiftBundleUp bnd0 = bnd := by
    cases bnd
    simp [bnd0, shiftBundleUp, shiftBundleDown, Option.map_map, Function.comp_def]
  have hik_ok : bhDrvInitiateIkOk P_a3 ds₁.toModelDriverBase bnd =
      bhDrvInitiateIkOk P_a3 ds₂.toModelDriverBase bnd0 := by
    unfold bhDrvInitiateIkOk
    rw [hRel.hprins]
    rfl
  let g₁ := (if mode.isLeft then bnd.opkB?.isNone else bnd.opkB?.isSome) ||
    !bhDrvInitiateIkOk P_a3 ds₁.toModelDriverBase bnd
  let g₂ := (if mode.isLeft then bnd0.opkB?.isNone else bnd0.opkB?.isSome) ||
    !bhDrvInitiateIkOk P_a3 ds₂.toModelDriverBase bnd0
  have hkq_props : bhDrvSessionInitPrin? sid = some u ∧ isDefaultKiQ kq = true ∧ g₁ = g₂ ∧
      (∀ (ds₁' : KgModDriverState S ℓ) (ds₂' : ModelDriverState S ℓ) (r : KeyIndResponse),
        (r = .noneResp ∨ ∃ dk h, r = .initUnfreshResp dk h) →
        kgModDrvMirror ds₁' kq (translateKeyIndRUp r) = ds₁' ∧
        bhDrvMirror ds₂' (translateKeyIndQDown kq) r = ds₂' ∧
        stepWkgMirrorNonInit σ (translateKeyIndQDown kq) r = σ) ∧
      (∀ (ds₁' : KgModDriverState S ℓ) (ds₂' : ModelDriverState S ℓ) (hdr0 : HandshakeHdr),
        kgModDrvMirror ds₁' kq (.hdrResp (shiftHdrUp hdr0)) =
          { ds₁' with toModelDriverBase :=
            { ds₁'.toModelDriverBase with sends := (sid, bnd, shiftHdrUp hdr0) :: ds₁'.sends } } ∧
        bhDrvMirror ds₂' (translateKeyIndQDown kq) (.hdrResp hdr0) =
          { ds₂' with toModelDriverBase :=
            { ds₂'.toModelDriverBase with sends := (sid, bnd0, hdr0) :: ds₂'.sends } } ∧
        stepWkgMirrorNonInit σ (translateKeyIndQDown kq) (.hdrResp hdr0) =
          { σ with sends := (sid, bnd0, hdr0) :: σ.sends }) ∧
      ((((kgLazyDrvKeygenKiM S ℓ P_a3 kq).run ds₁).run (liftKst kst₂)).run) =
        ((((if g₁ then pure .noneResp
            else do
              let r ← kgModInitiateM S P_a3 sid u bnd
              modify (fun ds => kgModDrvMirror ds kq r)
              return r : KgModDrvM S ℓ KeyIndResponse).run ds₁).run (liftKst kst₂)).run) ∧
      (((bhDrvKeyInd S ℓ P_a3 false (translateKeyIndQDown kq)).run ds₂).run kst₂) =
        (((if g₂ then pure .noneResp
            else do
              let r ← bhRunInitiate S P_a3 sid u bnd0 false
              modify (fun ds => bhDrvMirror ds (translateKeyIndQDown kq) r)
              return r : BHDrvM S ℓ KeyIndResponse).run ds₂).run kst₂) := by
    cases mode with
    | inl _ =>
        exact ⟨rfl, rfl, by simp [g₁, g₂, hik_ok, bnd0, shiftBundleDown],
          fun _ _ _ hr => hr.elim (· ▸ ⟨rfl, rfl, rfl⟩) (fun ⟨_, _, h⟩ => h ▸ ⟨rfl, rfl, rfl⟩),
          fun _ _ _ => ⟨rfl, rfl, rfl⟩,
          by simp [kq, sid, g₁, kgLazyDrvKeygenKiM],
          by simp [kq, sid, bnd0, g₂, translateKeyIndQDown, bhDrvKeyInd]⟩
    | inr _ =>
        exact ⟨rfl, rfl, by simp [g₁, g₂, hik_ok, bnd0, shiftBundleDown],
          fun _ _ _ hr => hr.elim (· ▸ ⟨rfl, rfl, rfl⟩) (fun ⟨_, _, h⟩ => h ▸ ⟨rfl, rfl, rfl⟩),
          fun _ _ _ => ⟨rfl, rfl, rfl⟩,
          by simp [kq, sid, g₁, kgLazyDrvKeygenKiM],
          by simp [kq, sid, bnd0, g₂, translateKeyIndQDown, bhDrvKeyInd]⟩
  let Post (x₁ : ((KeyIndResponse × KgModDriverState S ℓ) × KeyIndState S) × List (BitVec 512))
      (x₂ : (KeyIndResponse × ModelDriverState S ℓ) × KeyIndState S) : Prop :=
    StepOutRel S ℓ qStart qRem (.inl (.inl (.inr kq)))
      (((x₁.1.1.1, kgModDrvMirror x₁.1.1.2 kq x₁.1.1.1), x₁.1.2), x₁.2)
      (((translateKeyIndRUp x₂.1.1,
        (stepWkgMirrorNonInit σ (translateKeyIndQDown kq) x₂.1.1,
          bhDrvMirror x₂.1.2 (translateKeyIndQDown kq) x₂.1.1)), x₂.2), [])
  have hnone_mir := hkq_props.2.2.2.1 ds₁ ds₂ .noneResp (Or.inl rfl)
  dsimp only [translateKeyIndRUp] at hnone_mir
  unfold HopStepRel
  rw [rhsRunA3_ki_default run₀ decT encT b σ ds₂ kst₂ kq hkq_props.2.1]
  change ProbRel _ ((((kgLazyDrvKeygenKiM S ℓ P_a3 kq).run ds₁).run (liftKst kst₂)).run) _
  rw [hkq_props.2.2.2.2.2.1, hkq_props.2.2.2.2.2.2, hkq_props.2.2.1]
  by_cases hg : g₂ = true
  · simp only [hg, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact .pure ⟨rfl, rfl, by simpa [hnone_mir.2.2] using hRel⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      kgWriterT_run_bind, kgWriterT_run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind, bind_assoc,
      List.append_nil]
    refine ProbRel.bind (R := Post) ?_ (fun _ _ hp => .pure hp)
    have hnone : ProbRel Post (pure (((.noneResp, ds₁), liftKst kst₂), [])) (pure ((.noneResp, ds₂), kst₂)) :=
      .pure ⟨rfl, rfl, by simpa [translateKeyIndRUp, hnone_mir.1, hnone_mir.2.1, hnone_mir.2.2] using hRel⟩
    have hite : ∀ {c₁ c₂ : Bool} {a₁ : KgModDrvM S ℓ KeyIndResponse} {a₂ : BHDrvM S ℓ KeyIndResponse},
        c₁ = c₂ → (c₂ = false → ProbRel Post ((a₁.run ds₁).run (liftKst kst₂)).run ((a₂.run ds₂).run kst₂)) →
        ProbRel Post (((if c₁ then pure .noneResp else a₁).run ds₁).run (liftKst kst₂)).run
          (((if c₂ then pure .noneResp else a₂).run ds₂).run kst₂) := by
      intro c₁ c₂ _ _ hc hf
      subst hc
      cases c₁ with
      | false => exact hf rfl
      | true => exact hnone
    unfold kgModInitiateM bhRunInitiate
    rw [st2_run_lift_get_bind]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
    refine hite (by simp [liftKst, List.any_map, Function.comp_def, liftInitEntry]) fun hused_f => ?_
    rw [liftKst_find?_principals]
    cases hfp : kst₂.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact hnone
    | some p =>
        rcases p with ⟨uIdx, uEntry⟩
        have hu_idx : uIdx = u.val := by simpa using List.find?_some hfp
        subst hu_idx
        simp only [Option.map_some, liftPrinEntry]
        refine hite (by
            rw [show bnd.ikB = bnd0.ikB from rfl, findHonestPrincipal_liftKst P_a3 kst₂ bnd0.ikB]
            cases findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
            | none => rfl
            | some _ => rfl) fun hhon => ?_
        have hkosk_eq : koskBundleOk P_a3 (liftKst kst₂).principals (liftKst kst₂).spkBundles
            (liftKst kst₂).opkEntries (liftKst kst₂).advKeys bnd =
            koskBundleOk P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries kst₂.advKeys bnd0 := by
          rw [← hbnd_up]
          unfold koskBundleOk isGameIdKey isGameSpk isGameOpk shiftBundleUp
          rw [findHonestPrincipal_liftKst]
          simp only [Option.isSome_map, liftKst, List.any_map]
          cases bnd0.opkB? with
          | none => rfl
          | some _ => rfl
        refine hite (congrArg (!·) hkosk_eq) fun _ => ?_
        rw [st2_run_lift_prob_bind]
        simp only [StateT.run_bind, StateT.run_lift, stateT_lift_prob_run, bind_assoc, pure_bind]
        refine .sample ($ᵗ List.Vector (BitVec 8) 160) fun t_init => ?_
        have hsigPk_ikB : resolveSigPk P_a3 kst₂.principals bnd0.ikB = bnd0.ikB ∧
            resolveSigPk P_a3 (liftKst kst₂).principals bnd0.ikB = bnd0.ikB := by
          unfold resolveSigPk
          rw [findHonestPrincipal_liftKst]
          cases hfh : findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
          | none => exact ⟨rfl, rfl⟩
          | some p =>
              rcases p with ⟨idx, e⟩
              rw [hfh] at hhon
              have hpk : e.ikSignPk = bnd0.ikB :=
                (hRel.hdata.hprin_wf (idx, e) (List.mem_of_find?_eq_some hfh)).2.2.2.trans
                  (beq_iff_eq.mp (Bool.eq_true_of_not_eq_false (by simpa using hhon)))
              exact ⟨hpk, hpk⟩
        rw [show bnd.ikB = bnd0.ikB from rfl, hsigPk_ikB.1, hsigPk_ikB.2,
          show bnd.spkB = bnd0.spkB from rfl, show bnd.spkSig = bnd0.spkSig from rfl,
          show bnd.pqspkB = bnd0.pqspkB from rfl, show bnd.pqspkSig = bnd0.pqspkSig from rfl]
        refine hite rfl fun hsig_f => ?_
        have hsig_t : P_a3.sigVerify bnd0.ikB (encodeEC bnd0.spkB) bnd0.spkSig = true ∧
            P_a3.sigVerify bnd0.ikB (encodeKEM bnd0.pqspkB) bnd0.pqspkSig = true :=
          (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false (by simpa using hsig_f))
        cases hkem : P_a3.kemEncaps bnd0.pqspkB (tapeKemCoins t_init) with
          | none => exact hnone
          | some kp =>
              rcases kp with ⟨ss, kemCt⟩
              have hopk_map : ∀ {α : Type} (f : SignalPqxdh.Bytes → α),
                  bnd.opkB?.map (fun (_, pk) => f pk) = bnd0.opkB?.map (fun (_, pk) => f pk) := fun _ => by
                simp only [bnd0, shiftBundleDown, Option.map_map]
                rfl
              set hdr0 : HandshakeHdr :=
                { ikAPk := uEntry.ikAPk, ekAPk := P_a3.x25519Base (tapeEkASk t_init),
                  spkId := bnd0.spkId, opkId? := bnd0.opkB?.map Prod.fst, pqspkId := bnd0.pqspkId, kemCt := kemCt }
              have hhdr1_eq :
                  ({ ikAPk := uEntry.ikAPk, ekAPk := P_a3.x25519Base (tapeEkASk t_init),
                     spkId := bnd.spkId, opkId? := bnd.opkB?.map Prod.fst, pqspkId := bnd.pqspkId,
                     kemCt := kemCt } : HandshakeHdr) = shiftHdrUp hdr0 := by
                rw [← hbnd_up]
                simp [shiftBundleUp, shiftHdrUp, hdr0, Option.map_map, Function.comp_def]
              have hprov_eq : checkBundleProvenance P_a3 (liftKst kst₂).principals (liftKst kst₂).spkBundles
                  (liftKst kst₂).opkEntries bnd =
                  checkBundleProvenance P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries bnd0 := by
                rw [← hbnd_up]
                unfold checkBundleProvenance shiftBundleUp
                simp only [findHonestPrincipal_liftKst]
                cases findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                | none => rfl
                | some _ =>
                    simp only [Option.map_some, liftKst, List.any_map]
                    cases bnd0.opkB? with
                    | none => rfl
                    | some _ => rfl
              have hopk_snd : bnd.opkB?.map Prod.snd = bnd0.opkB?.map Prod.snd := hopk_map id
              simp only [modelPrimsWithKeygen_x25519_clamp32_a3 hP uEntry.secIKA0 bnd0.spkB,
                hopk_map (P_a3.x25519 (tapeEkASk t_init)), liftKst_roCache, evalHkdfOrRo, Bool.not_false, ↓reduceIte]
              rw [st2_run_lift_prob_bind]
              simp only [StateT.run_bind, StateT.run_lift, stateT_lift_prob_run, pure_bind, bind_assoc,
                isHonestUncorruptedPeer_liftKst P_a3 kst₂ bnd0.ikB, hprov_eq, hopk_snd, hhdr1_eq]
              set drKeyReal := P_a3.hkdfDerive96 (buildSecrets
                (P_a3.x25519 uEntry.secIKA0 bnd0.spkB) (P_a3.x25519 (tapeEkASk t_init) bnd0.ikB)
                (P_a3.x25519 (tapeEkASk t_init) bnd0.spkB)
                (bnd0.opkB?.map fun (_, opkPk) => P_a3.x25519 (tapeEkASk t_init) opkPk) ss)
              set prov := checkBundleProvenance P_a3 kst₂.principals kst₂.spkBundles kst₂.opkEntries bnd0
              set sessEntry0 : KeyIndInitiatorEntry S :=
                { sid := sid, honestPeer := isHonestUncorruptedPeer P_a3 kst₂.principals bnd0.ikB,
                  peerIkPk := bnd0.ikB, peerSpkPk := bnd0.spkB, peerOpkPk? := bnd0.opkB?.map Prod.snd,
                  peerPqspkPk := bnd0.pqspkB, spkHonest := prov.1, opkHonest := prov.2.1,
                  pqspkHonest := prov.2.2, ekASk := tapeEkASk t_init,
                  fresh := (isHonestUncorruptedPeer P_a3 kst₂.principals bnd0.ikB).isSome,
                  drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr0, tested := false }
              have hfinish : ∀ dk : DRKey,
                  let kst₂' : KeyIndState S :=
                    { kst₂ with sessions := { sessEntry0 with drKeyRand := dk } :: kst₂.sessions }
                  let ds₁_t : KgModDriverState S ℓ :=
                    { ds₁ with initTapes := (sid, u, bnd, t_init) :: ds₁.initTapes }
                  let ds₂_t : ModelDriverState S ℓ :=
                    { ds₂ with initTapes := (sid, u, bnd0, t_init) :: ds₂.initTapes }
                  ProbRel Post
                    ((((match (findHonestPrincipal P_a3 kst₂.principals bnd0.ikB).map
                        fun x => (x.1, liftPrinEntry x.2) with
                     | some _ => pure (.hdrResp (shiftHdrUp hdr0))
                     | none => pure (.initUnfreshResp drKeyReal (shiftHdrUp hdr0)) :
                        KgModDrvM S ℓ KeyIndResponse).run ds₁_t).run (liftKst kst₂')).run)
                    (((match findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                     | some _ => pure (.hdrResp hdr0)
                     | none => pure (.initUnfreshResp drKeyReal hdr0) :
                        BHDrvM S ℓ KeyIndResponse).run ds₂_t).run kst₂') := by
                intro dk kst₂' ds₁_t ds₂_t
                have hdata_t : KeyIndDataInv S ℓ ds₂_t kst₂' :=
                  { hRel.hdata with
                    htapes_sess := fun x hx => (List.mem_cons.mp hx).elim
                      (fun h => by simp [h, kst₂', sessEntry0]) (fun h => by simp [kst₂', hRel.hdata.htapes_sess x h])
                    hsends_wf := fun x hx => by
                      obtain ⟨ui, ti, htf, hrest⟩ := hRel.hdata.hsends_wf x hx
                      have hne : (sid == x.1) = false := beq_eq_false_iff_ne.mpr fun heq => by
                        have h1 := hRel.hdata.htapes_sess _ (List.mem_of_find?_eq_some htf)
                        rw [← heq, hused_f] at h1
                        cases h1
                      exact ⟨ui, ti, by simp [ds₂_t, hne, htf], hrest⟩ }
                have hRel_t : HopA3Rel S ℓ qStart qRem ds₁_t (liftKst kst₂') σ ds₂_t kst₂' :=
                  { hRel with
                    hkst := rfl, hinitTapes := by simp [ds₁_t, ds₂_t, hRel.hinitTapes, hbnd_up]
                    hinstRel := hopA3Rel_instRel_sameSpk hRel rfl, hdata := hdata_t }
                cases findHonestPrincipal P_a3 kst₂.principals bnd0.ikB with
                | some _ =>
                    simp only [Option.map_some, StateT.run_pure, kgWriterT_run_pure]
                    have hmir := hkq_props.2.2.2.2.1 ds₁_t ds₂_t hdr0
                    exact .pure ⟨rfl, rfl, by
                      rw [hmir.1, hmir.2.1, hmir.2.2]
                      exact { hRel_t with
                        hsends := by simp [ds₁_t, ds₂_t, hRel.hsends, hbnd_up],
                        hsends_σ := by simp [ds₂_t, hRel.hsends_σ]
                        hdata := { hdata_t with
                          hsends_wf := fun x hx => (List.mem_cons.mp hx).elim
                            (fun h => by
                              subst h
                              exact ⟨u, t_init, by simp [ds₂_t], hkq_props.1, ⟨uEntry, hfp, rfl⟩,
                                rfl, rfl, rfl, rfl, ⟨ss, hkem⟩, hsig_t.1, hsig_t.2⟩)
                            (hdata_t.hsends_wf x) } }⟩
                | none =>
                    simp only [Option.map_none, StateT.run_pure, kgWriterT_run_pure]
                    have hmir := hkq_props.2.2.2.1 ds₁_t ds₂_t (.initUnfreshResp drKeyReal hdr0) (Or.inr ⟨_, _, rfl⟩)
                    exact .pure ⟨rfl, rfl, by
                      dsimp only [translateKeyIndRUp] at hmir ⊢
                      rw [hmir.1, hmir.2.1, hmir.2.2]
                      exact hRel_t⟩
              have hprk : keyIndPartnerRandKey? P_a3 (liftKst kst₂).respSessions (liftInitEntry sessEntry0) =
                  keyIndPartnerRandKey? P_a3 kst₂.respSessions sessEntry0 := by
                unfold keyIndPartnerRandKey? liftKst
                dsimp only
                rw [list_find?_map_pred liftRespEntry _ (keyIndPartner P_a3 sessEntry0) (fun _ => rfl), Option.map_map]
                rfl
              conv_lhs at hprk => dsimp only [liftInitEntry, sessEntry0]
              rw [hprk]
              cases keyIndPartnerRandKey? P_a3 kst₂.respSessions sessEntry0 with
              | some dk =>
                  rw [st2_run_lift_set_bind, st2_run_modify_bind]
                  simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify,
                    findHonestPrincipal_liftKst P_a3 kst₂ bnd0.ikB, pure_bind, bind_assoc]
                  exact hfinish dk
              | none =>
                  rw [st2_run_lift_prob_bind]
                  simp only [StateT.run_bind, StateT.run_lift, stateT_lift_prob_run, bind_assoc, pure_bind]
                  refine .sample sampleDRKey96 fun dk => ?_
                  simp only [StateT.run_set, StateT.run_modify, StateT.run_pure,
                    findHonestPrincipal_liftKst P_a3 kst₂ bnd0.ikB, pure_bind]
                  exact hfinish dk

private theorem hopA3_ki_step (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (kq : KeyIndQuery S) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b (.inl (.inl (.inr kq))) ds₁ kst₁ σ ds₂ kst₂ := by
  have hkst := hRel.hkst
  subst hkst
  have hki_def : ∀ (kq' : KeyIndQuery S) (hd : isDefaultKiQ kq' = true),
      ProbRel (StepOutRel S ℓ qStart qRem (.inl (.inl (.inr kq'))))
        ((((kgLazyDrvKeygenKiM S ℓ P_a3 kq').run ds₁).run (liftKst kst₂)).run)
        ((((bhDrvKeyInd S ℓ P_a3 false (translateKeyIndQDown kq')).run ds₂).run kst₂) >>= fun ((r0, ds₂'), kst₂') =>
          pure (((translateKeyIndRUp r0,
            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq') r0, ds₂')), kst₂'), [])) →
      HopStepRel S ℓ qep qStart qRem run₀ decT encT b (.inl (.inl (.inr kq'))) ds₁ (liftKst kst₂) σ ds₂ kst₂ :=
    fun kq' hd hp => by
      unfold HopStepRel
      rw [rhsRunA3_ki_default run₀ decT encT b σ ds₂ kst₂ kq' hd]
      exact hp
  have hclose_ki : ∀ (kq' : KeyIndQuery S) (hlift : isLiftKiQ kq' = true)
      (hq_down : translateKeyIndQDown kq' = kq') (r0 : KeyIndResponse) (k2 : KeyIndState S),
      (pqxdhKeyIndImpl false S P_a3 kq').run kst₂ = pure (r0, k2) →
      HopA3Rel S ℓ qStart qRem (kgModDrvMirror ds₁ kq' (translateKeyIndRUp r0)) (liftKst k2)
        (stepWkgMirrorNonInit σ kq' r0) (bhDrvMirror ds₂ kq' r0) k2 →
      ProbRel (StepOutRel S ℓ qStart qRem (.inl (.inl (.inr kq'))))
        (((((do let r ← StateT.lift (liftStateT (pqxdhKeyIndImpl false S P_a3 kq'))
                modify (fun ds => kgModDrvMirror ds kq' r)
                return r : KgModDrvM S ℓ KeyIndResponse).run ds₁).run (liftKst kst₂)).run))
        (((((do let r ← StateT.lift (pqxdhKeyIndImpl false S P_a3 (translateKeyIndQDown kq'))
                modify (fun ds => bhDrvMirror ds (translateKeyIndQDown kq') r)
                return r : BHDrvM S ℓ KeyIndResponse).run ds₂).run kst₂) >>= fun ((r0, ds₂'), kst₂') =>
          pure (((translateKeyIndRUp r0,
            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq') r0, ds₂')), kst₂'), []))) := by
    intro kq' hlift hq_down r0 k2 hrun hRel'
    rw [st2_run_lift_liftStateT_bind, pqxdhKeyIndImpl_liftKst P_a3 kq' kst₂ hlift, hq_down]
    simp only [StateT.run_bind, StateT.run_lift, hrun, map_pure, StateT.run_modify, StateT.run_pure,
      kgWriterT_run_pure, pure_bind, bind_assoc]
    exact .pure ⟨rfl, rfl, hRel'⟩
  have hRel_kst : ∀ {kst₂' : KeyIndState S}, kst₂'.principals = kst₂.principals →
      kst₂'.spkBundles = kst₂.spkBundles → kst₂'.opkEntries = kst₂.opkEntries →
      kst₂'.sessions = kst₂.sessions → HopA3Rel S ℓ qStart qRem ds₁ (liftKst kst₂') σ ds₂ kst₂' :=
    fun hpr hspk hopk hsess =>
      { hRel with
        hkst := rfl, hinstRel := hopA3Rel_instRel_sameSpk hRel hspk
        hdata := keyIndDataInv_of_fields hRel.hdata hpr hspk hopk hsess }
  have haccept_ki : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (mode : Fin S.N_opk ⊕ Fin S.N_no_opk)
      (hdr : HandshakeHdr) (g₁ g₂ : Bool), g₁ = g₂ →
      let kq' := match mode with
        | .inl o => .acceptOPK k j o hdr
        | .inr rIdx => .acceptNoOPK k j rIdx hdr
      ProbRel (StepOutRel S ℓ qStart qRem (.inl (.inl (.inr kq'))))
        ((((if g₁ then pure .noneResp else do
              let r ← (match mode with
                | .inl o => kgModAcceptOpkM S P_a3 k j o hdr
                | .inr rIdx => kgModAcceptNoOpkM S P_a3 k j rIdx hdr)
              modify (fun ds => kgModDrvMirror ds kq' r)
              return r : KgModDrvM S ℓ KeyIndResponse).run ds₁).run (liftKst kst₂)).run)
        ((((if g₂ then pure .noneResp else do
              let r ← StateT.lift (pqxdhKeyIndImpl false S P_a3 (match mode with
                | .inl o => .acceptOPK k j o (shiftHdrDown hdr)
                | .inr rIdx => .acceptNoOPK k j rIdx (shiftHdrDown hdr)))
              modify (fun ds => bhDrvMirror ds (translateKeyIndQDown kq') r)
              return r : BHDrvM S ℓ KeyIndResponse).run ds₂).run kst₂) >>= fun ((r0, ds₂'), kst₂') =>
          pure (((translateKeyIndRUp r0,
            (stepWkgMirrorNonInit σ (translateKeyIndQDown kq') r0, ds₂')), kst₂'), [])) := by
    intro k j mode hdr g₁ g₂ hg kq'
    rw [hg]
    split_ifs
    · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, translateKeyIndRUp]
      cases mode with
      | inl _ => exact .pure ⟨rfl, rfl, hRel⟩
      | inr _ => exact .pure ⟨rfl, rfl, hRel⟩
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, kgWriterT_run_bind,
        kgWriterT_run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind, bind_assoc, List.append_nil]
      refine (kgModAccept_probRel hP k j mode hdr ds₁ kst₂).bind fun x₁ ⟨r0, k2⟩ ⟨hx₁, htr, hcase⟩ => ?_
      dsimp only at hx₁ htr hcase ⊢
      rw [hx₁, htr]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨hr0, hpr, hspk, hopk, hsess⟩
      · cases mode with
        | inl _ => exact .pure ⟨rfl, rfl, hRel⟩
        | inr _ => exact .pure ⟨rfl, rfl, hRel⟩
      · cases mode with
        | inl o =>
            have hm : kgModDrvMirror ds₁ (.acceptOPK k j o hdr) r0 =
                  { ds₁ with consumedOpks := (k, j, o) :: ds₁.consumedOpks } ∧
                bhDrvMirror ds₂ (.acceptOPK k j o (shiftHdrDown hdr)) r0 =
                  { ds₂ with consumedOpks := (k, j, o) :: ds₂.consumedOpks } ∧
                stepWkgMirrorNonInit σ (.acceptOPK k j o (shiftHdrDown hdr)) r0 = σ := by
              rcases hr0 with rfl | ⟨_, rfl⟩
              · exact ⟨rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl⟩
            dsimp only [kq', translateKeyIndQDown]
            rw [hm.1, hm.2.1, hm.2.2]
            exact .pure ⟨rfl, rfl, { hRel with
              hkst := rfl, hconsumedOpks := by simp [hRel.hconsumedOpks]
              hinstRel := hopA3Rel_instRel_sameSpk hRel hspk
              hdata := { keyIndDataInv_of_fields
                (keyIndDataInv_markOpkConsumed hRel.hdata (k.val, j.val, o.val)) hpr hspk hopk hsess with } }⟩
        | inr rIdx => exact .pure ⟨rfl, rfl, hRel_kst hpr hspk hopk hsess⟩
  cases kq with
  | initPrin u => exact hopA3_ki_initPrin run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP u
  | genSPK u j => exact hopA3_ki_genSPK run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hSetup hP u j
  | genOPK u j o => exact hopA3_ki_genOPK run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP u j o
  | initiateOPK u i bnd =>
      exact hopA3_ki_initiate_core run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP u (.inl i) bnd
  | initiateNoOPK u i bnd =>
      exact hopA3_ki_initiate_core run₀ decT encT b ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel hP u (.inr i) bnd
  | acceptOPK k j o hdr =>
      have hopk_prom : keygenOpkRespPromoted ds₁.instMeta k j o = bhOpkRespPromoted ds₂.instMeta k j o :=
        hopA3Rel_instMeta_any hRel fun _ _ _ im₂ _ hI => by
          rw [hI.hrespPrin, hI.hrespSpkIdx, hI.hopkId_im]
          cases hoid : im₂.instOpkId? with
          | none => simp
          | some id₂ =>
              simp only [Option.map_some]
              congr 1
              exact Bool.eq_iff_iff.mpr (by
                simp only [beq_iff_eq, u32_add_one_toNat_a3 (hI.hopkId_lt id₂ hoid)]
                omega)
      refine hki_def _ rfl ?_
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      rw [st2_run_get_bind]
      simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_get, pure_bind]
      exact haccept_ki k j (.inl o) hdr _ _ (by simp [bhDrvAcceptIkOk, hRel.hprins, hopk_prom, shiftHdrDown])
  | acceptNoOPK k j rIdx hdr =>
      refine hki_def _ rfl ?_
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      rw [st2_run_get_bind]
      simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_get, pure_bind]
      exact haccept_ki k j (.inr rIdx) hdr _ _ (by simp [bhDrvAcceptIkOk, hRel.hprins, shiftHdrDown])
  | testSession _ | revealDhSecrets =>
      refine hki_def _ rfl ?_
      simp only [kgLazyDrvKeygenKiM, bhDrvKeyInd, StateT.run_pure, kgWriterT_run_pure, pure_bind,
        stepWkgMirrorNonInit, translateKeyIndQDown, translateKeyIndRUp]
      exact .pure ⟨rfl, rfl, hRel⟩
  | roQuery secrets =>
      unfold HopStepRel
      rw [rhsRunA3_of_wkg_post run₀ decT encT b σ ds₂ kst₂ (fun r => (r, σ)) (by simp [wkgHandle])]
      change ProbRel _ ((((kgLazyDrvKeygenKiM S ℓ P_a3 (.roQuery secrets)).run ds₁).run (liftKst kst₂)).run)
        (((((liftQueryImplStateT2 (n := CoinLogM) (bhDrvKeyInd S ℓ P_a3 false)
          (.roQuery secrets)).run ds₂).run kst₂).run) >>= _)
      rw [liftQueryImplStateT2_run_a3]
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      rw [st2_run_lift_get_bind, st2_run_lift_prob_bind]
      simp only [evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_get, StateT.run_set, StateT.run_pure, kgWriterT_run_pure, stateT_lift_prob_run,
        pure_bind, bind_assoc]
      exact .pure ⟨rfl, rfl, hRel⟩
  | corruptIK u =>
      have hno : bhNoOpkRespPromoted ds₁.instMeta u = bhNoOpkRespPromoted ds₂.instMeta u :=
        hopA3Rel_instMeta_any hRel fun _ _ _ _ _ hI => by simp [hI.hrespPrin, hI.hopkId_im]
      refine hki_def _ rfl ?_
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      rw [st2_run_get_bind, hno]
      simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, stepWkgMirrorNonInit, translateKeyIndRUp]
        exact .pure ⟨rfl, rfl, hRel⟩
      · have hcl := hclose_ki (.corruptIK u) rfl rfl
        cases hfp : kst₂.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
            exact hcl .noneResp kst₂
              (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
                pure_bind, hfp]) hRel
        | some p =>
            have hfind_ik : ∀ idx e, kst₂.principals.find? (fun (i, _) => i == idx) = some (idx, e) →
                ∃ e', (kst₂.principals.map fun (i, x) =>
                  if i == u.val then (i, { x with corrupted := true }) else (i, x)).find?
                  (fun (i, _) => i == idx) = some (idx, e') ∧ e'.ikAPk = e.ikAPk := fun idx e hf =>
              list_find?_map_key_upd_prop (upd := fun x => { x with corrupted := true })
                (P := fun x => x.ikAPk = e.ikAPk) hf rfl rfl
            refine hcl (.corrResp p.2.secIKA0 p.2.secIKAsign)
              { kst₂ with principals := kst₂.principals.map fun (idx, e) =>
                  if idx == u.val then (idx, { e with corrupted := true }) else (idx, e) }
              (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_set,
                StateT.run_pure, pure_bind, hfp])
              { hRel with
                hkst := rfl
                hcorrPrins := by simpa [kgModDrvMirror, bhDrvMirror, translateKeyIndQDown, translateKeyIndRUp] using
                  hRel.hcorrPrins
                hinstRel := hopA3Rel_instRel_sameSpk hRel rfl
                hdata := { hRel.hdata with
                  hprin_wf := list_mem_map_key_upd (upd := fun e => { e with corrupted := true })
                    hRel.hdata.hprin_wf (fun idx e hm => hRel.hdata.hprin_wf (idx, e) hm)
                  hprins_any := fun u' => by
                    simpa [bhDrvMirror, bhBaseMirror, translateKeyIndQDown, List.any_map, Function.comp_def,
                      apply_ite Prod.fst] using hRel.hdata.hprins_any u'
                  hprins_mem := fun u' pk' hm =>
                    let ⟨e, hf, hpk⟩ := hRel.hdata.hprins_mem u' pk' hm
                    let ⟨e', hfm, hik⟩ := hfind_ik u'.val e hf
                    ⟨e', hfm, hik.trans hpk⟩
                  hspk_wf := fun b' hb' =>
                    let ⟨h1, h2, h3, h4, h5, h6, pe, hf, hv1, hv2⟩ := hRel.hdata.hspk_wf b' hb'
                    let ⟨e', hfm, hik⟩ := hfind_ik b'.1.1 pe hf
                    ⟨h1, h2, h3, h4, h5, h6, e', hfm, hik ▸ hv1, hik ▸ hv2⟩
                  hsends_wf := fun x hx =>
                    let ⟨ui, ti, h1, h2, ⟨pe, hf, hik⟩, hrest⟩ := hRel.hdata.hsends_wf x hx
                    let ⟨e', hfm, hik'⟩ := hfind_ik ui.val pe hf
                    ⟨ui, ti, h1, h2, ⟨e', hfm, hik.trans hik'.symm⟩, hrest⟩ } }
  | revealSpkSk u j =>
      refine hki_def _ rfl ?_
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      have hcl := hclose_ki (.revealSpkSk u j) rfl rfl
      cases hfb : kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
      | none =>
          exact hcl .noneResp kst₂
            (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
              pure_bind, hfb]) hRel
      | some p =>
          exact hcl (.spkSkResp p.2.spkSk)
            { kst₂ with spkBundles := kst₂.spkBundles.map fun (idx, e) =>
                if idx == (u.val, j.val) then (idx, { e with revealed := true }) else (idx, e) }
            (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_set,
              StateT.run_pure, pure_bind, hfb])
            { hRel with
              hkst := rfl
              hrevSpks := by simpa [kgModDrvMirror, bhDrvMirror, translateKeyIndQDown, translateKeyIndRUp] using
                hRel.hrevSpks
              hinstRel := fun idx hidx => by
                obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hidx
                exact ⟨wm, hwm, instRel_of_spkBundles_reveal_a3 rfl hI⟩
              hdata := { keyIndDataInv_markSpkRevealed hRel.hdata u j with } }
  | revealSessionKey sid =>
      refine hki_def _ rfl ?_
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      have hcl := hclose_ki (.revealSessionKey sid) rfl rfl
      cases hfs : kst₂.sessions.find? (fun e => e.sid == sid) with
      | some e =>
          by_cases ht : e.tested = true
          · exact hcl .noneResp kst₂
              (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
                pure_bind, hfs, ht, ↓reduceIte]) hRel
          · exact hcl (.drKeyResp e.drKeyReal)
              { kst₂ with sessions := kst₂.sessions.map fun s =>
                  if s.sid == sid then { s with revealed := true } else s }
              (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_set,
                StateT.run_pure, pure_bind, hfs, ht, Bool.false_eq_true, ↓reduceIte])
              { hRel with
                hkst := rfl, hinstRel := hopA3Rel_instRel_sameSpk hRel rfl
                hdata := keyIndDataInv_updSessions hRel.hdata
                  (fun s => if s.sid == sid then { s with revealed := true } else s)
                  (fun s => by simp [apply_ite KeyIndInitiatorEntry.sid]) }
      | none =>
          cases hfr : kst₂.respSessions.find? (fun e => e.sid == sid) with
          | none =>
              exact hcl .noneResp kst₂
                (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
                  pure_bind, hfs, hfr]) hRel
          | some r =>
              by_cases ht : r.tested = true
              · exact hcl .noneResp kst₂
                  (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
                    pure_bind, hfs, hfr, ht, ↓reduceIte]) hRel
              · exact hcl (.drKeyResp r.drKeyReal)
                  { kst₂ with respSessions := kst₂.respSessions.map fun s =>
                      if s.sid == sid then { s with revealed := true } else s }
                  (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_set,
                    StateT.run_pure, pure_bind, hfs, hfr, ht, Bool.false_eq_true, ↓reduceIte]) (hRel_kst rfl rfl rfl rfl)
  | registerKey sk =>
      refine hki_def _ rfl ?_
      unfold kgLazyDrvKeygenKiM bhDrvKeyInd
      have hcl := hclose_ki (.registerKey sk) rfl rfl
      cases hrk : registerAdvKey P_a3 kst₂.advKeys sk with
      | none =>
          exact hcl .noneResp kst₂
            (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
              pure_bind, hrk]) hRel
      | some adv' =>
          exact hcl (.pkResp adv'.1) { kst₂ with advKeys := adv'.2 }
            (by dsimp only [pqxdhKeyIndImpl]; simp only [StateT.run_bind, StateT.run_get, StateT.run_set,
              StateT.run_pure, pure_bind, hrk]) (hRel_kst rfl rfl rfl rfl)

end KiSteps

/-! ### 4.5b (Part 2) `startDR` step (`hopA3_start_step`) -/

private def wkgStartDRPost {S : Setup} (σ : WkgState S) (sid : SessionId S) (optIdx : Option ℕ) : WkgState S :=
  match optIdx with
  | none => σ
  | some idx => match guardPromoteWkg σ sid with
      | none => σ
      | some im => { σ with insts := fun j => if j = idx then some im else σ.insts j }

private theorem wkgHandle_startDR_run_a3 {S : Setup} {ℓ qStart : ℕ} (σ : WkgState S) (sid : SessionId S) :
    (wkgHandle S ℓ qStart (.inl (.inr (.startDR sid)))).run σ =
      query (spec := CliSpec S ℓ) (.inl (.inr (.startDR sid))) >>= fun optIdx =>
        pure (optIdx, wkgStartDRPost σ sid optIdx) := by
  unfold wkgHandle
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
  refine bind_congr fun optIdx => ?_
  cases optIdx with
  | none => simp [wkgStartDRPost]
  | some _ =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, wkgStartDRPost]
      cases guardPromoteWkg σ sid with
      | none => simp
      | some _ => simp

private theorem kgModDrvKeygenStartM_run_none_guard {S : Setup} {ℓ : ℕ}
    (b : Bool) (sid : SessionId S) (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
    (hg : kgModDrvGuard ds₁ sid = none) :
    (((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ => some b) sid).run ds₁).run kst₁).run =
      pure (((none, ds₁), kst₁), []) := by
  unfold kgModDrvKeygenStartM
  rw [st2_run_get_bind, hg]
  simp only [StateT.run_pure, kgWriterT_run_pure]

private theorem cliDrvStart_run_none_guard {S : Setup} {ℓ : ℕ}
    (run₀ : CliRun) (b : Bool) (sid : SessionId S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (hg : bhDrvGuard ds₂ sid = none) :
    ((cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ => some b) sid).run ds₂).run kst₂ =
      pure ((none, ds₂), kst₂) := by
  unfold cliDrvStart
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, StateT.run_pure]

private theorem kgModDrvKeygenStartM_run_none_test {S : Setup} {ℓ : ℕ}
    (b : Bool) (sid : SessionId S) (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
    (hdr : HandshakeHdr) (bnd : PreKeyBundleInput) (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (hg : kgModDrvGuard ds₁ sid = some (hdr, bnd, (u_resp, j_resp)))
    (ht : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₁ = pure (.noneResp, kst₁)) :
    (((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ => some b) sid).run ds₁).run kst₁).run =
      pure (((none, ds₁), kst₁), []) := by
  unfold kgModDrvKeygenStartM
  rw [st2_run_get_bind, hg, st2_run_lift_get_bind, st2_run_lift_prob_bind, ht]
  simp only [pure_bind, StateT.run_pure, kgWriterT_run_pure]

private theorem cliDrvStart_run_none_test {S : Setup} {ℓ : ℕ}
    (run₀ : CliRun) (b : Bool) (sid : SessionId S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (hdr : HandshakeHdr) (bnd : PreKeyBundleInput) (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (hg : bhDrvGuard ds₂ sid = some (hdr, bnd, (u_resp, j_resp)))
    (ht : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₂ = pure (.noneResp, kst₂)) :
    ((cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ => some b) sid).run ds₂).run kst₂ =
      pure ((none, ds₂), kst₂) := by
  unfold cliDrvStart
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, stateT_lift_prob_run, pure_bind, bind_assoc,
    hg, ht, StateT.run_pure]

private theorem list_find?_fst_eq {α β : Type} (l : List (α × β)) (p : α → Bool) :
    l.find? (fun x => p x.1) = l.find? (fun (a, _) => p a) :=
  congrArg (· l) (congrArg List.find? (funext fun ⟨_, _⟩ => rfl))

private theorem kgModDrvKeygenStartM_run_consumed {S : Setup} {ℓ : ℕ}
    (b : Bool) (sid : SessionId S) (ds₁ : KgModDriverState S ℓ) (kst₁ st1 st : KeyIndState S)
    (hdr : HandshakeHdr) (bnd : PreKeyBundleInput) (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (dk : DRKey) (spkSk : SignalPqxdh.Bytes) (u_init : Fin S.N_id) (bndT : PreKeyBundleInput) (t_init : List.Vector (BitVec 8) 160)
    (initPE respPE : PrincipalEntry) (respSpk : SpkBundleEntry) (regIdA regIdB : BitVec 32)
    (opkId : UInt32) (oe : OpkEntry)
    (hg : kgModDrvGuard ds₁ sid = some (hdr, bnd, (u_resp, j_resp)))
    (ht : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₁ = pure (.drKeyResp dk, st1))
    (hr : (pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run st1 = pure (.spkSkResp spkSk, st))
    (htape : ds₁.initTapes.find? (fun (s, _, _, _) => s == sid) = some (sid, u_init, bndT, t_init))
    (hinit : st.principals.find? (fun (idx, _) => idx == u_init.val) = some (u_init.val, initPE))
    (hresp : st.principals.find? (fun (idx, _) => idx == u_resp.val) = some (u_resp.val, respPE))
    (hspk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) = some ((u_resp.val, j_resp.val), respSpk))
    (hregA : ds₁.prinRegIds.find? (fun (u', _) => u' == u_init) = some (u_init, regIdA))
    (hregB : ds₁.prinRegIds.find? (fun (u', _) => u' == u_resp) = some (u_resp, regIdB))
    (hoid : hdr.opkId? = some opkId) (hnz : (opkId.toNat == 0) = false)
    (hopk : st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) =
      some ((u_resp.val, j_resp.val, opkId.toNat - 1), oe))
    (hcons : oe.consumed = true) :
    (((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ => some b) sid).run ds₁).run kst₁).run =
      ($ᵗ List.Vector (BitVec 8) 32) >>= fun _ => pure (((none, ds₁), kst₁), []) := by
  unfold kgModDrvKeygenStartM
  rw [st2_run_get_bind, hg, st2_run_lift_get_bind, st2_run_lift_prob_bind, ht]
  dsimp only
  rw [pure_bind, st2_run_lift_prob_bind, hr]
  rw [pure_bind, st2_run_lift_prob_bind]
  refine bind_congr fun t_dr => ?_
  rw [htape]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_init.val)), hinit]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_resp.val)), hresp]; dsimp only
  rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val))), hspk]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_init)), hregA]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_resp)), hregB]; dsimp only
  rw [hoid]; dsimp only
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val, opkId.toNat - 1))), hopk]
  simp only [hcons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_pure, kgWriterT_run_pure, pure_bind]

private theorem cliDrvStart_run_consumed {S : Setup} {ℓ : ℕ}
    (run₀ : CliRun) (b : Bool) (sid : SessionId S) (ds₂ : ModelDriverState S ℓ) (kst₂ st1 st : KeyIndState S)
    (hdr : HandshakeHdr) (bnd : PreKeyBundleInput) (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (dk : DRKey) (spkSk : SignalPqxdh.Bytes) (u_init : Fin S.N_id) (bndT : PreKeyBundleInput) (t_init : List.Vector (BitVec 8) 160)
    (initPE respPE : PrincipalEntry) (respSpk : SpkBundleEntry)
    (opkId : UInt32) (oe : OpkEntry)
    (hg : bhDrvGuard ds₂ sid = some (hdr, bnd, (u_resp, j_resp)))
    (ht : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₂ = pure (.drKeyResp dk, st1))
    (hr : (pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run st1 = pure (.spkSkResp spkSk, st))
    (htape : ds₂.initTapes.find? (fun (s, _, _, _) => s == sid) = some (sid, u_init, bndT, t_init))
    (hinit : st.principals.find? (fun (idx, _) => idx == u_init.val) = some (u_init.val, initPE))
    (hresp : st.principals.find? (fun (idx, _) => idx == u_resp.val) = some (u_resp.val, respPE))
    (hspk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) = some ((u_resp.val, j_resp.val), respSpk))
    (hoid : hdr.opkId? = some opkId)
    (hopk : st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) =
      some ((u_resp.val, j_resp.val, opkId.toNat), oe))
    (hcons : oe.consumed = true) :
    ((cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ => some b) sid).run ds₂).run kst₂ =
      ($ᵗ List.Vector (BitVec 8) 32) >>= fun _ => pure ((none, ds₂), kst₂) := by
  unfold cliDrvStart
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, stateT_lift_prob_run, pure_bind, bind_assoc,
    hg, ht, hr]
  refine bind_congr fun t_dr => ?_
  rw [htape]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_init.val)), hinit]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_resp.val)), hresp]; dsimp only
  rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val))), hspk]; dsimp only
  rw [hoid]; dsimp only
  rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val, opkId.toNat))), hopk]
  simp only [hcons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]

private theorem kgModDrvKeygenStartM_run_eval {S : Setup} {ℓ : ℕ}
    (b : Bool) (sid : SessionId S) (ds₁ : KgModDriverState S ℓ) (kst₁ st1 st st' : KeyIndState S)
    (hdr : HandshakeHdr) (bnd : PreKeyBundleInput) (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (dk : DRKey) (spkSk : SignalPqxdh.Bytes) (u_init : Fin S.N_id) (bndT : PreKeyBundleInput) (t_init : List.Vector (BitVec 8) 160)
    (initPE respPE : PrincipalEntry) (respSpk : SpkBundleEntry) (regIdA regIdB : BitVec 32)
    (opkOpt : Option (UInt32 × OpkEntry))
    (hg : kgModDrvGuard ds₁ sid = some (hdr, bnd, (u_resp, j_resp)))
    (ht : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₁ = pure (.drKeyResp dk, st1))
    (hr : (pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run st1 = pure (.spkSkResp spkSk, st))
    (htape : ds₁.initTapes.find? (fun (s, _, _, _) => s == sid) = some (sid, u_init, bndT, t_init))
    (hinit : st.principals.find? (fun (idx, _) => idx == u_init.val) = some (u_init.val, initPE))
    (hresp : st.principals.find? (fun (idx, _) => idx == u_resp.val) = some (u_resp.val, respPE))
    (hspk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) = some ((u_resp.val, j_resp.val), respSpk))
    (hregA : ds₁.prinRegIds.find? (fun (u', _) => u' == u_init) = some (u_init, regIdA))
    (hregB : ds₁.prinRegIds.find? (fun (u', _) => u' == u_resp) = some (u_resp, regIdB))
    (hopk : (hdr.opkId? = none ∧ opkOpt = none ∧ st' = st) ∨
      ∃ opkId oe, hdr.opkId? = some opkId ∧ (opkId.toNat == 0) = false ∧
        st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) =
          some ((u_resp.val, j_resp.val, opkId.toNat - 1), oe) ∧
        oe.consumed = false ∧ opkOpt = some (opkId, oe) ∧
        st' = { st with opkEntries := st.opkEntries.map fun (idx, (e : OpkEntry)) =>
          if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then (idx, { e with consumed := true }) else (idx, e) }) :
    let stA_min : PqParty :=
      { party := .A, me := ⟨u8Vec 32 initPE.secIKA0, regIdA⟩, peerId := some ⟨⟨u8Vec 32 respPE.ikAPk⟩⟩,
        session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
    let b_copy : PreKeyBundleFields :=
      { idPub := u8Vec 32 respPE.ikAPk, regId := regIdB, spkId := 1#32, spkPub := u8Vec 32 respSpk.spkPk,
        spkSig := u8Vec 64 respSpk.spkSig, kpkId := 1#32, kpkPub := u8Vec 1568 respSpk.pqspkPk,
        kpkSig := u8Vec 64 respSpk.pqspkSig,
        opk := opkOpt.map fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk) }
    let stB0 : KgModPartyState :=
      { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } },
        pq :=
          { party := .B, me := ⟨u8Vec 32 respPE.secIKA0, regIdB⟩, peerId := some ⟨⟨u8Vec 32 initPE.ikAPk⟩⟩,
            session := none, signed := [(1#32, ⟨u8Vec 32 respSpk.spkSk, u8Vec 64 respSpk.spkSig, 0#64⟩)],
            oneTime := (match (generalizing := false) opkOpt with
              | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))]
              | none => []),
            kyberOneTime := [],
            kyberLastResort := [(1#32, ⟨u8Vec 1568 respSpk.pqspkPk, u8Vec 3168 respSpk.pqspkSk,
              u8Vec 64 respSpk.pqspkSig, 0#64⟩, [])] } }
    let im0 : ModelDriverInstanceMeta S :=
      { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
    (((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ => some b) sid).run ds₁).run kst₁).run =
      ($ᵗ List.Vector (BitVec 8) 32) >>= fun t_dr =>
        match kgModInit X_a3 realPEParams stA_min b_copy (appendInitiateTape t_init t_dr) with
        | none => pure (((none, ds₁), kst₁), [])
        | some stA0 =>
            let bi : KgModInst S ℓ :=
              { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                regIdA := regIdA, regIdB := regIdB,
                gs := some ((smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ regIdA hdr stA0 stB0)).initState () b) }
            pure (((some ds₁.insts.length, { ds₁ with insts := ds₁.insts ++ [bi], instMeta := ds₁.instMeta ++ [im0] }), st'), []) := by
  intro stA_min b_copy stB0 im0
  unfold kgModDrvKeygenStartM
  rw [st2_run_get_bind, hg, st2_run_lift_get_bind, st2_run_lift_prob_bind, ht]
  dsimp only
  rw [pure_bind, st2_run_lift_prob_bind, hr]
  rw [pure_bind, st2_run_lift_prob_bind]
  refine bind_congr fun t_dr => ?_
  rw [htape]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_init.val)), hinit]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_resp.val)), hresp]; dsimp only
  rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val))), hspk]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_init)), hregA]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_resp)), hregB]; dsimp only
  rcases hopk with ⟨hoid, rfl, rfl⟩ | ⟨opkId, oe, hoid, hnz, hfind, hcons, rfl, rfl⟩
  · rw [hoid]
    simp only [pure_bind]
    cases kgModInit X_a3 realPEParams stA_min b_copy (appendInitiateTape t_init t_dr) with
    | none => simp only [StateT.run_pure, kgWriterT_run_pure]
    | some stA0 =>
        simp only [Option.map_some, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          kgWriterT_run_pure, pure_bind]; rfl
  · rw [hoid]; dsimp only
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val, opkId.toNat - 1))), hfind]
    simp only [hcons, Bool.not_false, ↓reduceIte, pure_bind]
    cases kgModInit X_a3 realPEParams stA_min b_copy (appendInitiateTape t_init t_dr) with
    | none => simp only [StateT.run_pure, kgWriterT_run_pure]
    | some stA0 =>
        simp only [Option.map_some, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          kgWriterT_run_pure, pure_bind]; rfl

private theorem cliDrvStart_run_eval {S : Setup} {ℓ : ℕ}
    (run₀ : CliRun) (b : Bool) (sid : SessionId S) (ds₂ : ModelDriverState S ℓ) (kst₂ st1 st st' : KeyIndState S)
    (hdr : HandshakeHdr) (bnd : PreKeyBundleInput) (u_resp : Fin S.N_id) (j_resp : Fin S.N_recv)
    (dk : DRKey) (spkSk : SignalPqxdh.Bytes) (u_init : Fin S.N_id) (bndT : PreKeyBundleInput) (t_init : List.Vector (BitVec 8) 160)
    (initPE respPE : PrincipalEntry) (respSpk : SpkBundleEntry)
    (opkOpt : Option (ℕ × SignalPqxdh.Bytes)) (meA meB : LocalIdentity) (keysB : ResponderPreKeySecrets)
    (bundleE : PreKeyBundleFields)
    (hg : bhDrvGuard ds₂ sid = some (hdr, bnd, (u_resp, j_resp)))
    (ht : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₂ = pure (.drKeyResp dk, st1))
    (hr : (pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run st1 = pure (.spkSkResp spkSk, st))
    (htape : ds₂.initTapes.find? (fun (s, _, _, _) => s == sid) = some (sid, u_init, bndT, t_init))
    (hinit : st.principals.find? (fun (idx, _) => idx == u_init.val) = some (u_init.val, initPE))
    (hresp : st.principals.find? (fun (idx, _) => idx == u_resp.val) = some (u_resp.val, respPE))
    (hspk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) = some ((u_resp.val, j_resp.val), respSpk))
    (hopk : (hdr.opkId? = none ∧ opkOpt = none ∧ st' = st) ∨
      ∃ opkId oe, hdr.opkId? = some opkId ∧
        st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) =
          some ((u_resp.val, j_resp.val, opkId.toNat), oe) ∧
        oe.consumed = false ∧ opkOpt = some (opkId.toNat, oe.opkSk) ∧
        st' = { st with opkEntries := st.opkEntries.map fun (idx, (e : OpkEntry)) =>
          if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true }) else (idx, e) })
    (hmeA : mkMeEStrict u_init.val initPE.secIKA0 = some meA)
    (hmeB : mkMeEStrict u_resp.val respPE.secIKA0 = some meB)
    (hkeysB : mkKeysEStrict j_resp.val respSpk opkOpt = some keysB)
    (hbundleE : mkBundleEStrict u_resp.val bnd = some bundleE) :
    let dA : PqParty :=
      { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB), session := none,
        signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
    let stB0 : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
    let im0 : ModelDriverInstanceMeta S :=
      { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
    ((cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ => some b) sid).run ds₂).run kst₂ =
      ($ᵗ List.Vector (BitVec 8) 32) >>= fun t_dr =>
        match CryptoVerification.E2E.cliPqInit run₀ realPEParams dA bundleE (appendInitiateTape t_init t_dr) with
        | none => pure ((none, ds₂), kst₂)
        | some stA0 =>
            let bi0 : ModelDriverInstance S ℓ :=
              { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                meA := meA, meB := meB, keysB := keysB, stA0 := stA0, stB0 := stB0, gs := none }
            let bi : ModelDriverInstance S ℓ :=
              { bi0 with gs := some (initState (cliPqScheme run₀ realPEParams ℓ bi0 (cliPqSigsOf st bi0) stA0 stB0).sendPart () b) }
            pure ((some ds₂.bhInsts.length, { ds₂ with bhInsts := ds₂.bhInsts ++ [bi], instMeta := ds₂.instMeta ++ [im0] }), st') := by
  intro dA stB0 im0
  unfold cliDrvStart
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, stateT_lift_prob_run, pure_bind, bind_assoc,
    hg, ht, hr]
  refine bind_congr fun t_dr => ?_
  rw [htape]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_init.val)), hinit]; dsimp only
  rw [list_find?_fst_eq (p := (· == u_resp.val)), hresp]; dsimp only
  rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val))), hspk]; dsimp only
  rcases hopk with ⟨hoid, rfl, rfl⟩ | ⟨opkId, oe, hoid, hfind, hcons, rfl, rfl⟩
  · rw [hoid]
    simp only [hmeA, hmeB, hkeysB, hbundleE]
    cases CryptoVerification.E2E.cliPqInit run₀ realPEParams dA bundleE (appendInitiateTape t_init t_dr) with
    | none => simp only [StateT.run_pure]
    | some stA0 => simp only [Option.map_some, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind]; rfl
  · rw [hoid]; dsimp only
    rw [list_find?_fst_eq (p := (· == (u_resp.val, j_resp.val, opkId.toNat))), hfind]
    simp only [hcons, Bool.not_false, ↓reduceIte, hmeA, hmeB, hkeysB, hbundleE]
    cases CryptoVerification.E2E.cliPqInit run₀ realPEParams dA bundleE (appendInitiateTape t_init t_dr) with
    | none => simp only [StateT.run_pure]
    | some stA0 => simp only [Option.map_some, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind]; rfl

private theorem bhDrvGuard_props_a3 {S : Setup} {ℓ : ℕ} (hSetup : SetupMatchesKeygen S)
    {ds₂ : ModelDriverState S ℓ} {sid : SessionId S} {hdr : HandshakeHdr} {bnd : PreKeyBundleInput}
    {u_resp : Fin S.N_id} {j_resp : Fin S.N_recv}
    (hg : bhDrvGuard ds₂ sid = some (hdr, bnd, (u_resp, j_resp))) :
    ds₂.sends.find? (fun (s, _, _) => s == sid) = some (sid, bnd, hdr) ∧
    ds₂.bundles.find? (fun ((_, j), (spkB, pqspkB)) => spkB == bnd.spkB && pqspkB == bnd.pqspkB &&
      hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val) =
      some ((u_resp, j_resp), (bnd.spkB, bnd.pqspkB)) ∧
    ds₂.prins.any (fun (u'', pk) => u'' == u_resp && pk == bnd.ikB) = true ∧
    bhBaseOpkOk ds₂.toModelDriverBase u_resp j_resp bnd = true ∧ hdr.spkId = 0 ∧ hdr.pqspkId = 0 := by
  have hj0 : j_resp.val = 0 := Nat.lt_one_iff.mp (hSetup.2.1 ▸ j_resp.isLt)
  unfold bhDrvGuard at hg
  split_ifs at hg
  cases hs : ds₂.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hs] at hg
  | some sb =>
      rcases sb with ⟨s', bnd', hdr'⟩
      simp only [hs] at hg
      split_ifs at hg
      cases hb : ds₂.bundles.find? (fun ((_, j), (spkB, pqspkB)) => spkB == bnd'.spkB && pqspkB == bnd'.pqspkB &&
          hdr'.spkId == UInt32.ofNat j.val && hdr'.pqspkId == UInt32.ofNat j.val) with
      | none => simp [hb] at hg
      | some ub =>
          rcases ub with ⟨⟨u', j'⟩, ⟨sB, pB⟩⟩
          simp only [hb] at hg
          split_ifs at hg with h3
          rcases Option.some.inj hg with ⟨rfl, rfl, rfl, rfl⟩
          obtain rfl : s' = sid := by simpa using List.find?_some hs
          have hb_pred := List.find?_some hb
          simp only [Bool.and_eq_true, beq_iff_eq] at hb_pred h3
          rcases hb_pred with ⟨⟨⟨rfl, rfl⟩, hsp0⟩, hpq0⟩
          exact ⟨rfl, hb, h3.1.1.1, h3.1.1.2, by simpa [hj0] using hsp0, by simpa [hj0] using hpq0⟩

private theorem hopA3_start_hRel_new {S : Setup} {ℓ qStart qRem : ℕ}
    {run₀ : CliRun} {b : Bool} {ds₁ : KgModDriverState S ℓ} {σ : WkgState S}
    {ds₂ : ModelDriverState S ℓ} {kst₂ st2 st2' : KeyIndState S}
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ (liftKst kst₂) σ ds₂ kst₂) (hqPos : 0 < qRem)
    {sid : SessionId S} {hdr : HandshakeHdr} {bnd : PreKeyBundleInput}
    {u_init u_resp : Fin S.N_id} {j_resp : Fin S.N_recv} (hj0 : j_resp.val = 0)
    {regIdA regIdB : BitVec 32} {t_init : List.Vector (BitVec 8) 160} {t_dr : List.Vector (BitVec 8) 32}
    {initPE0 respPE0 : PrincipalEntry} {respSpk0 : SpkBundleEntry}
    (hinit_prin : bhDrvSessionInitPrin? sid = some u_init)
    (hhdr_ik : hdr.ikAPk = initPE0.ikAPk) (hhdr_spk0 : hdr.spkId = 0) (hhdr_pq0 : hdr.pqspkId = 0)
    (hrespPE_len : respPE0.secIKA0.length = 32) (hrespSpk_len : respSpk0.spkSk.length = 32)
    (hrespSpk_sig1 : respSpk0.spkSig.length = 64) (hrespSpk_sig2 : respSpk0.pqspkSig.length = 64)
    (hst2_spk_find : st2.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) =
      some ((u_resp.val, j_resp.val), { respSpk0 with revealed := true }))
    (hst2'_spk : st2'.spkBundles = kst₂.spkBundles.map fun (idx, e) =>
      if idx == (u_resp.val, j_resp.val) then (idx, { e with revealed := true }) else (idx, e))
    (hst2'_spk_eq : st2'.spkBundles = st2.spkBundles)
    (hopk_lt_bnd : ∀ id pk, bnd.opkB? = some (id, pk) → id.toNat < 100)
    {xA₀ : RecordExtras} {gA : GhostState Bytes}
    {opkV : Option (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hopk_match : hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = opkV.map Prod.fst)
    (hopk_lt : ∀ i sk, opkV = some (i, sk) → i.toNat < 100)
    (hdata3 : KeyIndDataInv S ℓ ds₂ st2')
    (hs0 : initiateState X_a3 realPEParams .A
      ⟨u8Vec 32 initPE0.secIKA0, BitVec.ofNat 32 u_init.val⟩
      { regId := BitVec.ofNat 32 u_resp.val,
        opk := bnd.opkB?.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk),
        spkId := 0#32, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig,
        kpkId := 0#32, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig,
        idPub := u8Vec 32 bnd.ikB } (appendInitiateTape t_init t_dr) = some (xA₀, gA))
    (hA_props : InitAProps hdr bnd.ikB (BitVec.ofNat 32 u_init.val) false xA₀ gA) :
    let meA₀ : LocalIdentity := { regId := BitVec.ofNat 32 u_init.val, idPriv := u8Vec 32 initPE0.secIKA0 }
    let meB₀ : LocalIdentity := { regId := BitVec.ofNat 32 u_resp.val, idPriv := u8Vec 32 respPE0.secIKA0 }
    let keysB : ResponderPreKeySecrets :=
      { spkId := BitVec.ofNat 32 j_resp.val, spkPriv := u8Vec 32 respSpk0.spkSk, opk := opkV,
        kpkId := BitVec.ofNat 32 j_resp.val, kpkPub := u8Vec 1568 bnd.pqspkB,
        kpkSec := u8Vec 3168 respSpk0.pqspkSk }
    let stB0₂ : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
    let stA0₁ : KgModPartyState :=
      { bin := { party := .A, bytes := encodeRecordUnderExtras (fun _ => keygenExtrasA regIdA regIdB (shiftHdrUp hdr)) gA,
                 epochs := { epoch := 0, chains := [(⟨u8Vec 32 bnd.spkB⟩, 0)] } },
        pq := { party := .A, me := ⟨u8Vec 32 (clampScalar25519_32 initPE0.secIKA0), regIdA⟩,
                peerId := some ⟨⟨u8Vec 32 bnd.ikB⟩⟩, session := some (keygenExtrasA regIdA regIdB (shiftHdrUp hdr), gA),
                signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } }
    let stB0₁ : KgModPartyState :=
      { bin := stB0₂,
        pq := { party := .B, me := ⟨u8Vec 32 (clampScalar25519_32 respPE0.secIKA0), regIdB⟩,
                peerId := some ⟨⟨u8Vec 32 initPE0.ikAPk⟩⟩, session := none,
                signed := [(1#32, ⟨u8Vec 32 (clampScalar25519_32 respSpk0.spkSk), u8Vec 64 respSpk0.spkSig, 0#64⟩)],
                oneTime := match (generalizing := false) opkV with
                  | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (clampScalar sk))]
                  | none => [],
                kyberOneTime := [],
                kyberLastResort := [(1#32, ⟨u8Vec 1568 bnd.pqspkB, u8Vec 3168 respSpk0.pqspkSk,
                  u8Vec 64 respSpk0.pqspkSig, 0#64⟩, [])] } }
    let stA0₂ := binStateOfUnderExtras (fun _ => xA₀) gA
    let wm_new : WkgInstMeta :=
      { randRegIdA := regIdA, randRegIdB := regIdB, bobRemoteRegId := regIdA,
        hdr1 := shiftHdrUp hdr, origRegIdA := bhInitRegId sid, hdr0 := hdr,
        bobAcc := false, aliceAcked := false }
    let im₁_new : ModelDriverInstanceMeta S :=
      { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := (shiftBundleUp bnd).opkB?.map Prod.fst }
    let im₂_new : ModelDriverInstanceMeta S :=
      { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
    let bi₁ : KgModInst S ℓ :=
      { sid := sid, hdr := shiftHdrUp hdr, idBBytes := (shiftBundleUp bnd).ikB,
        respSlot := (u_resp, j_resp), regIdA := regIdA, regIdB := regIdB,
        gs := some ((smSchemeCoinLogged (kgModScheme X_a3 realPEParams ℓ regIdA
          (shiftHdrUp hdr) stA0₁ stB0₁)).initState () b) }
    let bi0 : ModelDriverInstance S ℓ :=
      { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
        meA := meA₀, meB := meB₀, keysB := keysB, stA0 := stA0₂, stB0 := stB0₂, gs := none }
    let bi₂ : ModelDriverInstance S ℓ :=
      { bi0 with gs := some (initState (cliPqScheme run₀ realPEParams ℓ bi0 (cliPqSigsOf st2 bi0) stA0₂ stB0₂).sendPart () b) }
    HopA3Rel S ℓ qStart (qRem - 1)
      { ds₁ with insts := ds₁.insts ++ [bi₁], instMeta := ds₁.instMeta ++ [im₁_new] }
      (liftKst st2')
      { σ with insts := fun j => if j = ds₂.bhInsts.length then some wm_new else σ.insts j }
      { ds₂ with bhInsts := ds₂.bhInsts ++ [bi₂], instMeta := ds₂.instMeta ++ [im₂_new] }
      st2' := by
  intro meA₀ meB₀ keysB stB0₂ stA0₁ stB0₁ stA0₂ wm_new im₁_new im₂_new bi₁ bi0 bi₂
  let dA : PqParty :=
    { party := .A, me := meA₀, peerId := some (bhIdKeyOf bnd.ikB), session := none,
      signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
  have hwf_A : PqxdhPartyInSpecDomain realPEParams { cliPqDirA bi₂ with session := some (xA₀, gA) } :=
    (wfPq_step_r3 (wfPq_cliPqDirA realPEParams bi₂)
      (pqStep_of_initiateState_eq_some dA rfl rfl _ (by simp [dA, PqParty.trusts, bhIdKeyOf])
        (appendInitiateTape t_init t_dr) xA₀ gA hs0).1
      (by simp [dA, lastResortUses])).1
  have hsigs_new : cliPqSigsOf st2' bi₂ = (u8Vec 64 respSpk0.spkSig, u8Vec 64 respSpk0.pqspkSig) := by
    simp [cliPqSigsOf, cliPqSig64, bi₂, bi0, hst2'_spk_eq, hst2_spk_find,
      fitU8VecStrict_of_len_a3 hrespSpk_sig1, fitU8VecStrict_of_len_a3 hrespSpk_sig2]
  have hA_init : PartyInvA bi₂ wm_new stA0₁ stA0₂ :=
    ⟨rfl, hA_props.1, by
      simp [stA0₁, stA0₂, binStateOfUnderExtras, (initiateState_aligned_and_epochs hs0).2.2.2],
      ⟨xA₀, gA, rfl, rfl, rfl, rfl, rfl, hwf_A, hA_props⟩⟩
  have hB_init : PartyInvB bi₂ (cliPqSigsOf st2' bi₂) wm_new false stB0₁ stB0₂ :=
    ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl,
      by simp [bi₂, bi0, wm_new, stB0₁, meB₀, u8Vec_clampScalar25519_32_a3 respPE0.secIKA0 hrespPE_len],
      congrArg (some ∘ bhIdKeyOf) hhdr_ik.symm, rfl,
      by simp [bi₂, bi0, stB0₁, keysB, hsigs_new, u8Vec_clampScalar25519_32_a3 respSpk0.spkSk hrespSpk_len],
      rfl, rfl, by simp [bi₂, bi0, stB0₁, keysB, hsigs_new]⟩⟩
  have hinst_new : InstRel st2' bi₁ im₁_new bi₂ im₂_new wm_new := {
    hsid := rfl, hhdr := rfl, hidB := rfl, hrespSlot := rfl, hregA := rfl, hregB := rfl,
    horigRegA := by simp [wm_new, bi₂, bi0, meA₀, bhInitRegId, hinit_prin],
    hhdr0 := rfl, hhdr1 := rfl, hrespPrin := rfl, hrespSpkIdx := rfl,
    hbobAcc_im := rfl, hikACorr := rfl,
    hopkId_im := by simp [im₁_new, im₂_new, shiftBundleUp, Option.map_map, Function.comp_def],
    hopkId_lt := fun id h => by
      obtain ⟨⟨id', pk'⟩, hbo, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hopk_lt_bnd id' pk' hbo,
    hspk0 := hhdr_spk0, hpq0 := hhdr_pq0,
    hkeysSpk0 := by simp [bi₂, bi0, keysB, hj0],
    hkeysKpk0 := by simp [bi₂, bi0, keysB, hj0],
    hopkMatch := hopk_match, hopkLt := hopk_lt,
    hrespSpkSome := by simp [bi₂, bi0, hst2'_spk_eq, hst2_spk_find],
    hgs := ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, {
      hepoch := rfl, hidx := rfl, htL := rfl, htrans := .nil, hchall := rfl,
      hcomp := rfl, hmaxAcc := rfl, hb := rfl, hwin := rfl, hleaks := rfl, hcorrs := rfl,
      hA := hA_init, hB := hB_init, hepochB0 := fun _ => rfl }⟩⟩ }
  exact { hRel with
    hkst := rfl, hinsts_len := by simp [hRel.hinsts_len],
    hmeta1_len := by simp [hRel.hmeta1_len], hmeta2_len := by simp [hRel.hmeta2_len],
    hqStart_le := by
      simp only [List.length_append, List.length_singleton]
      have := hRel.hqStart_le; omega
    hσ_none := fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      simp [show j ≠ ds₂.bhInsts.length by omega, hRel.hσ_none j (by omega)]
    hinstRel := fun idx hidx => by
      simp only [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < ds₂.bhInsts.length
      · obtain ⟨wm, hwm, hI⟩ := hRel.hinstRel idx hlt
        refine ⟨wm, by simp [show idx ≠ ds₂.bhInsts.length by omega, hwm], ?_⟩
        simp only [List.getElem_append_left (hRel.hinsts_len.symm ▸ hlt),
          List.getElem_append_left (hRel.hmeta1_len.symm ▸ hlt),
          List.getElem_append_left hlt, List.getElem_append_left (hRel.hmeta2_len.symm ▸ hlt)]
        exact instRel_of_spkBundles_reveal_a3 (kst₂ := kst₂) (u := u_resp) (j := j_resp) hst2'_spk hI
      · obtain rfl : idx = ds₂.bhInsts.length := by omega
        exact ⟨wm_new, by simp, by
          simpa [hRel.hinsts_len, hRel.hmeta1_len, hRel.hmeta2_len] using hinst_new⟩
    hdata := { hdata3 with } }

section StartStep

variable {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt : Type}
  (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
  (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
  (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
  (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂)

include hRel

private theorem hopA3_start_step (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams) (hqPos : 0 < qRem) (sid : SessionId S) :
    HopStepRel S ℓ qep qStart (qRem - 1) run₀ decT encT b (.inl (.inr (.startDR sid)))
      ds₁ kst₁ σ ds₂ kst₂ := by
  have hkst := hRel.hkst
  subst hkst
  have hRel_dec : HopA3Rel S ℓ qStart (qRem - 1) ds₁ (liftKst kst₂) σ ds₂ kst₂ :=
    { hRel with hqStart_le := Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) hRel.hqStart_le }
  unfold HopStepRel
  rw [rhsRunA3_of_wkg_post run₀ decT encT b σ ds₂ kst₂ _ (wkgHandle_startDR_run_a3 σ sid)]
  change ProbRel _
    ((((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ => some b) sid).run ds₁).run
      (liftKst kst₂)).run)
    (((((liftQueryImplStateT2 (n := CoinLogM)
      (cliDrvCtl S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ => some b))
      (.startDR sid)).run ds₂).run kst₂).run) >>= _)
  rw [liftQueryImplStateT2_run_a3]
  dsimp only [cliDrvCtl]
  rw [bind_assoc]
  have hguard_eq := kgModDrvGuard_eq_bhDrvGuard_a3 hSetup hRel sid
  cases hg : bhDrvGuard ds₂ sid with
  | none =>
      rw [kgModDrvKeygenStartM_run_none_guard b sid ds₁ (liftKst kst₂) (by rw [hguard_eq, hg]; rfl),
        cliDrvStart_run_none_guard run₀ b sid ds₂ kst₂ hg, pure_bind, pure_bind]
      exact .pure ⟨rfl, rfl, hRel_dec⟩
  | some g =>
      rcases g with ⟨hdr, bnd, ⟨u_resp, j_resp⟩⟩
      have hj0 : j_resp.val = 0 := Nat.lt_one_iff.mp (hSetup.2.1 ▸ j_resp.isLt)
      have hg1 : kgModDrvGuard ds₁ sid = some (shiftHdrUp hdr, shiftBundleUp bnd, (u_resp, j_resp)) := by
        rw [hguard_eq, hg]; rfl
      obtain ⟨hsend_find, hbund_find, hprin_resp_any, hopk_ok, hhdr_spk0, hhdr_pq0⟩ :=
        bhDrvGuard_props_a3 hSetup hg
      obtain ⟨u_init, t_init, htape_find, hinit_prin, ⟨initPE0, hinitPE_find, hhdr_ik⟩, hhdr_ek,
        hhdr_spk_eq, hhdr_pq_eq, hhdr_opk_eq, hhdr_ct, hsig0_spk, hsig0_kpk⟩ :=
        hRel.hdata.hsends_wf (sid, bnd, hdr) (List.mem_of_find?_eq_some hsend_find)
      dsimp only at htape_find hinit_prin hhdr_ik hhdr_ek hhdr_spk_eq hhdr_pq_eq hhdr_opk_eq hhdr_ct hsig0_spk hsig0_kpk
      have hprin_resp_mem : (u_resp, bnd.ikB) ∈ ds₂.prins := by simpa using hprin_resp_any
      obtain ⟨respPE0, hrespPE_find, hrespPE_ik⟩ := hRel.hdata.hprins_mem u_resp bnd.ikB hprin_resp_mem
      obtain ⟨respSpk0, hrespSpk_find, hrespSpk_pk, hrespSpk_pq⟩ :=
        hRel.hdata.hbundles_mem u_resp j_resp bnd.spkB bnd.pqspkB (List.mem_of_find?_eq_some hbund_find)
      have hσ_nd : (σ.prins.map Prod.fst).Nodup := by
        simpa [← hRel.hprins_σ, List.map_map, Function.comp_def] using hRel.hdata.hprins_nodup
      have hregId_of : ∀ {u pk r}, σ.prins.find? (fun x => x.1 == u) = some (u, pk, r) →
          ds₁.prinRegIds.find? (fun (u', _) => u' == u) = some (u, r) := fun {u _ _} hf => by
        rw [hRel.hregIds, list_find?_map_pred _ _ (fun x => x.1 == u) (fun ⟨_, _, _⟩ => rfl), hf]; rfl
      obtain ⟨⟨uA', pkA', regIdA⟩, hmemA_σ, huA_eq⟩ := List.any_eq_true.mp (by
        have h1 : kst₂.principals.any (fun (idx, _) => idx == u_init.val) = true :=
          List.any_eq_true.mpr ⟨(u_init.val, initPE0), List.mem_of_find?_eq_some hinitPE_find, beq_self_eq_true _⟩
        rwa [← hRel.hdata.hprins_any u_init, ← hRel.hprins_σ, List.any_map] at h1 :
        σ.prins.any (fun (u', _, _) => u' == u_init) = true)
      have hfindA_σ := (list_find?_pair_eq_of_nodup_a3 σ.prins hσ_nd u_init pkA' regIdA
        (beq_iff_eq.mp huA_eq ▸ hmemA_σ)).1
      obtain ⟨⟨uB', pkB', regIdB⟩, hmemB_σ, hheqB⟩ := List.mem_map.mp (hRel.hprins_σ ▸ hprin_resp_mem)
      rcases Prod.mk.inj hheqB with ⟨huB, hpkB⟩; subst uB' pkB'
      obtain ⟨hfindB_σ, hfindB_pair_σ⟩ :=
        list_find?_pair_eq_of_nodup_a3 σ.prins hσ_nd u_resp bnd.ikB regIdB hmemB_σ
      have hguard_wkg : guardPromoteWkg σ sid = some
          { randRegIdA := regIdA, randRegIdB := regIdB, bobRemoteRegId := regIdA,
            hdr1 := shiftHdrUp hdr, origRegIdA := bhInitRegId sid, hdr0 := hdr,
            bobAcc := false, aliceAcked := false } := by
        unfold guardPromoteWkg
        cases hopkB : bnd.opkB? with
        | none => simp [hRel.hsends_σ, hsend_find, hRel.hbundles_σ, hbund_find, hfindB_pair_σ, hopkB, hinit_prin, hfindA_σ]
        | some _ =>
            simp only [bhBaseOpkOk, hopkB] at hopk_ok
            simp [hRel.hsends_σ, hsend_find, hRel.hbundles_σ, hbund_find, hfindB_pair_σ, hRel.hopks_σ, hopkB, hopk_ok, hinit_prin, hfindA_σ]
      cases hsf : kst₂.sessions.find? (fun e => e.sid == sid) with
      | none =>
          obtain ⟨e, hm, he⟩ :=
            List.any_eq_true.mp (hRel.hdata.htapes_sess _ (List.mem_of_find?_eq_some htape_find))
          exact absurd (List.find?_eq_none.mp hsf e hm) (by simp [he])
      | some e =>
          by_cases htestable : (!isKeyIndSessionTestable kst₂ sid) = true
          · have ht2 : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₂ = pure (.noneResp, kst₂) := by
              simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind, htestable, ↓reduceIte, StateT.run_pure]
            have ht1 : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run (liftKst kst₂) = pure (.noneResp, liftKst kst₂) := by
              rw [pqxdhKeyIndImpl_liftKst P_a3 (.testSession sid) kst₂ rfl, ht2]; rfl
            rw [kgModDrvKeygenStartM_run_none_test b sid ds₁ (liftKst kst₂) _ _ _ _ hg1 ht1,
              cliDrvStart_run_none_test run₀ b sid ds₂ kst₂ _ _ _ _ hg ht2, pure_bind, pure_bind]
            exact .pure ⟨rfl, rfl, hRel_dec⟩
          · set st1 : KeyIndState S :=
              { kst₂ with sessions := kst₂.sessions.map fun s => if s.sid == sid then { s with tested := true } else s }
            set st2 : KeyIndState S :=
              { st1 with spkBundles := st1.spkBundles.map fun (idx, e) =>
                  if idx == (u_resp.val, j_resp.val) then (idx, { e with revealed := true }) else (idx, e) }
            have ht2 : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run kst₂ =
                pure (.drKeyResp (if kst₂.secb then e.drKeyReal else e.drKeyRand), st1) := by
              simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind, htestable, Bool.false_eq_true,
                ↓reduceIte, hsf, StateT.run_set, StateT.run_pure, st1]
            have ht1 : (pqxdhKeyIndImpl false S P_a3 (.testSession sid)).run (liftKst kst₂) =
                pure (.drKeyResp (if kst₂.secb then e.drKeyReal else e.drKeyRand), liftKst st1) := by
              rw [pqxdhKeyIndImpl_liftKst P_a3 (.testSession sid) kst₂ rfl, ht2]; rfl
            have hr2 : (pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run st1 =
                pure (.spkSkResp respSpk0.spkSk, st2) := by
              simp [pqxdhKeyIndImpl, st1, hrespSpk_find, st2]
            have hr1 : (pqxdhKeyIndImpl false S P_a3 (.revealSpkSk u_resp j_resp)).run (liftKst st1) =
                pure (.spkSkResp (clampScalar25519_32 respSpk0.spkSk), liftKst st2) := by
              rw [pqxdhKeyIndImpl_liftKst P_a3 (.revealSpkSk u_resp j_resp) st1 rfl, hr2]; rfl
            have hst2_spk_find : st2.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) =
                some ((u_resp.val, j_resp.val), { respSpk0 with revealed := true }) := by
              dsimp only [st2, st1]
              rw [list_find?_map_key_upd (upd := fun e : SpkBundleEntry => { e with revealed := true }), hrespSpk_find]; simp
            have htape1_find : ds₁.initTapes.find? (fun (s, _, _, _) => s == sid) =
                some (sid, u_init, shiftBundleUp bnd, t_init) := by
              rw [hRel.hinitTapes,
                list_find?_map_pred _ _ (fun (s, _, _, _) => s == sid) (fun ⟨_, _, _, _⟩ => rfl), htape_find]; rfl
            have hinitPE_wf := hRel.hdata.hprin_wf (u_init.val, initPE0) (List.mem_of_find?_eq_some hinitPE_find)
            have hrespPE_wf := hRel.hdata.hprin_wf (u_resp.val, respPE0) (List.mem_of_find?_eq_some hrespPE_find)
            have hrespSpk_wf := hRel.hdata.hspk_wf ((u_resp.val, j_resp.val), respSpk0) (List.mem_of_find?_eq_some hrespSpk_find)
            obtain ⟨pe_resp, hpe_find, hpe_sig1, hpe_sig2⟩ := hrespSpk_wf.2.2.2.2.2.2
            dsimp only at hpe_find hpe_sig1 hpe_sig2
            have hpe_eq : pe_resp = respPE0 := (Prod.mk.inj (Option.some.inj (hrespPE_find ▸ hpe_find))).2.symm
            subst pe_resp
            have hidB_len : bnd.ikB.length = 32 := hrespPE_ik ▸ hrespPE_wf.2.1 ▸ hP.x25519Base_len _
            have hspkB_len : bnd.spkB.length = 32 := hrespSpk_pk ▸ hrespSpk_wf.2.1 ▸ hP.x25519Base_len _
            have hpqB_len : bnd.pqspkB.length = 1568 := hrespSpk_pq ▸ hrespSpk_wf.2.2.1
            have hsig0_spk_len := sigVerify_len64_a3 hP hsig0_spk
            have hsig0_kpk_len := sigVerify_len64_a3 hP hsig0_kpk
            have hinit1 : (liftKst st2).principals.find? (fun (idx, _) => idx == u_init.val) =
                some (u_init.val, liftPrinEntry initPE0) := by
              rw [liftKst_find?_principals, show st2.principals = kst₂.principals from rfl, hinitPE_find]; rfl
            have hresp1 : (liftKst st2).principals.find? (fun (idx, _) => idx == u_resp.val) =
                some (u_resp.val, liftPrinEntry respPE0) := by
              rw [liftKst_find?_principals, show st2.principals = kst₂.principals from rfl, hrespPE_find]; rfl
            have hspk1 : (liftKst st2).spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) =
                some ((u_resp.val, j_resp.val), liftSpkEntry { respSpk0 with revealed := true }) := by
              rw [liftKst_find?_spkBundles, hst2_spk_find]; rfl
            have hopk_find : ∀ opkId0 opkPk0, bnd.opkB? = some (opkId0, opkPk0) →
                ∃ oe : OpkEntry,
                  ((opkId0 + 1).toNat == 0) = false ∧ (opkId0 + 1).toNat - 1 = opkId0.toNat ∧
                  st2.opkEntries.find? (fun x : (ℕ × ℕ × ℕ) × OpkEntry => x.1 == (u_resp.val, j_resp.val, opkId0.toNat)) =
                    some ((u_resp.val, j_resp.val, opkId0.toNat), oe) ∧
                  oe.opkPk = opkPk0 ∧ oe.opkSk.length = 32 ∧ opkPk0.length = 32 ∧ opkId0.toNat < 100 ∧
                  (opkId0 + 1).toBitVec = BitVec.ofNat 32 ((BitVec.ofNat 32 opkId0.toNat).toNat + 1) := by
              intro opkId0 opkPk0 hbo
              obtain ⟨o, hm_opk, _, honat_eq⟩ := by simpa [bhBaseOpkOk, hbo] using hopk_ok
              have ho_lt : opkId0.toNat < 100 := honat_eq ▸ lt_of_lt_of_le o.isLt hSetup.2.2
              obtain ⟨oe, hoe_find, hoe_pk⟩ := hRel.hdata.hopks_mem u_resp j_resp o _ hm_opk
              have hoe_wf := hRel.hdata.hopk_wf _ (List.mem_of_find?_eq_some hoe_find)
              have hadd1 := u32_add_one_toNat_a3 ho_lt
              exact ⟨oe, beq_eq_false_iff_ne.mpr (by omega), by omega, honat_eq ▸ hoe_find, hoe_pk, hoe_wf.1,
                hoe_pk ▸ hoe_wf.2 ▸ hP.x25519Base_len _, ho_lt, BitVec.eq_of_toNat_eq (by
                  simp only [BitVec.toNat_ofNat]; change (opkId0 + 1).toNat = _; omega)⟩
            have hdata2 := keyIndDataInv_markSpkRevealed
              (keyIndDataInv_updSessions hRel.hdata
                (fun s => if s.sid == sid then { s with tested := true } else s)
                (fun s => by simp [apply_ite KeyIndInitiatorEntry.sid])) u_resp j_resp
            have hfinish_some : ∀ (opkOpt1 : Option (UInt32 × OpkEntry)) (opkOpt2 : Option (ℕ × SignalPqxdh.Bytes))
                (opkV : Option (BitVec 32 × List.Vector (BitVec 8) 32)) (st2' : KeyIndState S),
                st2'.spkBundles = st2.spkBundles →
                hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat) = opkV.map Prod.fst →
                (∀ i sk, opkV = some (i, sk) → i.toNat < 100) →
                KeyIndDataInv S ℓ ds₂ st2' →
                opkOpt1.map (fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk)) =
                  bnd.opkB?.map (fun (id, pk) => ((id + 1).toBitVec, u8Vec 32 pk)) →
                (match opkOpt1 with
                  | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))]
                  | none => []) =
                (match opkV with
                  | some (i, sk) => [(BitVec.ofNat 32 (i.toNat + 1), some (clampScalar sk))]
                  | none => []) →
                mkKeysEStrict j_resp.val { respSpk0 with revealed := true } opkOpt2 =
                  some { spkId := BitVec.ofNat 32 j_resp.val, spkPriv := u8Vec 32 respSpk0.spkSk, opk := opkV,
                         kpkId := BitVec.ofNat 32 j_resp.val, kpkPub := u8Vec 1568 bnd.pqspkB,
                         kpkSec := u8Vec 3168 respSpk0.pqspkSk } →
                (((shiftHdrUp hdr).opkId? = none ∧ opkOpt1 = none ∧ liftKst st2' = liftKst st2) ∨
                  ∃ opkId oe, (shiftHdrUp hdr).opkId? = some opkId ∧ (opkId.toNat == 0) = false ∧
                    (liftKst st2).opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) =
                      some ((u_resp.val, j_resp.val, opkId.toNat - 1), oe) ∧
                    oe.consumed = false ∧ opkOpt1 = some (opkId, oe) ∧
                    liftKst st2' = { liftKst st2 with opkEntries := (liftKst st2).opkEntries.map fun (idx, (e : OpkEntry)) =>
                      if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then (idx, { e with consumed := true }) else (idx, e) }) →
                ((hdr.opkId? = none ∧ opkOpt2 = none ∧ st2' = st2) ∨
                  ∃ opkId oe, hdr.opkId? = some opkId ∧
                    st2.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) =
                      some ((u_resp.val, j_resp.val, opkId.toNat), oe) ∧
                    oe.consumed = false ∧ opkOpt2 = some (opkId.toNat, oe.opkSk) ∧
                    st2' = { st2 with opkEntries := st2.opkEntries.map fun (idx, (e : OpkEntry)) =>
                      if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true }) else (idx, e) }) →
                ProbRel (StepOutRel S ℓ qStart (qRem - 1) (.inl (.inr (.startDR sid))))
                  ((((kgModDrvKeygenStartM S ℓ X_a3 realPEParams P_a3 (fun _ _ _ _ _ => some b) sid).run ds₁).run (liftKst kst₂)).run)
                  ((((cliDrvStart S ℓ P_a3 run₀ realPEParams (fun _ _ _ _ _ => some b) sid).run ds₂).run kst₂) >>= fun x =>
                    pure (x, []) >>= fun y =>
                      pure (((y.1.1.1, (wkgStartDRPost σ sid y.1.1.1, y.1.1.2)), y.1.2), y.2)) := by
              intro opkOpt1 opkOpt2 opkV st2' hst2'_spk_eq hopk_match hopk_lt hdata3 hopk_bcopy hopk_ot hkeysB hopk1 hopk2
              have hmeA : mkMeEStrict u_init.val initPE0.secIKA0 =
                  some { regId := BitVec.ofNat 32 u_init.val, idPriv := u8Vec 32 initPE0.secIKA0 } := by
                simp [mkMeEStrict, fitU8VecStrict_of_len_a3 hinitPE_wf.1]
              have hmeB : mkMeEStrict u_resp.val respPE0.secIKA0 =
                  some { regId := BitVec.ofNat 32 u_resp.val, idPriv := u8Vec 32 respPE0.secIKA0 } := by
                simp [mkMeEStrict, fitU8VecStrict_of_len_a3 hrespPE_wf.1]
              let bundleE : PreKeyBundleFields := {
                regId := BitVec.ofNat 32 u_resp.val,
                opk := bnd.opkB?.map fun (id, pk) => (BitVec.ofNat 32 id.toNat, u8Vec 32 pk),
                spkId := 0#32, spkPub := u8Vec 32 bnd.spkB, spkSig := u8Vec 64 bnd.spkSig,
                kpkId := 0#32, kpkPub := u8Vec 1568 bnd.pqspkB, kpkSig := u8Vec 64 bnd.pqspkSig,
                idPub := u8Vec 32 bnd.ikB }
              have hbundleE : mkBundleEStrict u_resp.val bnd = some bundleE := by
                unfold mkBundleEStrict
                rw [fitU8VecStrict_of_len_a3 hspkB_len, fitU8VecStrict_of_len_a3 hsig0_spk_len,
                  fitU8VecStrict_of_len_a3 hpqB_len, fitU8VecStrict_of_len_a3 hsig0_kpk_len,
                  fitU8VecStrict_of_len_a3 hidB_len]
                cases hbo : bnd.opkB? with
                | none => simp [bundleE, hbo, ← hhdr_spk_eq, hhdr_spk0, ← hhdr_pq_eq, hhdr_pq0]
                | some p =>
                    obtain ⟨_, _, _, _, _, _, hpk_len, _, _⟩ := hopk_find p.1 p.2 hbo
                    dsimp only [Bind.bind, Option.bind]; rw [fitU8VecStrict_of_len_a3 hpk_len]
                    simp [bundleE, hbo, ← hhdr_spk_eq, hhdr_spk0, ← hhdr_pq_eq, hhdr_pq0]
              rw [kgModDrvKeygenStartM_run_eval b sid ds₁ (liftKst kst₂) (liftKst st1) (liftKst st2) (liftKst st2')
                    (shiftHdrUp hdr) (shiftBundleUp bnd) u_resp j_resp _ _ u_init _ t_init
                    (liftPrinEntry initPE0) (liftPrinEntry respPE0) (liftSpkEntry { respSpk0 with revealed := true })
                    regIdA regIdB opkOpt1 hg1 ht1 hr1 htape1_find hinit1 hresp1 hspk1 (hregId_of hfindA_σ) (hregId_of hfindB_σ) hopk1,
                  cliDrvStart_run_eval run₀ b sid ds₂ kst₂ st1 st2 st2' hdr bnd u_resp j_resp _ respSpk0.spkSk
                    u_init _ t_init initPE0 respPE0 { respSpk0 with revealed := true } opkOpt2 _ _ _ _
                    hg ht2 hr2 htape_find hinitPE_find hrespPE_find hst2_spk_find hopk2 hmeA hmeB hkeysB hbundleE,
                  bind_assoc]
              refine .sample ($ᵗ List.Vector (BitVec 8) 32) fun t_dr => ?_
              have hinit_eq := initiateState_keygen_equiv_a3 hP initPE0.secIKA0 hinitPE_wf.1
                regIdA (BitVec.ofNat 32 u_init.val) regIdB (BitVec.ofNat 32 u_resp.val)
                bnd.ikB bnd.spkB bnd.pqspkB hidB_len hspkB_len hpqB_len
                (u8Vec 64 respSpk0.spkSig) (u8Vec 64 respSpk0.pqspkSig)
                (u8Vec 64 bnd.spkSig) (u8Vec 64 bnd.pqspkSig)
                (by simpa [vecU8_u8Vec_of_len hrespSpk_wf.2.2.2.2.1, ← hrespPE_ik, ← hrespSpk_pk] using hpe_sig1)
                (by simpa [vecU8_u8Vec_of_len hrespSpk_wf.2.2.2.2.2.1, ← hrespPE_ik, ← hrespSpk_pq] using hpe_sig2)
                (by rwa [vecU8_u8Vec_of_len hsig0_spk_len]) (by rwa [vecU8_u8Vec_of_len hsig0_kpk_len])
                bnd.opkB? t_init t_dr hdr
                (by rw [hhdr_ik, hinitPE_wf.2.1]) hhdr_ek hhdr_spk0 hhdr_pq0 hhdr_opk_eq hhdr_ct
              have hcli_init := cliPqInit_eq_initiateState_map hSpec
                { party := .A, me := ⟨u8Vec 32 initPE0.secIKA0, BitVec.ofNat 32 u_init.val⟩,
                  peerId := some (bhIdKeyOf bnd.ikB), session := none,
                  signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
                (wfPq_cliPqDirA realPEParams
                  ({ sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                     meA := ⟨u8Vec 32 initPE0.secIKA0, BitVec.ofNat 32 u_init.val⟩,
                     meB := ⟨u8Vec 32 respPE0.secIKA0, BitVec.ofNat 32 u_resp.val⟩,
                     keysB := { spkId := BitVec.ofNat 32 j_resp.val, spkPriv := u8Vec 32 respSpk0.spkSk, opk := none,
                                kpkId := BitVec.ofNat 32 j_resp.val, kpkPub := u8Vec 1568 bnd.pqspkB,
                                kpkSec := u8Vec 3168 respSpk0.pqspkSk },
                     stA0 := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } },
                     stB0 := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }, gs := none } :
                    ModelDriverInstance S ℓ))
                rfl rfl bundleE (by simp [PqParty.trusts, bhIdKeyOf, bundleE]) (appendInitiateTape t_init t_dr)
              dsimp only [liftPrinEntry, liftSpkEntry]
              rw [hrespPE_ik, hrespSpk_pk, hrespSpk_pq, hopk_bcopy, hopk_ot, hcli_init]
              rcases hinit_eq with ⟨hn1, hn0⟩ | ⟨xA₀, gA, hs1, hs0, hA_props⟩
              · rw [show kgModInit X_a3 realPEParams _ _ (appendInitiateTape t_init t_dr) = none by
                  unfold kgModInit pqInitModel; simp only [PqParty.trusts, hn1]; rfl, hn0]
                simp only [Option.map_none, pure_bind]
                exact .pure ⟨rfl, rfl, hRel_dec⟩
              · rw [show kgModInit X_a3 realPEParams _ _ (appendInitiateTape t_init t_dr) =
                    some { bin := { party := .A, bytes := encodeRecordUnderExtras (fun _ => keygenExtrasA regIdA regIdB (shiftHdrUp hdr)) gA,
                                    epochs := { epoch := 0, chains := [(⟨u8Vec 32 bnd.spkB⟩, 0)] } },
                           pq := { party := .A, me := ⟨u8Vec 32 (clampScalar25519_32 initPE0.secIKA0), regIdA⟩,
                                   peerId := some ⟨⟨u8Vec 32 bnd.ikB⟩⟩,
                                   session := some (keygenExtrasA regIdA regIdB (shiftHdrUp hdr), gA),
                                   signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } } by
                  unfold kgModInit pqInitModel; simp only [PqParty.trusts, hs1]; rfl, hs0]
                simp only [Option.map_some, pure_bind, wkgStartDRPost, hRel.hinsts_len, hguard_wkg]
                exact .pure ⟨rfl, rfl, hopA3_start_hRel_new hRel hqPos hj0 hinit_prin hhdr_ik hhdr_spk0 hhdr_pq0
                  hrespPE_wf.1 hrespSpk_wf.1 hrespSpk_wf.2.2.2.2.1 hrespSpk_wf.2.2.2.2.2.1 hst2_spk_find
                  hst2'_spk_eq hst2'_spk_eq (fun id pk hbo => (hopk_find id pk hbo).choose_spec.2.2.2.2.2.2.1)
                  hopk_match hopk_lt hdata3 hs0 hA_props⟩
            cases hopkB : bnd.opkB? with
            | none =>
                have hoid : hdr.opkId? = none := by simp [hhdr_opk_eq, hopkB]
                exact hfinish_some none none none st2 rfl (by simp [hoid]) (fun _ _ h => by cases h) hdata2
                  (by simp [hopkB]) rfl
                  (by unfold mkKeysEStrict; rw [fitU8VecStrict_of_len_a3 hrespSpk_wf.1, hrespSpk_pq,
                    fitU8VecStrict_of_len_a3 hpqB_len, fitU8VecStrict_of_len_a3 hrespSpk_wf.2.2.2.1]; rfl)
                  (Or.inl ⟨by simp [shiftHdrUp, hoid], rfl, rfl⟩) (Or.inl ⟨hoid, rfl, rfl⟩)
            | some p =>
                rcases p with ⟨opkId0, opkPk0⟩
                have hoid : hdr.opkId? = some opkId0 := by simp [hhdr_opk_eq, hopkB]
                have hoid1 : (shiftHdrUp hdr).opkId? = some (opkId0 + 1) := by simp [shiftHdrUp, hoid]
                obtain ⟨oe, hnz, hsub, hfind_R, hoe_pk, hoe_len, _, hopk_lt0, hadd1_bv⟩ :=
                  hopk_find opkId0 opkPk0 hopkB
                have hfind1 : (liftKst st2).opkEntries.find?
                    (fun (idx, _) => idx == (u_resp.val, j_resp.val, (opkId0 + 1).toNat - 1)) =
                    some ((u_resp.val, j_resp.val, (opkId0 + 1).toNat - 1), liftOpkEntry oe) := by
                  rw [hsub, liftKst_find?_opkEntries, hfind_R]; rfl
                cases hcons : oe.consumed with
                | true =>
                    rw [kgModDrvKeygenStartM_run_consumed b sid ds₁ (liftKst kst₂) (liftKst st1) (liftKst st2)
                          (shiftHdrUp hdr) (shiftBundleUp bnd) u_resp j_resp _ _ u_init _ t_init
                          (liftPrinEntry initPE0) (liftPrinEntry respPE0) (liftSpkEntry { respSpk0 with revealed := true })
                          regIdA regIdB (opkId0 + 1) (liftOpkEntry oe) hg1 ht1 hr1 htape1_find hinit1 hresp1 hspk1
                          (hregId_of hfindA_σ) (hregId_of hfindB_σ) hoid1 hnz hfind1 hcons,
                        cliDrvStart_run_consumed run₀ b sid ds₂ kst₂ st1 st2 hdr bnd u_resp j_resp _ respSpk0.spkSk
                          u_init _ t_init initPE0 respPE0 { respSpk0 with revealed := true } opkId0 oe
                          hg ht2 hr2 htape_find hinitPE_find hrespPE_find hst2_spk_find hoid hfind_R hcons,
                        bind_assoc]
                    refine .sample ($ᵗ List.Vector (BitVec 8) 32) fun _ => ?_
                    simp only [pure_bind]
                    exact .pure ⟨rfl, rfl, hRel_dec⟩
                | false =>
                    exact hfinish_some (some (opkId0 + 1, liftOpkEntry oe)) (some (opkId0.toNat, oe.opkSk))
                      (some (BitVec.ofNat 32 opkId0.toNat, u8Vec 32 oe.opkSk))
                      { st2 with opkEntries := st2.opkEntries.map fun (idx, e) =>
                          if idx == (u_resp.val, j_resp.val, opkId0.toNat) then (idx, { e with consumed := true }) else (idx, e) }
                      rfl (by simp [hoid])
                      (fun i sk h => by
                        rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
                        rw [BitVec.toNat_ofNat]; omega)
                      (keyIndDataInv_markOpkConsumed hdata2 (u_resp.val, j_resp.val, opkId0.toNat))
                      (by simp [hopkB, liftOpkEntry, hoe_pk])
                      (by simp [liftOpkEntry, hadd1_bv, u8Vec_clampScalar25519_32_a3 oe.opkSk hoe_len])
                      (by
                        unfold mkKeysEStrict
                        rw [fitU8VecStrict_of_len_a3 hrespSpk_wf.1, hrespSpk_pq,
                          fitU8VecStrict_of_len_a3 hpqB_len, fitU8VecStrict_of_len_a3 hrespSpk_wf.2.2.2.1]
                        dsimp only [Bind.bind, Option.bind]
                        rw [fitU8VecStrict_of_len_a3 hoe_len])
                      (Or.inr ⟨opkId0 + 1, liftOpkEntry oe, hoid1, hnz, hfind1, hcons, rfl,
                        by rw [hsub, ← liftKst_markOpkConsumed]⟩)
                      (Or.inr ⟨opkId0, oe, hoid, hfind_R, hcons, rfl, rfl⟩)

end StartStep

/-! ### 4.6 Driver induction (`simulateQ_hopA3_cps`), `hopA3`, and composed `hopA_keygen_to_projCoinLogged` -/

private theorem simulateQ_rhs_fuse_of {S : Setup} {ℓ : ℕ} {α : Type} (qStart : ℕ)
    (cliImpl : QueryImpl (CliSpec S ℓ) (BHDrvMCoinLogged S ℓ))
    (preStep : QueryImpl (CliSpec S ℓ) (OracleComp (CliSpec S ℓ)))
    (oa : OracleComp (CliSpec S ℓ) α) (σ : WkgState S) (ds₂ : ModelDriverState S ℓ)
    (kst₂ : KeyIndState S) :
    (((simulateQ cliImpl
        (Prod.fst <$> (simulateQ (wkgHandle S ℓ qStart) (simulateQ preStep oa)).run σ)).run ds₂).run
      kst₂).run =
    (((simulateQ (rhsFusedImplOf qStart cliImpl preStep) oa).run (σ, ds₂)).run kst₂).run >>=
      fun (((a, (_, ds₂')), kst₂'), w) => pure (((a, ds₂'), kst₂'), w) := by
  have hraw : ∀ (oa : OracleComp (CliSpec S ℓ) α) (σ : WkgState S) (ds₂ : ModelDriverState S ℓ)
      (kst₂ : KeyIndState S),
      (((simulateQ cliImpl
          ((simulateQ (wkgHandle S ℓ qStart) (simulateQ preStep oa)).run σ)).run ds₂).run kst₂).run =
      (((simulateQ (rhsFusedImplOf qStart cliImpl preStep) oa).run (σ, ds₂)).run kst₂).run >>=
        fun (((a, (σ', ds₂')), kst₂'), w) => pure ((((a, σ'), ds₂'), kst₂'), w) := by
    intro oa σ ds₂ kst₂
    induction oa using OracleComp.inductionOn generalizing σ ds₂ kst₂ with
    | pure a => simp [simulateQ_pure]
    | query_bind q cont ih =>
        rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_query_bind]
        simp only [liftM, monadLift, OracleSpec.query, OracleQuery.input_mk,
          OracleQuery.cont_mk, id_eq, rhs_sim_bind_a3, StateT.run_bind, kgWriterT_run_bind,
          rhsFusedImplOf_run_a3, bind_assoc, pure_bind]
        refine bind_congr fun ⟨⟨⟨⟨r, σ₁⟩, ds₁⟩, kst₁⟩, w₁⟩ => ?_
        rw [ih r σ₁ ds₁ kst₁]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [map_eq_bind_pure_comp, rhs_sim_bind_a3, hraw]
  simp only [Function.comp_def, bind_assoc, pure_bind, rhs_sim_pure_a3, List.append_nil]

private noncomputable def rhsFusedImplFlag (hndl : Bool) (S : Setup) (ℓ qStart : ℕ) {Pt : Type}
    (P : Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool) :
    QueryImpl (CliSpec S ℓ)
      (StateT (WkgState S × ModelDriverState S ℓ) (StateT (KeyIndState S) CoinLogM)) :=
  if hndl then
    rhsFusedImplOf qStart
      (cliHndlDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
      clampRevDhCliStep
  else
    rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b

private theorem kgLazyDrvImplFlag_eq_base (hndl : Bool) {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (q : (CliSpec S ℓ).Domain) (h : hndl = false ∨ q ≠ .inl (.inl (.inr .revealDhSecrets))) :
    kgLazyDrvImplFlag hndl S ℓ X_a3 realPEParams P_a3 qep decT encT mode q =
      kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT mode q := by
  rcases q with ((_ | kq) | _) | _
  · rfl
  · cases kq with
    | revealDhSecrets => exact h.elim (fun hf => hf ▸ rfl) (fun hne => absurd rfl hne)
    | _ => rfl
  · rfl
  · rfl

private theorem rhsFusedImplFlag_eq_base (hndl : Bool) {S : Setup} {ℓ qStart : ℕ} {Pt : Type}
    (P : Primitives) (run₀ : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (q : (CliSpec S ℓ).Domain) (h : hndl = false ∨ q ≠ .inl (.inl (.inr .revealDhSecrets))) :
    rhsFusedImplFlag hndl S ℓ qStart P run₀ W qep decT encT b q =
      rhsFusedImpl S ℓ qStart P run₀ W qep decT encT b q := by
  cases hndl with
  | false => rfl
  | true =>
      have hne : q ≠ .inl (.inl (.inr .revealDhSecrets)) := h.resolve_left Bool.noConfusion
      let P_rev : (CliSpec S ℓ).Domain → Prop := fun q' => q' matches .inl (.inl (.inr .revealDhSecrets))
      have hnonRev : ∀ q' : (CliSpec S ℓ).Domain, q' ≠ .inl (.inl (.inr .revealDhSecrets)) →
          ¬ P_rev q' ∧ clampRevDhCliStep (S := S) (ℓ := ℓ) q' = query (spec := CliSpec S ℓ) q' ∧
          cliHndlDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b) q' =
          cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b) q' := by
        intro q' hq'
        rcases q' with ((_ | kq') | _) | _
        · exact ⟨by simp [P_rev], rfl, rfl⟩
        · cases kq' with
          | revealDhSecrets => exact absurd rfl hq'
          | _ => exact ⟨by simp [P_rev], rfl, rfl⟩
        · exact ⟨by simp [P_rev], rfl, rfl⟩
        · exact ⟨by simp [P_rev], rfl, rfl⟩
      funext ⟨σ, ds₂⟩ kst₂
      have hnoRev : ((wkgHandle S ℓ qStart q).run σ).IsQueryBoundP P_rev 0 := by
        have hw := wkgHandle_step_queryBound (S := S) (ℓ := ℓ) (qStart := qStart) (P := P_rev)
          (fun _ => by simp [P_rev]) (fun kq hk => by
            cases kq with
            | revealDhSecrets => simp [P_rev, translateKeyIndQDown] at hk ⊢
            | _ => simp [P_rev, translateKeyIndQDown] at hk ⊢)
          (fun _ _ _ h => by simp [P_rev] at h) q σ
        simpa [(hnonRev q hne).1] using hw
      have hsim_eq : ∀ {α : Type} (oa : OracleComp (CliSpec S ℓ) α), oa.IsQueryBoundP P_rev 0 →
          simulateQ (cliHndlDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)) oa =
          simulateQ (cliDrvImplCoinLogged S ℓ P run₀ W qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)) oa := by
        intro α oa
        induction oa using OracleComp.inductionOn with
        | pure _ => exact fun _ => by simp [simulateQ_pure]
        | query_bind q' k ih =>
            intro hb
            rw [isQueryBoundP_query_bind_iff] at hb
            have hne' : q' ≠ .inl (.inl (.inr .revealDhSecrets)) := fun h => by simp [h, P_rev] at hb
            rw [simulateQ_query_bind, simulateQ_query_bind]
            simp only [liftM, monadLift, OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, id_eq,
              (hnonRev q' hne').2.2]
            exact bind_congr fun r => ih r (by simpa [(hnonRev q' hne').1] using hb.2 r)
      simp only [rhsFusedImplFlag, ↓reduceIte, rhsFusedImplOf, rhsFusedImpl,
        (hnonRev q hne).2.1, simulateQ_wkgHandle_query, hsim_eq _ hnoRev]

private theorem kgLazyDrvImplFlag_revDh_run_a3 {S : Setup} {ℓ qep : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (ds₁ : KgModDriverState S ℓ) (kst₂ : KeyIndState S) :
    (((kgLazyDrvImplFlag true S ℓ X_a3 realPEParams P_a3 qep decT encT
        (fun _ _ _ _ _ => some b) (.inl (.inl (.inr .revealDhSecrets)))).run ds₁).run
        (liftKst kst₂)).run =
      pure (((.dhSecretsResp
        (kst₂.principals.map fun (_, e) => clampScalar25519_32 e.secIKA0)
        (kst₂.spkBundles.map fun (_, b) => clampScalar25519_32 b.spkSk)
        (kst₂.opkEntries.map fun (_, o) => clampScalar25519_32 o.opkSk)
        (kst₂.sessions.map fun s => s.ekASk), ds₁), liftKst kst₂), []) := by
  change (((kgLazyDrvKeygenKiMFlag true S ℓ P_a3 .revealDhSecrets).run ds₁).run (liftKst kst₂)).run = _
  simp only [kgLazyDrvKeygenKiMFlag, ↓reduceIte]
  rw [← bind_pure (StateT.lift (liftStateT (pqxdhKeyIndImpl false S P_a3 .revealDhSecrets))),
    st2_run_lift_liftStateT_bind]
  simp only [pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, Bool.false_eq_true, ↓reduceIte,
    StateT.run_pure, kgWriterT_run_pure, pure_bind, liftKst, liftPrinEntry, liftSpkEntry,
    liftOpkEntry, List.map_map]
  rfl

private theorem rhsFusedImplFlag_revDh_run_a3 {S : Setup} {ℓ qep qStart : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S) :
    (((rhsFusedImplFlag true S ℓ qStart P_a3 run₀ realPEParams qep decT encT b
        (.inl (.inl (.inr .revealDhSecrets)))).run (σ, ds₂)).run kst₂).run =
      pure (((.dhSecretsResp
        (kst₂.principals.map fun (_, e) => clampScalar25519_32 e.secIKA0)
        (kst₂.spkBundles.map fun (_, b) => clampScalar25519_32 b.spkSk)
        (kst₂.opkEntries.map fun (_, o) => clampScalar25519_32 o.opkSk)
        (kst₂.sessions.map fun s => s.ekASk), (σ, ds₂)), kst₂), []) := by
  simp only [rhsFusedImplFlag, ↓reduceIte]
  rw [rhsFusedImplOf_run_a3]
  unfold clampRevDhCliStep
  simp only [simulateQ_map, StateT.run_map]
  rw [simulateQ_wkgHandle_query]
  unfold wkgHandle
  simp only [translateKeyIndQDown, StateT.run_bind, StateT.run_lift, StateT.run_modify,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, kgWriterT_run_bind,
    kgWriterT_run_pure, rhs_sim_bind_a3, rhs_sim_query_a3, rhs_sim_pure_a3, bind_assoc, pure_bind,
    show (((cliHndlDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b) (.inl (.inl (.inr .revealDhSecrets)))).run ds₂).run kst₂).run =
      pure (((.dhSecretsResp
        (kst₂.principals.map fun (_, e) => e.secIKA0) (kst₂.spkBundles.map fun (_, b) => b.spkSk)
        (kst₂.opkEntries.map fun (_, o) => o.opkSk) (kst₂.sessions.map fun s => s.ekASk), ds₂), kst₂), []) by
      change (liftM (((bhHndlDrvKeyInd S ℓ P_a3 false .revealDhSecrets).run ds₂).run kst₂) : CoinLogM _).run = _
      simp [bhHndlDrvKeyInd, pqxdhKeyIndImpl],
    List.append_nil, stepWkgMirrorNonInit, translateKeyIndRUp, clampDhSecretsResp, List.map_map]

private theorem hopA3_unif_step {S : Setup} {ℓ qep qStart qRem : ℕ} {Pt : Type}
    (run₀ : CliRun) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S) (σ : WkgState S)
    (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂) (n : ℕ) :
    HopStepRel S ℓ qep qStart qRem run₀ decT encT b (.inl (.inl (.inl n))) ds₁ kst₁ σ ds₂ kst₂ := by
  unfold HopStepRel
  rw [show lhsRunA3 (qep := qep) decT encT b (.inl (.inl (.inl n))) ds₁ kst₁ =
      (QueryImpl.ofLift unifSpec ProbComp n) >>= fun r => pure (((r, ds₁), kst₁), []) by
      change (((StateT.lift (liftM
        (QueryImpl.ofLift unifSpec ProbComp n)) : KgModDrvM S ℓ _).run ds₁).run kst₁).run = _
      rw [st2_run_lift_prob, map_eq_bind_pure_comp]; rfl,
    rhsRunA3_of_wkg_post run₀ decT encT b σ ds₂ kst₂ (fun r => (r, σ)) (by simp [wkgHandle])]
  unfold cliRunA3
  rw [cliRunA3_unif_a3 run₀ decT encT b n ds₂ kst₂, bind_assoc]
  simp only [pure_bind]
  exact .sample _ fun r => .pure ⟨rfl, rfl, hRel⟩

private theorem simulateQ_hopA3_cps_flag (hndl : Bool) {S : Setup} {ℓ qep qStart : ℕ} {Pt α β : Type}
    (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3) (hℓ : ℓ < 10 ^ 6)
    (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : Bool)
    (oa : OracleComp (CliSpec S ℓ) α) (qRem : ℕ)
    (hBound : oa.IsQueryBoundP (fun q => q matches .inl (.inr _)) qRem)
    (ds₁ : KgModDriverState S ℓ) (kst₁ : KeyIndState S)
    (σ : WkgState S) (ds₂ : ModelDriverState S ℓ) (kst₂ : KeyIndState S)
    (hRel : HopA3Rel S ℓ qStart qRem ds₁ kst₁ σ ds₂ kst₂)
    (cont₁ : α → KgModDriverState S ℓ → KeyIndState S → List (BitVec 512) → ProbComp β)
    (cont₂ : α → WkgState S × ModelDriverState S ℓ → KeyIndState S → List (BitVec 512) → ProbComp β)
    (hcont : ∀ a ds₁' kst₁' σ' ds₂' kst₂' w qRem', HopA3Rel S ℓ qStart qRem' ds₁' kst₁' σ' ds₂' kst₂' →
      cont₁ a ds₁' kst₁' w = cont₂ a (σ', ds₂') kst₂' w) :
    ((((simulateQ (kgLazyDrvImplFlag hndl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ =>
      some b)) oa).run ds₁).run kst₁).run >>=
      fun (((a, ds₁'), kst₁'), w) => cont₁ a ds₁' kst₁' w) =
    ((((simulateQ (rhsFusedImplFlag hndl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b) oa).run
      (σ, ds₂)).run kst₂).run >>=
      fun (((a, s₂'), kst₂'), w) => cont₂ a s₂' kst₂' w) := by
  induction oa using OracleComp.inductionOn generalizing qRem ds₁ kst₁ σ ds₂ kst₂ cont₁ cont₂ with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont a ds₁ kst₁ σ ds₂ kst₂ [] qRem hRel
  | query_bind q cont ih =>
      rw [isQueryBoundP_query_bind_iff] at hBound
      rw [simulateQ_query_bind, simulateQ_query_bind]
      simp only [liftM, monadLift, OracleSpec.query, OracleQuery.input_mk,
        OracleQuery.cont_mk, id_eq, StateT.run_bind, kgWriterT_run_bind,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      by_cases hRev : hndl = true ∧ q = .inl (.inl (.inr .revealDhSecrets))
      · rcases hRev with ⟨rfl, rfl⟩
        have hkst := hRel.hkst; subst hkst
        rw [kgLazyDrvImplFlag_revDh_run_a3 decT encT b ds₁ kst₂,
            rhsFusedImplFlag_revDh_run_a3 run₀ decT encT b σ ds₂ kst₂]
        simp only [pure_bind, List.nil_append]
        exact ih _ qRem (by simpa using hBound.2 _) ds₁ (liftKst kst₂) σ ds₂ kst₂ hRel cont₁ cont₂ hcont
      · have hBase : hndl = false ∨ q ≠ .inl (.inl (.inr .revealDhSecrets)) :=
          (Bool.eq_false_or_eq_true hndl).symm.imp_right fun ht hq => hRev ⟨ht, hq⟩
        rw [kgLazyDrvImplFlag_eq_base hndl decT encT _ q hBase,
          rhsFusedImplFlag_eq_base hndl P_a3 run₀ realPEParams qep decT encT b q hBase]
        have hstep_run : ∀ {qNext : ℕ},
            HopStepRel S ℓ qep qStart qNext run₀ decT encT b q ds₁ kst₁ σ ds₂ kst₂ →
            (∀ r, (cont r).IsQueryBoundP (fun q' => q' matches .inl (.inr _)) qNext) →
            (lhsRunA3 (qep := qep) decT encT b q ds₁ kst₁ >>= fun (((r, d1), k1), w₁) =>
              (((simulateQ (kgLazyDrvImplFlag hndl S ℓ X_a3 realPEParams P_a3 qep decT encT
                (fun _ _ _ _ _ => some b)) (cont r)).run d1).run k1).run >>=
                fun (((a, d1'), k1'), w₂) => cont₁ a d1' k1' (w₁ ++ w₂)) =
            (rhsRunA3 (qep := qep) (qStart := qStart) run₀ decT encT b q σ ds₂ kst₂ >>=
              fun (((r, s2), k2), w₁) =>
                (((simulateQ (rhsFusedImplFlag hndl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b)
                  (cont r)).run s2).run k2).run >>=
                  fun (((a, s2'), k2'), w₂) => cont₂ a s2' k2' (w₁ ++ w₂)) :=
          fun hstep hb => hstep.run _ _ fun ⟨⟨⟨r₁, d1⟩, k1⟩, w₁⟩ ⟨⟨⟨r₂, ⟨σ', d2⟩⟩, k2⟩, w₂⟩ ⟨hr, hw, hR⟩ => by
            dsimp only at hr hw hR ⊢; subst hr hw
            exact ih r₁ _ (hb r₁) d1 k1 σ' d2 k2 hR
              (fun a d1' k1' w₂ => cont₁ a d1' k1' (w₁ ++ w₂))
              (fun a s2' k2' w₂ => cont₂ a s2' k2' (w₁ ++ w₂))
              (fun a d1' k1' σ'' d2' k2' w₂ qRem' hRel'' =>
                hcont a d1' k1' σ'' d2' k2' (w₁ ++ w₂) qRem' hRel'')
        rcases q with ((n | kq) | cq) | ⟨i, sq⟩
        · exact hstep_run (hopA3_unif_step run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel n) fun r => by simpa using hBound.2 r
        · exact hstep_run (hopA3_ki_step run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel hSetup hP kq)
            fun r => by simpa using hBound.2 r
        · cases cq with
          | startDR sid =>
              exact hstep_run
                (hopA3_start_step run₀ decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel hSetup hP hSpec
                  (hBound.1.resolve_left (by simp)) sid)
                fun r => by simpa using hBound.2 r
        · exact hstep_run (hopA3_sm_step hℓ run₀ hSpec decT encT b ds₁ kst₁ σ ds₂ kst₂ hRel i sq)
            fun r => by simpa using hBound.2 r

private theorem hopA3_lazyModelCoinLogged_eq_projCoinLogged_flag (hndl : Bool) {Pt : Type}
    {b : QueryBudget} {qs : ℕ → ℕ}
    (S : Setup) (ℓ qep qStart : ℕ) (hSetup : SetupMatchesKeygen S) (hP : CryptoWellFormedPrimitivesδ P_a3)
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun) (hSpec : CliSpecPqxdh run₀ X_a3 realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    (match hndl with
     | true => keygenLazyModelExpCoinLoggedHndl S ℓ qep decT encT A
     | false => keygenLazyModelExpCoinLogged S ℓ qep decT encT A) =
    (match hndl with
     | true =>
       cliPqHndlFullPcsExpProjCoinLogged S run₀ X_a3 realPEParams ℓ qep decT encT
         (wkgAdv S ℓ qStart (clampRevDhCli A))
     | false =>
       cliPqExpProjCoinLogged S run₀ X_a3 realPEParams ℓ qep decT encT (wkgAdv S ℓ qStart A)) := by
  have hStart : A.run.IsQueryBoundP (fun q => q matches .inl (.inr _)) qStart :=
    (isQueryBoundP_congr_pred fun q => by
      rcases q with ((_ | _) | _) | _
      · simp
      · simp
      · simp
      · simp).mp hA.2.1
  have hEmpty : HopA3Rel S ℓ qStart qStart {} (KeyIndState.empty S true) {} {} (KeyIndState.empty S true) :=
    { hkst := rfl, hprins := rfl, hprins_σ := rfl, hregIds := rfl, hbundles := rfl, hbundles_σ := rfl,
      hopks := rfl, hopks_σ := rfl, hsends := rfl, hsends_σ := rfl, hinitTapes := rfl, hcorrPrins := rfl,
      hrevSpks := rfl, hconsumedOpks := rfl, hinsts_len := rfl, hmeta1_len := rfl, hmeta2_len := rfl,
      hqStart_le := by simp, hσ_none := fun _ _ => rfl, hinstRel := fun _ h => by simp at h,
      hdata := {
        hprin_wf := fun _ h => by simp [KeyIndState.empty] at h, hprins_any := fun _ => rfl,
        hprins_nodup := List.nodup_nil, hprins_mem := fun _ _ h => by simp at h,
        hspk_wf := fun _ h => by simp [KeyIndState.empty] at h,
        hbundles_mem := fun _ _ _ _ h => by simp at h,
        hopk_wf := fun _ h => by simp [KeyIndState.empty] at h,
        hopks_mem := fun _ _ _ _ h => by simp at h,
        htapes_sess := fun _ h => by simp at h, hsends_wf := fun _ h => by simp at h } }
  let freshFn : KeyIndState S → Bool := if hndl then allTestedSessionsFreshHndl P_a3 else allTestedSessionsFresh P_a3
  let mkFin (b b' won : Bool) (kst : KeyIndState S) (w : List (BitVec 512)) :=
    (if !freshFn kst then liftM ($ᵗ Bool) else pure (b' == b || won) : CoinLogM Bool).run >>=
      fun x => pure (x.1, w ++ x.2)
  have hbody : ∀ b : Bool,
      (((simulateQ (kgLazyDrvImplFlag hndl S ℓ X_a3 realPEParams P_a3 qep decT encT
            (fun _ _ _ _ _ => some b)) A.run).run {}).run (KeyIndState.empty S true)).run >>=
        (fun (((b', ds₁'), kst₁'), w) => mkFin b b' (kgModDriverSomeInstanceWon ds₁' b) kst₁' w) =
      (((simulateQ (rhsFusedImplFlag hndl S ℓ qStart P_a3 run₀ realPEParams qep decT encT b) A.run).run
            ({}, {})).run (KeyIndState.empty S true)).run >>=
        (fun (((b', s₂'), kst₂'), w) => mkFin b b' (driverSomeInstanceWon s₂'.2 b) kst₂' w) := fun b =>
    simulateQ_hopA3_cps_flag hndl hSetup hP hℓ run₀ hSpec decT encT b A.run qStart hStart
      {} (KeyIndState.empty S true) {} {} (KeyIndState.empty S true) hEmpty
      (fun b' ds₁' kst₁' w => mkFin b b' (kgModDriverSomeInstanceWon ds₁' b) kst₁' w)
      (fun b' s₂' kst₂' w => mkFin b b' (driverSomeInstanceWon s₂'.2 b) kst₂' w)
      fun b' ds₁' kst₁' σ' ds₂' kst₂' w _ hRel' => by
        have hwon : kgModDriverSomeInstanceWon ds₁' b = driverSomeInstanceWon ds₂' b :=
          hopA3Rel_insts_any hRel' fun _ _ _ _ _ hI => by
            obtain ⟨_, _, hgs1, hgs2, hb, hwin, _⟩ := hI.hgs
            simp [hgs1, hgs2, hb, hwin]
        have hfresh : freshFn (liftKst kst₂') = freshFn kst₂' := by
          cases hndl with
          | false => exact allTestedSessionsFresh_liftKst_gen P_a3 true kst₂'
          | true => exact allTestedSessionsFresh_liftKst_gen P_a3 false kst₂'
        dsimp only [mkFin]
        rw [hRel'.hkst, hwon, hfresh]
  cases hndl with
  | false =>
      have hsim_id : ∀ {α : Type} (oa : OracleComp (CliSpec S ℓ) α),
          simulateQ (QueryImpl.mk fun q => query (spec := CliSpec S ℓ) q) oa = oa := fun oa => by
        induction oa using OracleComp.inductionOn with
        | pure _ => simp [simulateQ_pure]
        | query_bind q k ih => simpa [simulateQ_query_bind, OracleSpec.query] using bind_congr ih
      unfold keygenLazyModelExpCoinLogged cliPqExpProjCoinLogged
      simp only [kgWriterT_run_bind, kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.nil_append, show modelPrims X_a3 realPEParams = P_a3 from rfl]
      refine bind_congr fun b => ?_
      have hF := simulateQ_rhs_fuse_of qStart
        (cliDrvImplCoinLogged S ℓ P_a3 run₀ realPEParams qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
        (QueryImpl.mk fun q => query (spec := CliSpec S ℓ) q) A.run {} {} (KeyIndState.empty S true)
      rw [hsim_id] at hF
      unfold wkgAdv
      rw [show kgLazyDrvImpl S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) =
          kgLazyDrvImplFlag false S ℓ X_a3 realPEParams P_a3 qep decT encT (fun _ _ _ _ _ => some b) from
          QueryImpl.ext fun q => (kgLazyDrvImplFlag_eq_base false decT encT _ q (Or.inl rfl)).symm,
        hF, bind_assoc]
      simp only [pure_bind]
      exact hbody b
  | true =>
      unfold keygenLazyModelExpCoinLoggedHndl cliPqHndlFullPcsExpProjCoinLogged
      simp only [kgWriterT_run_bind, kgWriterT_run_liftM, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.nil_append, show modelPrims X_a3 realPEParams = P_a3 from rfl]
      refine bind_congr fun b => ?_
      unfold wkgAdv clampRevDhCli
      rw [simulateQ_rhs_fuse_of qStart _ clampRevDhCliStep A.run {} {} (KeyIndState.empty S true), bind_assoc]
      simp only [pure_bind]
      exact hbody b

public section

/-- Hop A: directory-opaque `cliPqxdhExpFlaggedWithKeygen` under `A` has the exact same
`(Bool, 64-byte send tapes)` distribution as `cliPqExpProjCoinLogged` under `wkgAdv S ℓ qStart A`. -/
theorem hopA_keygen_to_projCoinLogged (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    (Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        cliPqExpProjCoinLogged S run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles)
          realPEParams ℓ qep x25519DecT x25519EncT (wkgAdv S ℓ qStart A)) := by
  have hA3 := hopA3_lazyModelCoinLogged_eq_projCoinLogged_flag false S ℓ qep qStart hSetup hP hℓ
    run₀ hSpec x25519DecT x25519EncT A hA
  dsimp only at hA3
  rw [← hA3]
  exact hopA012_flagged_sendTapes_eq_lazyModelCoinLogged S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir
    x25519DecT x25519EncT A

/-- Hop A (HNDL): directory-opaque `cliPqxdhHndlStdSmExpFlaggedWithKeygen` under `A` has the exact
same `(Bool, 64-byte send tapes)` distribution as `cliPqHndlFullPcsExpProjCoinLogged` under
`wkgAdv S ℓ qStart (clampRevDhCli A)`. -/
theorem hopA_keygen_hndl_to_projCoinLogged (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    (Prod.map id sendTapesOfInputs <$>
        Computational.Proofs.Hndl.CompCli.KeygenHndlOom.cliPqxdhHndlStdSmExpFlaggedWithKeygen
          S run₀ realMathOracles realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        Computational.Proofs.Hndl.CompCli.Defs.cliPqHndlFullPcsExpProjCoinLogged S run₀
          (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams ℓ qep
          x25519DecT x25519EncT (wkgAdv S ℓ qStart (clampRevDhCli A))) := by
  have hA3 := hopA3_lazyModelCoinLogged_eq_projCoinLogged_flag true S ℓ qep qStart hSetup hP hℓ
    run₀ hSpec x25519DecT x25519EncT A hA
  dsimp only at hA3
  rw [← hA3]
  exact hopA012_hndl_flagged_sendTapes_eq_lazyModelCoinLogged S ℓ qep hSetup hP hℓ run₀ hSpec hKg
    hDir x25519DecT x25519EncT A

end

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3
