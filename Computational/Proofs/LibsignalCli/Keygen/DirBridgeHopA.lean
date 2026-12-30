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
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeKeygenDirBase
-- proof-setup: allow-public-import (cliPqExpProjCoinLogged, sendTapesOfInputs in hopA_keygen_to_projCoinLogged)
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
-- proof-setup: allow-public-import (cliPqxdhHndlStdSmExpFlaggedWithKeygen in hopA012_hndl_flagged_sendTapes_eq_lazyModelCoinLogged)
public import Computational.Proofs.Hndl.CompCli.KeygenHndlOom
public import VCVio.EvalDist.EvalDistEq
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.CliCapsCompleteness
-- proof-setup: allow-public-import (KeygenTapeParts in KgModDriverState for DirBridgeHopA3)
public import Computational.Proofs.LibsignalCli.Keygen.TapeCoupling
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.E2E.Relabel.GameEq
import Computational.Proofs.LibsignalCli.CliPqRetainedDirEq
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.Entry.CliPqReachSize
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.LibsignalCli.Entry.CliPqEntryBridges
import Computational.Proofs.SpecLemmas.Game.StatementPq
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Support
import VCVio.OracleComp.Support
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop A0–A2 (`DirBridgeHopA`): Directory-Opaque `keygen` Game → `keygenLazyModelExpCoinLogged`

Proves `hopA012_flagged_sendTapes_eq_lazyModelCoinLogged` by composing:
1. Pure `filesOf` / `cliKeygenReadBack` / 9 byte-reader lemmas on `pqKeygenModel` + `copyPublicBundle`
   (`KeygenBundleEquiv`) + `DirReadEquiv`/`FsReadEquiv`/`InputsFsValid` preservation;
2. Hop A0: `cliPqxdhExpFlaggedWithKeygen` → send-coin-logged `keygenCliExpCoinLogged` (`=`);
3. Hop A1: `keygenCliExpCoinLogged` → pure model `keygenModelExpCoinLogged` (`=ᵈ`);
4. Hop A2: eager-to-lazy keygen tape commutation (`TapeCoupling.evalDist_splitKeygenTape_uniform`,
   `TapeCoupling.pqKeygenModel_components_eq_splitKeygenTape`, `bv256LowU32` pushforward) (`=ᵈ`).
Hop A3 (`keygenLazyModelExpCoinLogged =ᵈ cliPqExpProjCoinLogged (wkgAdv A)`) lives in `DirBridgeHopA3`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA

open Computational.Proofs.GameHop.Rnd (
  evalDistEq_uniformSample_bind_of_bijective evalDistEq_uniformSample_prod
)
open Computational.Proofs.Hndl.CompCli.KeygenHndlOom (cliDrvImplKeygenHndlStdSmM)
open Computational.Proofs.LibsignalCli.CliCapsCompleteness (
  honest_send_ciphertext_le_stdinCap publicBundleOf_files_le_fileCap
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  CoinLogM cliPqExpProjCoinLogged sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  CliSpecDirReadEquivTotal WkgInstMeta WkgState bv256LowU32 clampScalar25519_32 guardPromoteWkg
  keygenExtrasA keygenExtrasB rewrapSessionRecord rewrapSessionRecord_encodeRecordUnderExtras
  shiftBundleDown shiftBundleUp shiftHdrDown shiftHdrUp stepWkgMirrorNonInit translateKeyIndQDown
  translateKeyIndRUp wkgAdv wkgHandle wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeKeygenDirBase (
  IsKeygenFsKey KeygenDirInv KgSpecDom cliKeygenAfter_of_nonZero_outcome cliKeygenAfter_of_pqStep
  copyPublicBundle_keygen_eq_publicBundleOf filesOf_append_kg_right filesOf_eq_last_kg
  filesOf_eq_of_norm_eq filesOf_hit_kg filesOf_of_not_isKeygenFsKey
  isKeygenFsKey_cliKeygenPartyPaths isKeygenFsKey_encodeDir keygenDirInv_after_keygen
  keygenDirInv_dirA_init keygenDirInv_initPeer keygenDirLookup_readBack_encodeKeygenOut
  keygenRun_via_hDir norm_coinsFile norm_identityFile_party norm_lastResortKyberPreKeyFile
  norm_oneTimeKyberPreKeyFile norm_oneTimePreKeyFile norm_signedPreKeyFile
  pqKeygenModel_lastResort_pub_eq pqKeygenModel_pubIdentityKey_mem pqKeygenModel_signed_pub_eq
)
open Computational.Proofs.LibsignalCli.Keygen.TapeCoupling (
  KeygenTapeParts clamping_invariance_realCrypto_xeddsa evalDist_splitKeygenTape_uniform
  sampleKeygenTapeParts splitKeygenTape splitStrided256 vecSlice
)
open Computational.Proofs.LibsignalCli.Oom.Faithful (instLawfulMonadWriterTList)
open CryptoVerification.E2E (
  BHDrvMode BinState Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded EpochGhost
  KeygenCliDriverState KeygenCliDrvM KeygenCliDrvMT KeygenCliInst KeygenCliPartyState
  ModelDriverBase ModelDriverInstanceMeta PEParams PreKeyBundleFields RecordExtras SMSchemeRM
  SetupMatchesKeygen UnreachedPqxdhPrimitives acceptInput allTestedSessionsFresh
  allTestedSessionsFreshHndl appendInitiateTape bhAlignTransForBob bhAlignTransList bhBaseMirror
  bhConfigSpkS bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw bhDrCtlSpec bhExpectedPreKeyMsg
  bhHdrOfPreKeyMsg bhIsBobRecvSMQuery bhMalformedPreKeyForBob bhNoExtWithSpqr bhParseDjbKeyField
  bhParseInnerMsgFieldWithRest bhParseKyberCtField bhParseOptPreKeyId bhParseUint32Field
  bhPartneredInTransitA bhPartneredInnerBytes bhReadProstVarint_varint_append bhSmDefaultWithSpqr
  bhWireInnerBytes bytesToKey32_keyToBytes32 challRM cliCoinsTape? cliDrvCtlKeygenM
  cliDrvImplKeygenM cliDrvKeygenAcceptNoOpkM cliDrvKeygenAcceptOpkM cliDrvKeygenHndlKiM
  cliDrvKeygenInitiateM cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenM cliGameDrSpec
  cliGameSmSpec cliGameSpec cliKeygenAfter cliKeygenAllPaths cliKeygenConfigSpkS cliKeygenDirInputs
  cliKeygenInitInp cliKeygenInitM cliKeygenInputs cliKeygenLenOk cliKeygenMapGameState
  cliKeygenPartyPaths cliKeygenReadBack cliKeygenReceiveM cliKeygenRecvInp cliKeygenRecvM
  cliKeygenRunLogged cliKeygenRunPure cliKeygenSchemeM cliKeygenSendInp cliKeygenSendM
  cliKeygenTapeLen cliOracleImplRM cliPqxdhExpFlaggedWithKeygen cliRunStdSMKeygenM
  cliStepLocalSMKeygenM copyPublicBundle deliverRM djbKey encodeRecordUnderExtras initiateState
  initiateTapeLen injectRM keyPairOf keyToBytes32_bytesToKey32 keygenBaseOpkOk keygenDirLookup
  keygenDriverSomeInstanceWon keygenDrvGuard keygenDrvInstClean keygenDrvMirror
  keygenInstIkACorrupted keygenLe32ToBitVec32 keygenLe32ToUInt32 keygenMetaAfterSM
  keygenPartyAddress keygenPrivIdentitySk? keygenPrivLastResortKyberSk? keygenPrivOneTimePreKeySk?
  keygenPrivSignedPreKeySk? keygenPubIdentityKey? keygenPubLastResortKyber? keygenPubOneTimePreKey?
  keygenPubRegId? keygenPubSignedPreKey? kyberKey length_keyToBytes32 liftQueryImplStateT2
  liftStateT modelPrims modelPrimsWithKeygen ofU8 partyAddressName
  pksmRejectedAt_of_bhMalformedPreKeyForBob pqxdhSessionParams pqxdhSpqrSession recvPrekeyState
  runCliKeygenDriverLogged shortCiphertext smSchemeCoinLogged tapeKemCoins toU8 transmitRM u8Vec
  vecU8 wirePrekey wireWhisper word256ToBytes_eq_toU8_keyToBytes32
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.LibsignalCli.Entry (reachPq_invCli)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeBytesField encodeKey encodeUint32Field encodeVarint encodeVarintAux
  protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1 (coinBytes coinBytes_length)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure encodeProto3BytesField
  encodeProto3Fixed64Field encodeProto3Uint32Field
)
open CryptoVerification.SignalSession (
  Address CliRun CliSpecPqxdh CliSpecPqxdhKeygen Cmd Inputs Outcome OutcomeDirReadEquiv PqKyberKey
  PqParty PqSessionMatches PqSignedKey PqStep PublicBundle addressFile baseKeysBytes baseKeysFile
  bundleDir coinsFile encodeDir encodeDirForNoEmptyBaseKeys encodeKeygenOut encodeKeygenOutFor
  encodePublicDir encodeRecordX_isEmpty_eq_false fileCapBytes filesOf identityFile
  identityKeyPairFile isPublicPath keygenTapeLen kyberRecordBytes lastResortKyberPreKeyFile
  lastResortUses le32 le32Val markKyberUsed msgTypePreKey msgTypeWhisper oneTimeKyberPreKeyFile
  oneTimePreKeyFile oneTimeRecordBytes partyAddress pqInitInputs pqInitModel pqInputs
  pqKeygenExpectedOutcome pqKeygenInputs pqKeygenModel pqRecvInputs pqRecvPrekeyModel
  pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome pqxdhSessionDecryptModel
  preKeysNamedBy publicBundleOf publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimePreKeyFile publicRegistrationIdFile publicSignedPreKeyFile realPEParams
  realPEParamsWithKeygen registrationIdFile removeOpk signedPreKeyFile signedRecordBytes
  stdinCapBytes stride4Bytes64 textBytes
)
open LibsignalBinary.UntrustedSpecs.SignalSession (pqKeygenModel_inSpecDomain)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey SessionState SignalMessage)
open _root_.CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open _root_.CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open _root_.CryptoGames.RFC7748 (x25519DecT x25519EncT)
open _root_.CryptoGames.Ratchet (clampScalar padOrTruncatePlain)
open _root_.CryptoGames.SM (ConfigR GameState corrR inWindow)
open _root_.CryptoGames.XEdDSA (realXeddsaPrims realXeddsaSign realXeddsaSignVec)

/-! ## 1. Keygen Byte-Reader Lemmas, Public Normalization Aliases, and Party-B Init -/

theorem norm_addressFile : Arm64.normalizePath addressFile = ["address"] :=
  DirBridgeKeygenDirBase.norm_addressFile

theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) = ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] :=
  DirBridgeKeygenDirBase.norm_baseKeysFile i

private theorem keygenLe32ToBitVec32_le32 (v : BitVec 32) : keygenLe32ToBitVec32 (le32 v) = some v := by
  unfold keygenLe32ToBitVec32 le32
  dsimp only
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem list_drop_append_eq_len {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).drop n = b := by
  subst h
  simp

private theorem list_take_append_eq_len {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).take n = a := by
  subst h
  simp

private theorem proto_mid_slices (pre tag mid suf : List (BitVec 8)) (n tl m : Nat)
    (hpre : pre.length = n) (htl : tag.length = tl) (hmid : mid.length = m) :
    let bs := pre ++ (tag ++ (mid ++ suf))
    bs.length = n + tl + m + suf.length ∧
    (∀ k, k < n → bs[k]? = pre[k]?) ∧
    (∀ k, k < tl → bs[n + k]? = tag[k]?) ∧
    (bs.drop (n + tl)).take m = mid := by
  dsimp only
  subst hpre htl hmid
  refine ⟨by
      simp only [List.length_append]
      omega,
    fun k hk => List.getElem?_append_left hk, fun k hk => ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hk]
  · rw [show pre ++ (tag ++ (mid ++ suf)) = (pre ++ tag) ++ (mid ++ suf) by simp [List.append_assoc],
      list_drop_append_eq_len _ _ (pre.length + tag.length) List.length_append,
      list_take_append_eq_len mid _ mid.length rfl]

private theorem keygenPub_readbacks (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPubIdentityKey? dir = some (vecU8 (keyPairOf W.C r.1.me.idPriv).publicKey.bytes) ∧
    keygenPubRegId? dir = some r.1.me.regId ∧
    (∀ {spk : PqSignedKey}, r.1.signed = [(1#32, spk)] →
      keygenPubSignedPreKey? dir = some (1, vecU8 (keyPairOf W.C spk.priv).publicKey.bytes, vecU8 spk.sig)) ∧
    (∀ {klr : PqKyberKey}, r.1.kyberLastResort = [(1#32, klr, [])] →
      keygenPubLastResortKyber? dir = some (1, vecU8 klr.pub, vecU8 klr.sig)) ∧
    (∀ {k : Nat} (_ : k < n),
      let opkSk := clampScalar (toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
      keygenPubOneTimePreKey? dir (k + 1) =
        some (UInt32.ofNat (k + 1), vecU8 (keyPairOf W.C opkSk).publicKey.bytes)) := by
  dsimp only
  have hlu := fun {p bs} hp hm => keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t (p := p) (bs := bs) hp hm
  have hle_u32 : ∀ v : BitVec 32, keygenLe32ToUInt32 (le32 v) = some (UInt32.ofBitVec v) := fun v => by
    simp [keygenLe32ToUInt32, keygenLe32ToBitVec32_le32]
  have hle_slices : ∀ (id : BitVec 32) (tag : BitVec 8) (a b : List (BitVec 8)),
      let bs := le32 id ++ (tag :: a) ++ b
      bs.length = 5 + a.length + b.length ∧ bs[4]? = some tag ∧
        bs.take 4 = le32 id ∧ bs.drop 5 = a ++ b ∧ (bs.drop 5).take a.length = a ∧ bs.drop (5 + a.length) = b := by
    intro id tag a b
    dsimp only
    have hle4 : (le32 id).length = 4 := rfl
    have h3 : (le32 id ++ (tag :: a) ++ b).drop 5 = a ++ b := by
      rw [show le32 id ++ (tag :: a) ++ b = (le32 id ++ [tag]) ++ (a ++ b) by simp [List.append_assoc],
        list_drop_append_eq_len _ _ 5 rfl]
    refine ⟨by
        simp [hle4]
        omega,
      by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hle4]
        rfl,
      by rw [List.append_assoc, list_take_append_eq_len _ _ 4 hle4], h3,
      by rw [h3, list_take_append_eq_len a b a.length rfl],
      list_drop_append_eq_len _ _ (5 + a.length) (by
        simp [hle4]
        omega)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold keygenPubIdentityKey?
    rw [hlu (by simp [cliKeygenAllPaths]) (pqKeygenModel_pubIdentityKey_mem W xeddsaSign P n t)]
    simp [djbKey, vecU8]
  · unfold keygenPubRegId?
    rw [hlu (by simp [cliKeygenAllPaths])
      (show (publicRegistrationIdFile, le32 (pqKeygenModel W xeddsaSign P n t).1.me.regId) ∈ _ by
        simp [pqKeygenModel, encodeKeygenOut, encodeKeygenOutFor, encodePublicDir])]
    exact keygenLe32ToBitVec32_le32 _
  · intro spk hspk
    have hpub := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).1
    unfold keygenPubSignedPreKey?
    rw [hlu (by simp [cliKeygenAllPaths])
      (show (publicSignedPreKeyFile 1#32,
        le32 1#32 ++ djbKey (keyPairOf W.C spk.priv).publicKey.bytes ++ spk.sig.toList) ∈ _ by
        simp [encodeKeygenOut, encodeKeygenOutFor, encodePublicDir, hpub])]
    have ⟨hlen, h4, htake4, _, hmid, hdrop⟩ :=
      hle_slices 1#32 0x05#8 (keyPairOf W.C spk.priv).publicKey.bytes.toList spk.sig.toList
    simp only [List.Vector.toList_length] at hlen hmid hdrop
    simp only [djbKey, vecU8, Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hmid, hdrop,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, hle_u32]
    rfl
  · intro klr hklr
    have hpub := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).1
    unfold keygenPubLastResortKyber?
    rw [hlu (by simp [cliKeygenAllPaths])
      (show (publicLastResortKyberPreKeyFile 1#32, le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList) ∈ _ by
        simp [encodeKeygenOut, encodeKeygenOutFor, encodePublicDir, hpub])]
    have ⟨hlen, h4, htake4, _, hmid, hdrop⟩ := hle_slices 1#32 0x08#8 klr.pub.toList klr.sig.toList
    simp only [List.Vector.toList_length] at hlen hmid hdrop
    simp only [kyberKey, vecU8, Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hmid, hdrop,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, hle_u32]
    rfl
  · intro k hk
    set opkSk := clampScalar (toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
    set id := BitVec.ofNat 32 (k + 1)
    set pk := (keyPairOf W.C opkSk).publicKey.bytes
    unfold keygenPubOneTimePreKey?
    rw [hlu
      (by
        unfold cliKeygenAllPaths
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩))
      (show (publicOneTimePreKeyFile id, le32 id ++ djbKey pk) ∈ _ by
        unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
        simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
        exact Or.inr (Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩)))]
    have ⟨hlen, h4, htake4, hdrop, _, _⟩ := hle_slices id 0x05#8 pk.toList []
    simp only [List.append_nil, List.length_nil, List.Vector.toList_length] at hlen h4 htake4 hdrop
    simp only [djbKey, vecU8, Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hdrop,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, hle_u32]
    rfl

private theorem keygenPriv_readbacks (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPrivIdentitySk? dir = some (vecU8 r.1.me.idPriv) ∧
    (∀ {spk : PqSignedKey}, r.1.signed = [(1#32, spk)] → keygenPrivSignedPreKeySk? dir = some (vecU8 spk.priv)) ∧
    (∀ {k : Nat} (_ : k < n),
      let opkSk := clampScalar (toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
      keygenPrivOneTimePreKeySk? dir (k + 1) = some (vecU8 opkSk)) ∧
    (∀ {klr : PqKyberKey}, r.1.kyberLastResort = [(1#32, klr, [])] →
      keygenPrivLastResortKyberSk? dir = some (vecU8 klr.sec)) := by
  dsimp only
  have hlu := fun {p bs} hp hm => keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t (p := p) (bs := bs) hp hm
  have hbytes : ∀ (f : Nat) (bs : List (BitVec 8)) (m : Nat) (hdr : List (BitVec 8)), bs.length = m → m ≠ 0 →
      encodeKey f .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 m) = hdr →
      encodeProto3BytesField f bs = hdr ++ bs := fun f bs m hdr hlen hm hhdr => by
    have hne : bs ≠ [] := fun h => hm (h ▸ hlen).symm
    unfold encodeProto3BytesField encodeBytesField
    simp only [hne, ↓reduceIte, hlen, hhdr]
  have hu32 : ∀ (id : Nat), 1 ≤ id → id < 128 →
      encodeProto3Uint32Field 1 (BitVec.ofNat 32 id) = [0x08#8, BitVec.ofNat 8 id] := fun id h1 hlt => by
    have hne : BitVec.ofNat 32 id ≠ 0 := fun h => by
      have hto := congrArg BitVec.toNat h
      have h0 : (0 : BitVec 32).toNat = 0 := rfl
      simp only [BitVec.toNat_ofNat, h0, Nat.mod_eq_of_lt (show id < 2 ^ 32 by omega)] at hto
      omega
    have hlt64 : ((BitVec.ofNat 32 id).setWidth 64).toNat < 128 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show id < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega)]
      exact hlt
    unfold encodeProto3Uint32Field encodeUint32Field encodeVarint
    simp only [hne, ↓reduceIte, encodeVarintAux, hlt64,
      show encodeKey 1 .varint = [0x08#8] by decide, List.cons_append, List.nil_append, List.cons.injEq,
      true_and, and_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show id < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show id < 2 ^ 8 by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · set r := pqKeygenModel W xeddsaSign P n t
    set pk := (keyPairOf W.C r.1.me.idPriv).publicKey.bytes
    set sk := r.1.me.idPriv
    unfold keygenPrivIdentitySk?
    rw [hlu (by simp [cliKeygenAllPaths])
      (show (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey pk, sk.toList⟩) ∈ _ by
        simp [encodeKeygenOut, encodeKeygenOutFor, encodeDirForNoEmptyBaseKeys, r, pk, sk]),
      show IdentityKeyPairStructure.encode ⟨djbKey pk, sk.toList⟩ =
          ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList) ++ ([0x12#8, 0x20#8] ++ (sk.toList ++ [])) by
        unfold IdentityKeyPairStructure.encode
        dsimp only
        rw [hbytes 1 _ 33 [0x0a#8, 0x21#8] (by simp [djbKey]) (by decide) (by decide),
          hbytes 2 _ 32 [0x12#8, 0x20#8] sk.toList_length (by decide) (by decide)]
        simp [djbKey]]
    have ⟨hlen, hp, htag, hmid⟩ := proto_mid_slices ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList) [0x12#8, 0x20#8] sk.toList
      [] 35 2 32 (by simp) rfl sk.toList_length
    simp only [Option.bind_eq_bind, Option.bind_some, hlen, List.length_nil,
      hp 0 (by decide), hp 1 (by decide), htag 0 (by decide), htag 1 (by decide), hmid]
    rfl
  · intro spk hspk
    have hts := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).2
    have hspk_eq : spk = ⟨spk.priv, spk.sig, 0#64⟩ := by
      cases spk
      simp_all
    set pk := (keyPairOf W.C spk.priv).publicKey.bytes
    unfold keygenPrivSignedPreKeySk?
    rw [hlu (by simp [cliKeygenAllPaths])
      (show (signedPreKeyFile 1#32, signedRecordBytes W.C 1#32 ⟨spk.priv, spk.sig, 0#64⟩) ∈ _ by
        unfold encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
        rw [hspk, ← hspk_eq]
        simp),
      show signedRecordBytes W.C 1#32 ⟨spk.priv, spk.sig, 0#64⟩ =
          ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList) ++
            ([0x1a#8, 0x20#8] ++ (spk.priv.toList ++ ([0x22#8, 0x40#8] ++ spk.sig.toList))) by
        unfold signedRecordBytes SignedPreKeyRecordStructure.encode encodeProto3Fixed64Field
        dsimp only
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hu32 1 (by omega) (by omega),
          hbytes 2 _ 33 [0x12#8, 0x21#8] (by simp [djbKey]) (by decide) (by decide),
          hbytes 3 _ 32 [0x1a#8, 0x20#8] spk.priv.toList_length (by decide) (by decide),
          hbytes 4 _ 64 [0x22#8, 0x40#8] spk.sig.toList_length (by decide) (by decide)]
        simp [djbKey, pk, List.append_assoc]]
    have ⟨hlen, hp, htag, hmid⟩ := proto_mid_slices ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList)
      [0x1a#8, 0x20#8] spk.priv.toList ([0x22#8, 0x40#8] ++ spk.sig.toList) 37 2 32 (by simp) rfl spk.priv.toList_length
    simp only [Option.bind_eq_bind, Option.bind_some, hlen, List.length_append, List.length_cons, List.length_nil,
      List.Vector.toList_length, hp 0 (by decide), hp 1 (by decide), htag 0 (by decide), htag 1 (by decide), hmid]
    rfl
  · intro k hk
    set opkSk := clampScalar (toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
    set id := BitVec.ofNat 32 (k + 1)
    set pk := (keyPairOf W.C opkSk).publicKey.bytes
    unfold keygenPrivOneTimePreKeySk?
    rw [hlu
      (by
        unfold cliKeygenAllPaths
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩)))))
      (show (oneTimePreKeyFile id, oneTimeRecordBytes W.C id opkSk) ∈ _ by
        unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
        simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
        exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩))))),
      show oneTimeRecordBytes W.C id opkSk =
          ([0x08#8, BitVec.ofNat 8 (k + 1), 0x12#8, 0x21#8, 0x05#8] ++ pk.toList) ++
            ([0x1a#8, 0x20#8] ++ (opkSk.toList ++ [])) by
        unfold oneTimeRecordBytes PreKeyRecordStructure.encode
        dsimp only [id]
        rw [hu32 (k + 1) (by omega) (by omega),
          hbytes 2 _ 33 [0x12#8, 0x21#8] (by simp [djbKey]) (by decide) (by decide),
          hbytes 3 _ 32 [0x1a#8, 0x20#8] opkSk.toList_length (by decide) (by decide)]
        simp [djbKey, pk]]
    have ⟨hlen, hp, htag, hmid⟩ := proto_mid_slices
      ([0x08#8, BitVec.ofNat 8 (k + 1), 0x12#8, 0x21#8, 0x05#8] ++ pk.toList)
      [0x1a#8, 0x20#8] opkSk.toList [] 37 2 32 (by simp) rfl opkSk.toList_length
    simp only [Option.bind_eq_bind, Option.bind_some, hlen, List.length_nil,
      hp 0 (by decide), htag 0 (by decide), htag 1 (by decide), hmid]
    rfl
  · intro klr hklr
    have hts := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).2
    have hklr_eq : klr = ⟨klr.pub, klr.sec, klr.sig, 0#64⟩ := by
      cases klr
      simp_all
    unfold keygenPrivLastResortKyberSk?
    rw [hlu (by simp [cliKeygenAllPaths])
      (show (lastResortKyberPreKeyFile 1#32, kyberRecordBytes 1#32 ⟨klr.pub, klr.sec, klr.sig, 0#64⟩) ∈ _ by
        unfold encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
        rw [hklr, ← hklr_eq]
        simp),
      show kyberRecordBytes 1#32 ⟨klr.pub, klr.sec, klr.sig, 0#64⟩ =
          ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList) ++
            ([0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ (klr.sec.toList ++ ([0x22#8, 0x40#8] ++ klr.sig.toList))) by
        unfold kyberRecordBytes SignedPreKeyRecordStructure.encode encodeProto3Fixed64Field
        dsimp only
        rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hu32 1 (by omega) (by omega),
          hbytes 2 _ 1569 [0x12#8, 0xa1#8, 0x0c#8] (by simp [kyberKey]) (by decide) (by decide),
          hbytes 3 _ 3169 [0x1a#8, 0xe1#8, 0x18#8] (by simp) (by decide) (by decide),
          hbytes 4 _ 64 [0x22#8, 0x40#8] klr.sig.toList_length (by decide) (by decide)]
        simp [kyberKey, List.append_assoc]]
    have ⟨hlen, hp, htag, hmid⟩ := proto_mid_slices
      ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList)
      [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] klr.sec.toList ([0x22#8, 0x40#8] ++ klr.sig.toList)
      1574 4 3168 (by simp) rfl klr.sec.toList_length
    simp only [Option.bind_eq_bind, Option.bind_some, hlen, List.length_append, List.length_cons, List.length_nil,
      List.Vector.toList_length, hp 0 (by decide), hp 1 (by decide), htag 0 (by decide), htag 1 (by decide),
      htag 2 (by decide), htag 3 (by decide), hmid]
    rfl

/-! ## 2. Hop A0: Log projection (`cliPqxdhExpFlaggedWithKeygen` → `keygenCliExpCoinLogged`) -/

private abbrev KgLogM : Type → Type := WriterT (List Inputs) ProbComp

private def cliKeygenRunCoinLogged (run : CliRun) (i : Inputs) : CoinLogM (Option Outcome) :=
  liftM (pure (run i) : ProbComp (Option Outcome))

private def cliKeygenSendPure (run : CliRun) (s : KeygenCliPartyState)
    (m : List (BitVec 8)) (rs : BitVec 512) : KeygenCliPartyState × List (BitVec 8) :=
  match cliKeygenAfter s.bin.party s.paths (run (cliKeygenSendInp s m rs)) with
  | some (dir', recB, wire) =>
      ({ bin := { party := s.bin.party, bytes := recB, epochs := s.bin.epochs.send s.bin.party }
         paths := s.paths, dir := dir' }, wire)
  | none => (s, [])

private def cliKeygenRecvPure (run : CliRun) (s : KeygenCliPartyState)
    (c : List (BitVec 8)) (rc : BitVec 256) : Option (KeygenCliPartyState × Nat × Nat × List (BitVec 8)) :=
  (cliKeygenAfter s.bin.party s.paths (run (cliKeygenRecvInp s c rc))).map fun (dir', recB, pt) =>
    match (CryptoVerification.E2E.bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
    | some (.ok msg) =>
        let (t, ep') := s.bin.epochs.recv msg.senderRatchetKey
        ({ bin := { party := s.bin.party, bytes := recB, epochs := ep' }, paths := s.paths, dir := dir' }, t,
          msg.counter.toNat + 1, pt)
    | _ =>
        ({ bin := { party := s.bin.party, bytes := recB, epochs := s.bin.epochs },
           paths := s.paths, dir := dir' }, s.bin.epochs.epoch, 0, pt)

private def cliKeygenReceivePure (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState) (c : List (BitVec 8))
    (rc : BitVec 256) : Option (KeygenCliPartyState × Nat × Nat × Plain l) :=
  let call := fun _ : Unit => (cliKeygenRecvPure run s c rc).map fun x => (x.1, x.2.1, x.2.2.1,
    padOrTruncatePlain l x.2.2.2)
  if !cliKeygenLenOk c then none
  else match s.bin.party with
    | .A => if c.head? == some msgTypePreKey then none else call ()
    | .B =>
      match bhDecodePreKeyMsgE c with
      | some m =>
        if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then
          if c == msgTypePreKey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes then call () else none
        else if bhHdrOfPreKeyMsg m == hdr then call () else none
      | none =>
        if CryptoVerification.E2E.bhMalformedPreKeyForBob (!s.bin.bytes.isEmpty) hdr c then call ()
        else if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then none
        else if c.head? == some msgTypeWhisper then call ()
        else none

private def cliKeygenSchemePure (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (stA0 stB0 : KeygenCliPartyState) :
    SMSchemeR Unit KeygenCliPartyState (Plain l) (BitVec 512) (BitVec 256) Bytes where
  initA _ := stA0; initB _ := stB0
  send s m rs := cliKeygenSendPure run s m.toList rs
  receive s c rc := cliKeygenReceivePure run l regIdA hdr s c rc

private def keygenRunStdSMCoinLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l) (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes) (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    KeygenCliDrvMT S l CoinLogM ((cliGameSmSpec l (BitVec 512)).Range q) := do
  let scheme := smSchemeCoinLogged (cliKeygenSchemePure run l bi.regIdA bi.hdr (gs.st .A) (gs.st .B))
  let cfg := cliKeygenConfigSpkS (Msg := Plain l) decT encT
  let gsIn : GameState KeygenCliPartyState (Plain l) Bytes := match q with
    | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
    | _ => gs
  let (r, gsOut) ← StateT.lift (StateT.lift ((cliOracleImplRM KeygenCliPartyState.bin scheme (2 +
    1) qep cfg q).run gsIn))
  let gs' : GameState KeygenCliPartyState (Plain l) Bytes := match q, r with
    | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _) =>
        match gsIn.inTransit .A c with
        | some rMatched => { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
        | none => { gsOut with trans := gs.trans }
    | .inl (.inl (.inr (.B, _))), _ => { gsOut with trans := gs.trans }
    | _, _ => gsOut
  set { ds with insts := ds.insts.set i { bi with gs := some gs' }, instMeta := ds.instMeta.set i (keygenMetaAfterSM ds bi im q r) }
  return r

private def keygenStepLocalSMCoinLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l) (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes) :
    (q : (cliGameSmSpec l (BitVec 512)).Domain) → KeygenCliDrvMT S l CoinLogM ((cliGameSmSpec l (BitVec 512)).Range q)
  | .inl (.inl (.inr (.A, c))) => do
      if (bhDecodePreKeyMsgE c).isSome then return none
      else keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs (.inl (.inl (.inr (.A, c))))
  | .inl (.inr (.A, c)) => do
      if c.head? == some msgTypePreKey then return none
      else keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs (.inl (.inr (.A, c)))
  | .inl (.inl (.inr (.B, c))) => do
      if (bhPartneredInnerBytes im.bobAccepted bi.regIdA bi.hdr c).isNone then return none
      else keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs (.inl (.inl (.inr (.B, c))))
  | .inl (.inr (.B, c)) => do
      if CryptoVerification.E2E.bhMalformedPreKeyForBob im.bobAccepted bi.hdr c then
        let r ← keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
        return match r with | some .rejected => none | _ => r
      else if !im.bobAccepted then return none
      else if (bhPartneredInnerBytes true bi.regIdA bi.hdr c).isNone ||
          bhPartneredInTransitA true bi.regIdA bi.hdr c gs then return none
      else keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
  | q => keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs q

private def keygenDrvSMCoinLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l CoinLogM)) :
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KeygenCliDrvMT S l CoinLogM) := QueryImpl.mk fun ⟨i, q⟩ => do
  let ds ← get
  if !keygenDrvInstClean ds i then return bhSmDefaultWithSpqr q
  else match ds.insts[i]?, ds.instMeta[i]? with
    | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && keygenInstIkACorrupted ds bi then
          set { ds with instMeta := ds.instMeta.set i { im with bobAccepted := true, ikACorrAtAccept := true } }
          return bhSmDefaultWithSpqr q
        else match bi.gs with
          | some gs => keygenStepLocalSMCoinLogged S l run qep decT encT ds i bi im gs q
          | none =>
              let r ← ext q
              set { ds with instMeta := ds.instMeta.set i (keygenMetaAfterSM ds bi im q r) }
              return r
    | _, _ => return bhSmDefaultWithSpqr q

private def keygenDrvImplCoinLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l CoinLogM) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l CoinLogM) +
    cliDrvKeygenKiM S l P (cliKeygenRunCoinLogged run) +
    cliDrvCtlKeygenM S l P (cliKeygenRunCoinLogged run) mode +
    keygenDrvSMCoinLogged S l run qep decT encT (liftQueryImplStateT2 (n := CoinLogM) ext)

def keygenCliExpCoinLogged (S : SignalPqxdh.Setup) (run : CliRun)
    (M : CryptoVerification.E2E.MathPqxdhOracles)
    (W : CryptoVerification.E2E.PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (keygenDrvImplCoinLogged S l P run qep decT encT bhNoExtWithSpqr
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
    if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)

private def kgMapLogW {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : WriterT (List ω₁) ProbComp α) : WriterT (List ω₂) ProbComp α :=
  WriterT.mk (Prod.map id φ <$> m.run)

private theorem kgMapLogW_pure {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (a : α) :
    kgMapLogW φ (pure a) = pure a := by
  show (kgMapLogW φ (pure a)).run = (pure a : WriterT (List ω₂) ProbComp α).run
  simp [kgMapLogW, hnil]

private theorem kgMapLogW_bind {ω₁ ω₂ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : WriterT (List ω₁) ProbComp α) (k : α → WriterT (List ω₁) ProbComp β) :
    kgMapLogW φ (m >>= k) = kgMapLogW φ m >>= fun a => kgMapLogW φ (k a) := by
  show (kgMapLogW φ (m >>= k)).run = (kgMapLogW φ m >>= fun a => kgMapLogW φ (k a)).run
  simp [kgMapLogW, map_eq_bind_pure_comp, bind_assoc, happ]

private theorem kgMapLogW_liftM {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (c : ProbComp α) :
    kgMapLogW φ (liftM c) = liftM c := by
  show (kgMapLogW φ (liftM c)).run = (liftM c : WriterT (List ω₂) ProbComp α).run
  dsimp [kgMapLogW, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp [Functor.map_map, hnil]

private def kgMapLogS1 {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α) : StateT σ (WriterT (List ω₂) ProbComp) α :=
  fun s => kgMapLogW φ (m.run s)

private theorem kgMapLogS1_pure {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (a : α) :
    kgMapLogS1 φ (pure a : StateT σ (WriterT (List ω₁) ProbComp) α) = pure a := funext fun _ => kgMapLogW_pure φ hnil _

private theorem kgMapLogS1_bind {ω₁ ω₂ σ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α) (k : α → StateT σ (WriterT (List ω₁) ProbComp) β) :
    kgMapLogS1 φ (m >>= k) = kgMapLogS1 φ m >>= fun a => kgMapLogS1 φ (k a) :=
  funext fun s => kgMapLogW_bind φ happ (m.run s) fun x => (k x.1).run x.2

private theorem kgMapLogS1_lift {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = []) (m : WriterT (List ω₁) ProbComp α) :
    kgMapLogS1 φ (StateT.lift m : StateT σ (WriterT (List ω₁) ProbComp) α) = StateT.lift (kgMapLogW φ m) :=
  funext fun s => by
    change kgMapLogW φ (m >>= fun a => pure (a, s)) = (kgMapLogW φ m >>= fun a => pure (a, s))
    rw [kgMapLogW_bind φ happ]
    exact congrArg (kgMapLogW φ m >>= ·) (funext fun a => kgMapLogW_pure φ hnil _)

private abbrev LogEq2 {σ₁ σ₂ α : Type}
    (m₁ : StateT σ₁ (StateT σ₂ KgLogM) α) (m₂ : StateT σ₁ (StateT σ₂ CoinLogM) α) : Prop :=
  (fun s₁ => kgMapLogS1 sendTapesOfInputs (m₁.run s₁)) =
    (fun s₁ => kgMapLogS1 (List.map coinBytes) (m₂.run s₁))

private theorem logEq2_of_pure {σ₁ σ₂ α : Type} (f : σ₁ → σ₂ → (α × σ₁) × σ₂) :
    LogEq2 (fun s₁ s₂ => pure (f s₁ s₂)) (fun s₁ s₂ => pure (f s₁ s₂)) :=
  funext fun _ => funext fun _ =>
    (kgMapLogW_pure sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (kgMapLogW_pure (List.map coinBytes) List.map_nil _).symm

private theorem logEq2_bind {σ₁ σ₂ α β : Type} {m₁ : StateT σ₁ (StateT σ₂ KgLogM) α}
    {m₂ : StateT σ₁ (StateT σ₂ CoinLogM) α}
    {k₁ : α → StateT σ₁ (StateT σ₂ KgLogM) β} {k₂ : α → StateT σ₁ (StateT σ₂ CoinLogM) β}
    (hm : LogEq2 m₁ m₂) (hk : ∀ a, LogEq2 (k₁ a) (k₂ a)) :
    LogEq2 (m₁ >>= k₁) (m₂ >>= k₂) := by
  funext s₁
  change kgMapLogS1 sendTapesOfInputs (m₁.run s₁ >>= fun x => (k₁ x.1).run x.2) =
    kgMapLogS1 (List.map coinBytes) (m₂.run s₁ >>= fun x => (k₂ x.1).run x.2)
  rw [kgMapLogS1_bind sendTapesOfInputs sendTapesOfInputs_append,
    kgMapLogS1_bind (List.map coinBytes) (fun _ _ => List.map_append), congrFun hm s₁]
  exact congrArg _ (funext fun x => congrFun (hk x.1) x.2)

private theorem logEq2_lift1 {σ₁ σ₂ α : Type} {m₁ : StateT σ₂ KgLogM α} {m₂ : StateT σ₂ CoinLogM α}
    (h : kgMapLogS1 sendTapesOfInputs m₁ = kgMapLogS1 (List.map coinBytes) m₂) :
    LogEq2 (StateT.lift m₁ : StateT σ₁ (StateT σ₂ KgLogM) α)
      (StateT.lift m₂ : StateT σ₁ (StateT σ₂ CoinLogM) α) := by
  funext s₁
  change kgMapLogS1 sendTapesOfInputs (m₁ >>= fun a => pure (a, s₁)) =
    kgMapLogS1 (List.map coinBytes) (m₂ >>= fun a => pure (a, s₁))
  rw [kgMapLogS1_bind sendTapesOfInputs sendTapesOfInputs_append,
    kgMapLogS1_bind (List.map coinBytes) (fun _ _ => List.map_append), h]
  exact congrArg _ (funext fun a =>
    (kgMapLogS1_pure sendTapesOfInputs sendTapesOfInputs_nil (a, s₁)).trans
      (kgMapLogS1_pure (List.map coinBytes) List.map_nil (a, s₁)).symm)

private theorem logEq2_lift2 {σ₁ σ₂ α : Type} {m₁ : KgLogM α} {m₂ : CoinLogM α}
    (h : kgMapLogW sendTapesOfInputs m₁ = kgMapLogW (List.map coinBytes) m₂) :
    LogEq2 (StateT.lift (StateT.lift m₁) : StateT σ₁ (StateT σ₂ KgLogM) α)
      (StateT.lift (StateT.lift m₂) : StateT σ₁ (StateT σ₂ CoinLogM) α) :=
  logEq2_lift1 (by
    rw [kgMapLogS1_lift sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
      kgMapLogS1_lift (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil, h])

private theorem logEq2_lift_prob {σ₁ σ₂ α : Type} (c : ProbComp α) :
    LogEq2 (StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ KgLogM) α)
      (StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ CoinLogM) α) :=
  logEq2_lift2 ((kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil c).trans
    (kgMapLogW_liftM (List.map coinBytes) List.map_nil c).symm)

private theorem logEq2_lift_stateT {σ₁ σ₂ α : Type} (x : StateT σ₂ ProbComp α) :
    LogEq2 (StateT.lift (liftStateT (n := KgLogM) x) : StateT σ₁ (StateT σ₂ KgLogM) α)
      (StateT.lift (liftStateT (n := CoinLogM) x) : StateT σ₁ (StateT σ₂ CoinLogM) α) :=
  logEq2_lift1 (funext fun s => (kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil (x s)).trans
    (kgMapLogW_liftM (List.map coinBytes) List.map_nil (x s)).symm)

private theorem logEq2_pure {σ₁ σ₂ α : Type} (a : α) :
    LogEq2 (pure a : StateT σ₁ (StateT σ₂ KgLogM) α) (pure a : StateT σ₁ (StateT σ₂ CoinLogM) α) :=
  logEq2_of_pure fun s₁ s₂ => ((a, s₁), s₂)

private theorem logEq2_ite {σ₁ σ₂ α : Type} {c : Prop} [Decidable c]
    {a₁ b₁ : StateT σ₁ (StateT σ₂ KgLogM) α} {a₂ b₂ : StateT σ₁ (StateT σ₂ CoinLogM) α}
    (ht : LogEq2 a₁ a₂) (he : LogEq2 b₁ b₂) :
    LogEq2 (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact ht
  · simp only [hc, ↓reduceIte]
    exact he

private theorem logEq2_mod_pure {σ₁ σ₂ α β : Type} {m₁ : StateT σ₁ (StateT σ₂ KgLogM) α}
    {m₂ : StateT σ₁ (StateT σ₂ CoinLogM) α} (hm : LogEq2 m₁ m₂) (f : α → σ₁ → σ₁) (g : α → β) :
    LogEq2 (m₁ >>= fun a => modify (f a) >>= fun _ => pure (g a))
      (m₂ >>= fun a => modify (f a) >>= fun _ => pure (g a)) :=
  logEq2_bind hm fun a => logEq2_bind (logEq2_of_pure fun s₁ s₂ => ((PUnit.unit, f a s₁), s₂)) fun _ =>
    logEq2_pure (g a)

private theorem logEq2_guard_mod {σ₁ σ₂ α : Type} (g : σ₁ → Bool) (dflt : α)
    {m₁ : StateT σ₁ (StateT σ₂ KgLogM) α} {m₂ : StateT σ₁ (StateT σ₂ CoinLogM) α}
    (hm : LogEq2 m₁ m₂) (f : α → σ₁ → σ₁) :
    LogEq2 (get >>= fun s => if g s then pure dflt else m₁ >>= fun r => modify (f r) >>= fun _ => pure r)
      (get >>= fun s => if g s then pure dflt else m₂ >>= fun r => modify (f r) >>= fun _ => pure r) :=
  logEq2_bind (logEq2_of_pure fun s₁ s₂ => ((s₁, s₁), s₂)) fun s => by
    cases g s
    · exact logEq2_mod_pure hm f id
    · exact logEq2_pure dflt

private def kgMapLogScheme {ω₁ ω₂ Key St Msg Coins RCoins C : Type} (φ : List ω₁ → List ω₂)
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C) :
    SMSchemeRM (WriterT (List ω₂) ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send s m rs := kgMapLogW φ (sm.send s m rs)
  receive s c rc := kgMapLogW φ (sm.receive s c rc)

private theorem kgMapLogS1_cliOracleImplRM {ω₁ ω₂ Key St' St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (φ : List ω₁ → List ω₂) (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (proj : St' → St) (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St' Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C) (q : (CryptoGames.SM.spec St Msg Coins C).Domain) :
    kgMapLogS1 φ (cliOracleImplRM proj sm Δ qep cfg q) = cliOracleImplRM proj (kgMapLogScheme φ sm) Δ qep cfg q := by
  have hget : ∀ {σ : Type}, kgMapLogS1 φ (get : StateT σ (WriterT (List ω₁) ProbComp) σ) = get :=
    funext fun _ => kgMapLogW_pure φ hnil _
  have hset : ∀ {σ : Type} (s' : σ), kgMapLogS1 φ (set s' : StateT σ (WriterT (List ω₁) ProbComp) PUnit) = set s' :=
    fun _ => funext fun _ => kgMapLogW_pure φ hnil _
  have hset_pure : ∀ {σ α : Type} (s' : σ) (a : α),
      kgMapLogS1 φ (set s' >>= fun _ => pure a : StateT σ (WriterT (List ω₁) ProbComp) α) =
        (set s' >>= fun _ => pure a : StateT σ (WriterT (List ω₂) ProbComp) α) := fun s' a => by
    rw [kgMapLogS1_bind φ happ, hset]
    exact congrArg _ (funext fun _ => kgMapLogS1_pure φ hnil a)
  rcases q with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | q₅)
  · change kgMapLogS1 φ (transmitRM sm Δ qep cfg (P, m, r)) = transmitRM (kgMapLogScheme φ sm) Δ qep cfg (P, m, r)
    unfold transmitRM
    simp only [kgMapLogS1_bind φ happ, hget]
    refine congrArg _ (funext fun s => ?_)
    split_ifs
    any_goals exact kgMapLogS1_pure φ hnil _
    simp only [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil, kgMapLogW_liftM φ hnil]
    refine congrArg _ (funext fun ⟨_, bad⟩ => ?_)
    cases s.epMgmt Δ qep P bad
    · exact kgMapLogS1_pure φ hnil _
    · rw [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil]
      exact congrArg _ (funext fun _ => hset_pure _ _)
  · change kgMapLogS1 φ (challRM sm Δ qep cfg (P, m₀, m₁, r)) = challRM (kgMapLogScheme φ sm) Δ qep cfg (P, m₀, m₁, r)
    unfold challRM
    simp only [kgMapLogS1_bind φ happ, hget]
    refine congrArg _ (funext fun s => ?_)
    split_ifs
    any_goals exact kgMapLogS1_pure φ hnil _
    all_goals
      simp only [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil, kgMapLogW_liftM φ hnil]
      refine congrArg _ (funext fun ⟨_, bad⟩ => ?_)
      cases s.epMgmt Δ qep P bad with
      | none => exact kgMapLogS1_pure φ hnil _
      | some s₁ =>
          dsimp only
          split_ifs
          · exact kgMapLogS1_pure φ hnil _
          · rw [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil]
            exact congrArg _ (funext fun _ => hset_pure _ _)
  · change kgMapLogS1 φ (deliverRM sm cfg (P, c)) = deliverRM (kgMapLogScheme φ sm) cfg (P, c)
    unfold deliverRM
    simp only [kgMapLogS1_bind φ happ, hget]
    refine congrArg _ (funext fun s => ?_)
    split_ifs
    · exact kgMapLogS1_pure φ hnil _
    cases s.inTransit P.other c
    · exact kgMapLogS1_pure φ hnil _
    · simp only [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil, kgMapLogW_liftM φ hnil, kgMapLogScheme]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun out => ?_))
      cases out with
      | none =>
          dsimp only
          split_ifs
          · exact hset_pure _ _
          · exact kgMapLogS1_pure φ hnil _
      | some _ =>
          dsimp only
          split_ifs
          all_goals exact hset_pure _ _
  · change kgMapLogS1 φ (injectRM sm Δ qep cfg (P, c)) = injectRM (kgMapLogScheme φ sm) Δ qep cfg (P, c)
    unfold injectRM
    simp only [kgMapLogS1_bind φ happ, hget]
    refine congrArg _ (funext fun s => ?_)
    split_ifs
    · exact kgMapLogS1_pure φ hnil _
    simp only [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil, kgMapLogW_liftM φ hnil, kgMapLogScheme]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun out => ?_))
    cases out
    · exact kgMapLogS1_pure φ hnil _
    · dsimp only
      split_ifs
      any_goals exact kgMapLogS1_pure φ hnil _
      all_goals exact hset_pure _ _
  · exact funext fun s => kgMapLogW_liftM φ hnil _

private theorem kgMapLogW_runLogged_of_empty (run : CliRun) (inp : Inputs) (hempty : sendTapesOfInputs [inp] = []) :
    kgMapLogW sendTapesOfInputs (cliKeygenRunLogged run inp) =
      kgMapLogW (List.map coinBytes) (cliKeygenRunCoinLogged run inp) := by
  show (kgMapLogW sendTapesOfInputs (cliKeygenRunLogged run inp)).run =
    (kgMapLogW (List.map coinBytes) (cliKeygenRunCoinLogged run inp)).run
  dsimp [kgMapLogW, cliKeygenRunLogged, cliKeygenRunCoinLogged, liftM, monadLift, MonadLiftT.monadLift,
    MonadLift.monadLift, WriterT.liftTell]
  simp [hempty]

private theorem kgMapLogScheme_cliKeygenSchemeM_eq (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (stA0 stB0 : KeygenCliPartyState) :
    kgMapLogScheme sendTapesOfInputs (cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA0 stB0) =
      kgMapLogScheme (List.map coinBytes) (smSchemeCoinLogged (cliKeygenSchemePure run l regIdA hdr stA0 stB0)) := by
  unfold kgMapLogScheme
  dsimp only [cliKeygenSchemeM, smSchemeCoinLogged, cliKeygenSchemePure]
  congr 1
  · funext s m rs
    show (kgMapLogW sendTapesOfInputs (cliKeygenSendM (cliKeygenRunLogged run) s m.toList rs)).run =
      (kgMapLogW (List.map coinBytes) (MonadWriter.tell [rs] >>= fun _ =>
        pure (cliKeygenSendPure run s m.toList rs))).run
    simp [kgMapLogW, cliKeygenSendM, cliKeygenSendPure, cliKeygenRunLogged,
      sendTapesOfInputs, cliCoinsTape?, cliKeygenSendInp, cliKeygenDirInputs, coinBytes_length]
    rfl
  · funext s c rc
    show (kgMapLogW sendTapesOfInputs (cliKeygenReceiveM (cliKeygenRunLogged run) l regIdA hdr s c rc)).run =
      (kgMapLogW (List.map coinBytes) (pure (cliKeygenReceivePure run l regIdA hdr s c rc))).run
    have hrecv : (kgMapLogW sendTapesOfInputs
        ((fun r => r.map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) <$>
          cliKeygenRecvM (cliKeygenRunLogged run) s c rc)).run =
        (kgMapLogW (List.map coinBytes)
          (pure ((cliKeygenRecvPure run s c rc).map fun x =>
            (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)))).run := by
      simp [kgMapLogW, cliKeygenRecvM, cliKeygenRecvPure, cliKeygenRunLogged,
        sendTapesOfInputs, cliCoinsTape?, cliKeygenRecvInp, cliKeygenDirInputs, keyToBytes32]
      rfl
    have hnone : (kgMapLogW sendTapesOfInputs
          (pure none : KgLogM (Option (KeygenCliPartyState × ℕ × ℕ × Plain l)))).run =
        (kgMapLogW (List.map coinBytes)
          (pure none : CoinLogM (Option (KeygenCliPartyState × ℕ × ℕ × Plain l)))).run := by
      simp [kgMapLogW]
    dsimp only [cliKeygenReceiveM, cliKeygenReceivePure]
    split
    · exact hnone
    cases s.bin.party with
    | A =>
        dsimp only
        split
        · exact hnone
        · exact hrecv
    | B =>
        dsimp only
        cases bhDecodePreKeyMsgE c
        all_goals
          dsimp only
          split_ifs
          any_goals exact hrecv
          all_goals exact hnone

private theorem kgMapLogS2_cliDrvSMKeygenM_eq (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (q : (cliGameDrSpec l (BitVec 512)).Domain) :
    LogEq2 (cliDrvSMKeygenM S l (cliKeygenRunLogged run) qep decT encT (liftQueryImplStateT2 (n := KgLogM) ext) q)
      (keygenDrvSMCoinLogged S l run qep decT encT (liftQueryImplStateT2 (n := CoinLogM) ext) q) := by
  rcases q with ⟨i, sq⟩
  dsimp only [cliDrvSMKeygenM, keygenDrvSMCoinLogged]
  refine logEq2_bind (logEq2_of_pure fun s₁ s₂ => ((s₁, s₁), s₂)) fun ds => ?_
  split_ifs
  · exact logEq2_pure _
  cases ds.insts[i]? with
  | none => exact logEq2_pure _
  | some bi =>
      cases ds.instMeta[i]? with
      | none => exact logEq2_pure _
      | some im =>
          dsimp only
          split_ifs
          · exact logEq2_bind (logEq2_of_pure fun _ s₂ => ((PUnit.unit, _), s₂)) fun _ => logEq2_pure _
          · cases bi.gs with
            | none =>
                exact logEq2_bind
                  (funext fun _ => funext fun _ =>
                    (kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil _).trans
                      (kgMapLogW_liftM (List.map coinBytes) List.map_nil _).symm)
                  fun _ => logEq2_bind (logEq2_of_pure fun _ s₂ => ((PUnit.unit, _), s₂)) fun _ => logEq2_pure _
            | some gs =>
                have hstd : ∀ q', LogEq2
                    (cliRunStdSMKeygenM S l (cliKeygenRunLogged run) qep decT encT
                      ds i bi im gs q')
                    (keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs q') := fun q' => by
                  unfold cliRunStdSMKeygenM keygenRunStdSMCoinLogged
                  refine logEq2_bind (logEq2_lift2 ?_) fun ⟨_, _⟩ =>
                    logEq2_bind (logEq2_of_pure fun _ s₂ => ((PUnit.unit, _), s₂)) fun _ => logEq2_pure _
                  change (kgMapLogS1 sendTapesOfInputs _).run _ = (kgMapLogS1 (List.map coinBytes) _).run _
                  rw [kgMapLogS1_cliOracleImplRM sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
                    kgMapLogS1_cliOracleImplRM (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil,
                    kgMapLogScheme_cliKeygenSchemeM_eq]
                  rfl
                dsimp only
                rcases sq with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _
                all_goals try exact hstd _
                · cases p
                  all_goals
                    dsimp only [cliStepLocalSMKeygenM, keygenStepLocalSMCoinLogged]
                    split_ifs
                    · exact logEq2_pure _
                    · exact hstd _
                · cases p with
                  | A =>
                      dsimp only [cliStepLocalSMKeygenM, keygenStepLocalSMCoinLogged]
                      split_ifs
                      · exact logEq2_pure _
                      · exact hstd _
                  | B =>
                      dsimp only [cliStepLocalSMKeygenM, keygenStepLocalSMCoinLogged]
                      split_ifs
                      · exact logEq2_bind (hstd _) fun _ => logEq2_pure _
                      · exact logEq2_pure _
                      · exact logEq2_pure _
                      · exact hstd _

private theorem kgMapLogS2_cliDrvKeygenAccept_eq (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : SignalPqxdh.HandshakeHdr) :
    (∀ o : Fin S.N_opk,
      LogEq2 (cliDrvKeygenAcceptOpkM (M := KgLogM) S (l := l) P k j o hdr)
        (cliDrvKeygenAcceptOpkM (M := CoinLogM) S (l := l) P k j o hdr)) ∧
    (∀ rIdx : Fin S.N_no_opk,
      LogEq2 (cliDrvKeygenAcceptNoOpkM (M := KgLogM) S (l := l) P k j rIdx hdr)
        (cliDrvKeygenAcceptNoOpkM (M := CoinLogM) S (l := l) P k j rIdx hdr)) := by
  have hlget : LogEq2 (StateT.lift get : KeygenCliDrvMT S l KgLogM _)
      (StateT.lift get : KeygenCliDrvMT S l CoinLogM _) := logEq2_of_pure fun s₁ s₂ => ((s₂, s₁), s₂)
  have hlset : ∀ st', LogEq2 (StateT.lift (set st') : KeygenCliDrvMT S l KgLogM PUnit)
      (StateT.lift (set st') : KeygenCliDrvMT S l CoinLogM PUnit) := fun st' =>
    logEq2_of_pure fun s₁ _ => ((PUnit.unit, s₁), st')
  constructor
  · intro o
    unfold cliDrvKeygenAcceptOpkM
    refine logEq2_bind hlget fun st =>
      logEq2_ite (logEq2_pure _) (logEq2_ite (logEq2_pure _) (logEq2_ite (logEq2_pure _) ?_))
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact logEq2_pure _
    | some pe =>
        rcases pe with ⟨_, _⟩
        cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => exact logEq2_pure _
        | some sb =>
            rcases sb with ⟨_, _⟩
            cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => exact logEq2_pure _
            | some oe =>
                rcases oe with ⟨_, _⟩
                dsimp only
                refine logEq2_ite (logEq2_pure _) ?_
                cases SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
                  hdr.ekAPk
                dsimp only
                cases SignalPqxdh.Model.acceptKeys P _
                · exact logEq2_pure _
                cases P.kemDecaps _ hdr.kemCt
                · exact logEq2_pure _
                dsimp only
                refine logEq2_bind (logEq2_lift_prob _) fun ⟨_, _⟩ => ?_
                cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk
                all_goals exact logEq2_bind (hlset _) fun _ => logEq2_bind (logEq2_lift_stateT _) fun _ => logEq2_pure _
  · intro rIdx
    unfold cliDrvKeygenAcceptNoOpkM
    refine logEq2_bind hlget fun st =>
      logEq2_ite (logEq2_pure _) (logEq2_ite (logEq2_pure _) (logEq2_ite (logEq2_pure _) ?_))
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact logEq2_pure _
    | some pe =>
        rcases pe with ⟨_, _⟩
        cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => exact logEq2_pure _
        | some sb =>
            rcases sb with ⟨_, _⟩
            dsimp only
            cases SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
              hdr.ekAPk
            dsimp only
            cases SignalPqxdh.Model.acceptKeys P _
            · exact logEq2_pure _
            cases P.kemDecaps _ hdr.kemCt
            · exact logEq2_pure _
            dsimp only
            refine logEq2_bind (logEq2_lift_prob _) fun ⟨_, _⟩ => ?_
            cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk
            all_goals exact logEq2_bind (hlset _) fun _ => logEq2_bind (logEq2_lift_stateT _) fun _ => logEq2_pure _

private theorem kgMapLogS2_cliDrvKeygenKiM_eq (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (q : SignalPqxdh.KeyIndQuery S) :
    LogEq2 (cliDrvKeygenKiM S l P (cliKeygenRunLogged run) q)
      (cliDrvKeygenKiM S l P (cliKeygenRunCoinLogged run) q) := by
  have hget : LogEq2 (get : KeygenCliDrvMT S l KgLogM _) (get : KeygenCliDrvMT S l CoinLogM _) :=
    logEq2_of_pure fun s₁ s₂ => ((s₁, s₁), s₂)
  have hlget : LogEq2 (StateT.lift get : KeygenCliDrvMT S l KgLogM _)
      (StateT.lift get : KeygenCliDrvMT S l CoinLogM _) := logEq2_of_pure fun s₁ s₂ => ((s₂, s₁), s₂)
  have hlset : ∀ st', LogEq2 (StateT.lift (set st') : KeygenCliDrvMT S l KgLogM PUnit)
      (StateT.lift (set st') : KeygenCliDrvMT S l CoinLogM PUnit) := fun st' =>
    logEq2_of_pure fun s₁ _ => ((PUnit.unit, s₁), st')
  have hset_mod : ∀ (st' : SignalPqxdh.KeyIndState S) (f : KeygenCliDriverState S l → KeygenCliDriverState S l)
      (r : SignalPqxdh.KeyIndResponse),
      LogEq2 (StateT.lift (set st') >>= fun _ => modify f >>= fun _ => pure r : KeygenCliDrvMT S l KgLogM _)
        (StateT.lift (set st') >>= fun _ => modify f >>= fun _ => pure r : KeygenCliDrvMT S l CoinLogM _) :=
    fun st' f r => logEq2_mod_pure (hlset st') (fun _ => f) (fun _ => r)
  cases q with
  | testSession _ | revealDhSecrets => exact logEq2_pure _
  | initPrin u =>
      dsimp only [cliDrvKeygenKiM]
      refine logEq2_bind hlget fun _ => ?_
      split_ifs
      · exact logEq2_pure _
      have hlen : ¬ cliKeygenTapeLen S.N_opk = 64 := by
        unfold cliKeygenTapeLen
        omega
      refine logEq2_bind (logEq2_lift_prob _) fun _ =>
        logEq2_bind (logEq2_lift2 (kgMapLogW_runLogged_of_empty run _
          (by simp [sendTapesOfInputs, cliCoinsTape?, cliKeygenInputs, hlen]))) fun _ => ?_
      repeat
        split
        all_goals try exact logEq2_pure _
      exact hset_mod _ _ _
  | genSPK _ _ | genOPK _ _ _ =>
      dsimp only [cliDrvKeygenKiM]
      refine logEq2_bind hlget fun _ => ?_
      repeat
        split
        all_goals try exact logEq2_pure _
      refine logEq2_bind hget fun _ => ?_
      repeat
        split
        all_goals try exact logEq2_pure _
      exact hset_mod _ _ _
  | initiateOPK u _ bnd | initiateNoOPK u _ bnd =>
      refine logEq2_guard_mod _ _ ?_ _
      unfold cliDrvKeygenInitiateM
      refine logEq2_bind hlget fun st => logEq2_ite (logEq2_pure _) ?_
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact logEq2_pure _
      | some pe =>
          rcases pe with ⟨_, _⟩
          dsimp only
          refine logEq2_ite (logEq2_pure _) (logEq2_ite (logEq2_pure _) (logEq2_bind (logEq2_lift_prob _) fun t_init =>
            logEq2_ite (logEq2_pure _) ?_))
          cases P.kemEncaps bnd.pqspkB (tapeKemCoins t_init) with
          | none => exact logEq2_pure _
          | some kp =>
              rcases kp with ⟨_, _⟩
              dsimp only
              refine logEq2_bind (logEq2_lift_prob _) fun x => ?_
              rcases x with ⟨_, _⟩
              dsimp only
              cases SignalPqxdh.checkBundleProvenance P st.principals st.spkBundles st.opkEntries bnd
              dsimp only
              cases SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _
              · refine logEq2_bind (logEq2_lift_prob _) fun _ => ?_
                cases SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB
                all_goals exact hset_mod _ _ _
              · refine logEq2_bind (logEq2_pure _) fun _ => ?_
                cases SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB
                all_goals exact hset_mod _ _ _
  | acceptOPK k j o hdr =>
      exact logEq2_guard_mod _ _ ((kgMapLogS2_cliDrvKeygenAccept_eq S l P k j hdr).1 o) _
  | acceptNoOPK k j rIdx hdr =>
      exact logEq2_guard_mod _ _ ((kgMapLogS2_cliDrvKeygenAccept_eq S l P k j hdr).2 rIdx) _
  | roQuery _ =>
      dsimp only [cliDrvKeygenKiM]
      exact logEq2_bind hlget fun _ => logEq2_bind (logEq2_lift_prob _) fun ⟨_, _⟩ =>
        logEq2_bind (hlset _) fun _ => logEq2_pure _
  | corruptIK _ =>
      exact logEq2_guard_mod _ _ (logEq2_lift_stateT _) _
  | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
      dsimp only [cliDrvKeygenKiM]
      exact logEq2_mod_pure (logEq2_lift_stateT _) _ _

private theorem kgMapLogS2_cliDrvImplKeygenM_eq (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    LogEq2 (cliDrvImplKeygenM S l P (cliKeygenRunLogged run) qep decT encT
        (liftQueryImplStateT2 (n := KgLogM) ext) mode t)
      (keygenDrvImplCoinLogged S l P run qep decT encT ext mode t) := by
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · change LogEq2 (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l KgLogM)) t_unif)
      (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l CoinLogM)) t_unif)
    rw [QueryImpl.liftTarget_apply, QueryImpl.liftTarget_apply]
    exact logEq2_lift_prob _
  · exact kgMapLogS2_cliDrvKeygenKiM_eq S l P run t_ki
  · cases t_ctl with
    | startDR sid =>
        dsimp only [cliDrvImplKeygenM, keygenDrvImplCoinLogged, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
          cliDrvCtlKeygenM]
        unfold cliDrvKeygenStartM
        refine logEq2_bind (logEq2_of_pure fun s₁ s₂ => ((s₁, s₁), s₂)) fun _ => ?_
        split
        swap
        · exact logEq2_pure _
        refine logEq2_bind (logEq2_of_pure fun s₁ s₂ => ((s₂, s₁), s₂)) fun _ =>
          logEq2_bind (logEq2_lift_prob _) fun ⟨_, _⟩ => ?_
        split
        swap
        · exact logEq2_pure _
        refine logEq2_bind (logEq2_lift_prob _) fun ⟨_, _⟩ => ?_
        split
        swap
        · exact logEq2_pure _
        refine logEq2_bind (logEq2_lift_prob _) fun _ => ?_
        repeat
          split
          all_goals try exact logEq2_pure _
        all_goals
          dsimp only
          split_ifs
          all_goals try exact logEq2_pure _
        all_goals
          repeat
            split
            all_goals try exact logEq2_pure _
        all_goals
          refine logEq2_bind (logEq2_lift2 ?_) fun _ => ?_
          · unfold cliKeygenInitM
            have hmapW : ∀ {ω₁ ω₂ α β : Type} (φ : List ω₁ → List ω₂) (f : α → β)
                (m : WriterT (List ω₁) ProbComp α), kgMapLogW φ (f <$> m) = f <$> kgMapLogW φ m := fun φ f m => by
              show (kgMapLogW φ (f <$> m)).run = (f <$> kgMapLogW φ m).run
              simp [kgMapLogW, Functor.map_map]
            rw [hmapW, hmapW, kgMapLogW_runLogged_of_empty run _
              (by simp [sendTapesOfInputs, cliCoinsTape?, cliKeygenInitInp, cliKeygenDirInputs,
                initiateTapeLen])]
          · split
            · exact logEq2_bind (logEq2_of_pure fun s₁ _ => ((PUnit.unit, s₁), _)) fun _ =>
                logEq2_bind (logEq2_of_pure fun _ s₂ => ((PUnit.unit, _), s₂)) fun _ => logEq2_pure _
            · exact logEq2_pure _
  · exact kgMapLogS2_cliDrvSMKeygenM_eq S l run qep decT encT ext t_sm

private theorem hopA0_flagged_core (S : SignalPqxdh.Setup) {l : Nat}
    (fresh : SignalPqxdh.KeyIndState S → Bool)
    (impl₁ : Bool → QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l KgLogM))
    (impl₂ : Bool → QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l CoinLogM))
    (himpl : ∀ b t, LogEq2 (impl₁ b t) (impl₂ b t))
    (A : CliGameAdversary S l (BitVec 512)) :
    (kgMapLogW sendTapesOfInputs (do
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ← (((simulateQ (impl₁ b) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
        if !fresh st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || keygenDriverSomeInstanceWon ds b))).run =
      (kgMapLogW (List.map coinBytes) (do
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ← (((simulateQ (impl₂ b) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
        if !fresh st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || keygenDriverSomeInstanceWon ds b))).run := by
  have hsim : ∀ b {α : Type} (oa : OracleComp (cliGameSpec S l (BitVec 512)) α),
      LogEq2 (simulateQ (impl₁ b) oa) (simulateQ (impl₂ b) oa) := by
    intro b α oa
    induction oa using OracleComp.inductionOn with
    | pure a => exact logEq2_of_pure fun s₁ s₂ => ((a, s₁), s₂)
    | query_bind t k ih =>
        rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        exact logEq2_bind (himpl b t) ih
  congr 1
  simp only [kgMapLogW_bind sendTapesOfInputs sendTapesOfInputs_append,
    kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil,
    kgMapLogW_bind (List.map coinBytes) (fun _ _ => List.map_append),
    kgMapLogW_liftM (List.map coinBytes) List.map_nil]
  congr 1
  funext b
  have hrun := congrFun (congrFun (hsim b A.run) {}) (SignalPqxdh.KeyIndState.empty S true)
  change kgMapLogW sendTapesOfInputs _ = kgMapLogW (List.map coinBytes) _ at hrun
  rw [hrun]
  congr 1
  funext ⟨⟨_, _⟩, _⟩
  split_ifs
  · exact (kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (kgMapLogW_liftM (List.map coinBytes) List.map_nil _).symm
  · exact (kgMapLogW_pure sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (kgMapLogW_pure (List.map coinBytes) List.map_nil _).symm

theorem hopA0_flagged_sendTapes_eq_cliCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (M : CryptoVerification.E2E.MathPqxdhOracles)
    (W : CryptoVerification.E2E.PEParamsWithKeygen) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run M W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$>
        keygenCliExpCoinLogged S run M W ℓ qep decT encT A :=
  hopA0_flagged_core S (allTestedSessionsFresh (modelPrimsWithKeygen M W))
    (fun b => cliDrvImplKeygenM S ℓ (modelPrimsWithKeygen M W) (cliKeygenRunLogged run) qep decT encT
      (liftQueryImplStateT2 (n := KgLogM) bhNoExtWithSpqr) (fun _ _ _ _ _ => some b))
    (fun b => keygenDrvImplCoinLogged S ℓ (modelPrimsWithKeygen M W) run qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b))
    (fun b => kgMapLogS2_cliDrvImplKeygenM_eq S ℓ (modelPrimsWithKeygen M W) run qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b)) A

/-! ## 2b. Hop A1: Eliminating `run₀` and retained `dir`s (`keygenCliExpCoinLogged` = `keygenModelExpCoinLogged`) -/

private theorem u8Vec_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) :
    u8Vec n (vecU8 v) = v := by
  apply Subtype.ext
  change (ofU8 (vecU8 v) ++ List.replicate n 0#8).take n = v.toList
  have hof : ofU8 (vecU8 v) = v.toList := by
    unfold ofU8 vecU8 toU8
    rw [List.map_map, show (UInt8.toBitVec ∘ UInt8.ofBitVec) = id from funext UInt8.toBitVec_ofBitVec, List.map_id]
  rw [hof, list_take_append_eq_len _ _ n v.toList_length]

theorem vecU8_u8Vec_of_len {n : Nat} {bs : SignalPqxdh.Bytes} (h : bs.length = n) :
    CryptoVerification.E2E.vecU8 (u8Vec n bs) = bs := by
  unfold CryptoVerification.E2E.vecU8 toU8 u8Vec CryptoVerification.E2E.fitVec
  change (((CryptoVerification.E2E.ofU8 bs ++ List.replicate n 0#8).take n).map UInt8.ofBitVec) = bs
  rw [list_take_append_eq_len _ _ n (by simp [CryptoVerification.E2E.ofU8, h])]
  unfold CryptoVerification.E2E.ofU8
  rw [List.map_map, show (UInt8.ofBitVec ∘ UInt8.toBitVec) = id from funext UInt8.ofBitVec_toBitVec, List.map_id]

private theorem vecU8_realXeddsaSignVec
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) :
    CryptoVerification.E2E.vecU8 (realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (CryptoVerification.E2E.vecU8 sk) (toU8 m) (CryptoVerification.E2E.vecU8 r) :=
  vecU8_u8Vec_of_len (by
    have hcomp : ∀ pt, (realXeddsaPrims.compress pt).length = 32 := hP.compress_len
    have hadd : ∀ a b, (realXeddsaPrims.scalarAdd a b).length = 32 := hP.scalarAdd_len
    unfold realXeddsaSign
    dsimp only
    simp [hcomp, hadd])

private theorem realPEParams_keyPairOf_pub (sk : List.Vector (BitVec 8) 32) :
    CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C sk).publicKey.bytes =
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).x25519Base (CryptoVerification.E2E.vecU8 sk) := by
  change CryptoVerification.E2E.vecU8
    (CryptoGames.RFC7748.x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar sk)) =
    CryptoVerification.E2E.vecU8
      (CryptoGames.RFC7748.x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar (u8Vec 32
      (CryptoVerification.E2E.vecU8 sk))))
  rw [u8Vec_vecU8]

private theorem kyber1024KemKeyGen_vecU8 (seed : List.Vector (BitVec 8) 64) :
    CryptoGames.MLKEM.kyber1024KemKeyGen (CryptoVerification.E2E.vecU8 seed) =
      (CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 1568
        (CryptoGames.MLKEM.kyber1024KeyPair seed.toList).1),
       CryptoVerification.E2E.vecU8
         (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed.toList).2)) := by
  unfold CryptoGames.MLKEM.kyber1024KemKeyGen
  have hseed : (CryptoVerification.E2E.vecU8 seed).map UInt8.toBitVec = seed.toList := by
    unfold CryptoVerification.E2E.vecU8 toU8
    rw [List.map_map, show (UInt8.toBitVec ∘ UInt8.ofBitVec) = id from funext UInt8.toBitVec_ofBitVec, List.map_id]
  rw [hseed]
  have hlen : (kyber1024KeyPair seed.toList).1.length = 1568 ∧
      (kyber1024KeyPair seed.toList).2.length = 3168 := by
    unfold kyber1024KeyPair
    simp
  rcases hkp : kyber1024KeyPair seed.toList with ⟨pk, sk⟩
  rw [hkp] at hlen
  dsimp only
  have hbv : ∀ {m : Nat} (xs : List (BitVec 8)), xs.length = m → (toByteVec m xs).toList = xs :=
    fun xs hl => by
      apply List.ext_getElem
      · simp [hl]
      intro i _ hi2
      simp only [toByteVec]
      change ((List.range _).map (fun j => xs.getD j 0#8))[i]'(by
        simp
        omega) = xs[i]
      simp [List.getD, List.getElem?_eq_getElem hi2]
  unfold vecU8 toU8
  rw [hbv pk hlen.1, hbv sk hlen.2]

private theorem pqKeygenModel_fields_from_parts (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let parts := splitKeygenTape n t
    let r := pqKeygenModel realPEParams realXeddsaSignVec P n t
    let idPriv := clampScalar parts.idSkRaw
    let spkPriv := clampScalar parts.spkSkRaw
    let spkPub := djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes
    let spkSig := realXeddsaSignVec idPriv spkPub parts.rSpk
    let klrPair := kyber1024KeyPair parts.lrSeed.toList
    let klrPub := toByteVec 1568 klrPair.1
    let klrSec := toByteVec 3168 klrPair.2
    let klrSig := realXeddsaSignVec idPriv (kyberKey klrPub) parts.rLr
    r.1.me.idPriv = idPriv ∧ r.1.me.regId = le32Val parts.regIdBytes.toList ∧
    r.1.signed = [(1#32, ⟨spkPriv, spkSig, 0#64⟩)] ∧ r.1.kyberLastResort = [(1#32, ⟨klrPub, klrSec, klrSig,
      0#64⟩, [])] ∧
    (∀ o : Fin n, clampScalar (toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)) =
      clampScalar (parts.opkSkRaws.get o)) := by
  have hslice : ∀ (off len : Nat) (h : off + len ≤ keygenTapeLen n),
      toByteVec len ((t.toList.drop off).take len) = vecSlice t off len h := fun off len h =>
    List.Vector.ext fun i => by
      have hlt : i.val < ((t.toList.drop off).take len).length := by
        simp [t.toList_length]
        omega
      simp only [toByteVec, vecSlice, List.Vector.get_ofFn]
      change ((List.range len).map (fun j => ((t.toList.drop off).take len).getD j 0#8))[i.val]'(by simp) =
        t.get ⟨off + i.val, by omega⟩
      simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_take, List.getElem_drop]
      rfl
  dsimp only [pqKeygenModel, splitKeygenTape]
  have hkt : keygenTapeLen n = 452 + 352 * n := rfl
  have hid := hslice 0 32 (by omega)
  have hspk := hslice 36 32 (by omega)
  have hrspk := hslice 68 64 (by omega)
  have hrlr := hslice 388 64 (by omega)
  have hlr : stride4Bytes64 t.toList 132 =
      (splitStrided256 (vecSlice t 132 256 (by omega))).1 :=
    List.Vector.ext fun j => by
      simp only [stride4Bytes64, splitStrided256,
        vecSlice, List.Vector.get_ofFn, List.getD,
        List.getElem?_eq_getElem (show 132 + 4 * j.val < t.toList.length by
          rw [t.toList_length]
          omega)]
      rfl
  have hreg : (t.toList.drop 32).take 4 = (vecSlice t 32 4 (by omega)).toList :=
    List.ext_getElem (by
        simp [t.toList_length]
        omega)
      fun i _ _ => by
        simp only [vecSlice, List.Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take,
          List.getElem_drop]
        rfl
  refine ⟨by
      rw [hid]
      rfl,
    by
      rw [hreg]
      rfl,
    by
      rw [hid, hspk, hrspk]
      rfl,
    by
      rw [hid, hlr, hrlr]
      rfl,
    fun o => ?_⟩
  simp only [List.Vector.get_ofFn]
  congr 1
  exact hslice (452 + 352 * o.val) 32 (by omega)

/-! ### General CPS relational coupling over `StateT σ₁ (StateT τ₁ CoinLogM)` -/

theorem kgWriterT_run_pure {α : Type} (a : α) : (pure a : CoinLogM α).run = pure (a, []) := rfl

theorem kgWriterT_run_bind {α β : Type} (m : CoinLogM α) (f : α → CoinLogM β) :
    (m >>= f).run = m.run >>= fun (a, w₁) => (fun (b, w₂) => (b, w₁ ++ w₂)) <$> (f a).run := rfl

theorem simulateQ_twoState_coinLogged_cps {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {α β σ₁ σ₂ τ₁ τ₂ : Type}
    (impl₁ : QueryImpl ospec (StateT σ₁ (StateT τ₁ CoinLogM)))
    (impl₂ : QueryImpl ospec (StateT σ₂ (StateT τ₂ CoinLogM)))
    (R : σ₁ → τ₁ → σ₂ → τ₂ → Prop)
    (hstep : ∀ t s₁ k₁ s₂ k₂, R s₁ k₁ s₂ k₂ →
      ∀ (cont₁ : (((ospec.Range t × σ₁) × τ₁) × List (BitVec 512)) → ProbComp β)
        (cont₂ : (((ospec.Range t × σ₂) × τ₂) × List (BitVec 512)) → ProbComp β),
        (∀ r s₁' k₁' s₂' k₂' w, R s₁' k₁' s₂' k₂' →
          cont₁ (((r, s₁'), k₁'), w) =ᵈ cont₂ (((r, s₂'), k₂'), w)) →
        (((((impl₁ t).run s₁).run k₁).run) >>= cont₁) =ᵈ
          (((((impl₂ t).run s₂).run k₂).run) >>= cont₂))
    (oa : OracleComp ospec α) :
    ∀ s₁ k₁ s₂ k₂, R s₁ k₁ s₂ k₂ →
      ∀ (cont₁ : (((α × σ₁) × τ₁) × List (BitVec 512)) → ProbComp β)
        (cont₂ : (((α × σ₂) × τ₂) × List (BitVec 512)) → ProbComp β),
        (∀ a s₁' k₁' s₂' k₂' w, R s₁' k₁' s₂' k₂' →
          cont₁ (((a, s₁'), k₁'), w) =ᵈ cont₂ (((a, s₂'), k₂'), w)) →
        (((((simulateQ impl₁ oa).run s₁).run k₁).run) >>= cont₁) =ᵈ
          (((((simulateQ impl₂ oa).run s₂).run k₂).run) >>= cont₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s₁ k₁ s₂ k₂ hR cont₁ cont₂ hcont
      simp only [simulateQ_pure, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont a s₁ k₁ s₂ k₂ [] hR
  | query_bind t k ih =>
      intro s₁ k₁ s₂ k₂ hR cont₁ cont₂ hcont
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, kgWriterT_run_bind, bind_assoc]
      refine hstep t s₁ k₁ s₂ k₂ hR _ _ fun r s₁' k₁' s₂' k₂' w hR' => ?_
      simp only [bind_map_left]
      exact ih r s₁' k₁' s₂' k₂' hR' (fun x => cont₁ (x.1, w ++ x.2)) (fun x => cont₂ (x.1, w ++ x.2))
        fun a s₁'' k₁'' s₂'' k₂'' w' hR'' => hcont a s₁'' k₁'' s₂'' k₂'' (w ++ w') hR''

structure KgModPartyState where
  bin : BinState
  pq : PqParty

structure KgModInst (S : SignalPqxdh.Setup) (l : Nat) where
  sid : SignalPqxdh.SessionId S
  hdr : SignalPqxdh.HandshakeHdr
  idBBytes : SignalPqxdh.Bytes
  respSlot : Fin S.N_id × Fin S.N_recv
  regIdA : BitVec 32
  regIdB : BitVec 32
  gs : Option (GameState KgModPartyState (Plain l) Bytes)

structure KgModDriverState (S : SignalPqxdh.Setup) (l : Nat)
    extends CryptoVerification.E2E.ModelDriverBase S where
  prinTapes : List (Fin S.N_id × Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.KeygenTapeParts S.N_opk) := []
  prinRegIds : List (Fin S.N_id × BitVec 32) := []
  insts : List (KgModInst S l) := []
  instMeta : List (ModelDriverInstanceMeta S) := []
  initTapes : List (SignalPqxdh.SessionId S × Fin S.N_id × SignalPqxdh.PreKeyBundleInput ×
    List.Vector (BitVec 8) 160) := []
  corrPrins : List (Fin S.N_id) := []
  revealedSpks : List (Fin S.N_id × Fin S.N_recv) := []
  consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk) := []

abbrev KgModDrvM (S : SignalPqxdh.Setup) (l : Nat) : Type → Type :=
  StateT (KgModDriverState S l) (StateT (SignalPqxdh.KeyIndState S) CoinLogM)

@[expose] def kgModConfigSpkS {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) {Msg : Type} : ConfigR KgModPartyState Msg Bytes :=
  let c := CryptoVerification.E2E.bhConfigSpkS (Msg := Msg) decT encT
  let toBin : GameState KgModPartyState Msg Bytes → GameState BinState Msg Bytes :=
    cliKeygenMapGameState (fun _ => ⟨.A, [], ⟨0, []⟩⟩)
  { base := c.base
    r1 := c.r1
    must := fun gs => c.must (toBin gs)
    sendOK := fun gs => c.sendOK (toBin gs)
    corrOK := fun gs => c.corrOK (toBin gs)
    injOK := c.injOK }

@[expose] def kgModInit (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (stA : PqParty) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) : Option KgModPartyState :=
  match pqInitModel X W stA b t with
  | some (some (stA', _)) =>
      match stA'.session with
      | some (x, g) =>
          some { bin := { party := .A, bytes := encodeRecordUnderExtras (fun _ => x) g,
                          epochs := { epoch := 0, chains := [(⟨b.spkPub⟩, 0)] } }
                 pq := stA' }
      | none => none
  | _ => none

@[expose] def kgModSend (W : PEParams) (s : KgModPartyState) (m : List (BitVec 8))
    (rs : BitVec 512) : KgModPartyState × List (BitVec 8) :=
  if m.length > CryptoVerification.SignalSession.stdinCapBytes ||
      m.length > CryptoVerification.SignalSession.maxPlaintextBytes then
    (s, [])
  else
    match pqSendModel W s.pq m (coinBytes rs) with
    | some (some (pq', wire)) =>
        match pq'.session with
        | some (x, g') =>
            ({ bin := { party := s.bin.party,
                        bytes := encodeRecordUnderExtras (fun _ => x) g',
                        epochs := s.bin.epochs.send s.bin.party }
               pq := pq' }, wire)
        | none => (s, [])
    | _ => (s, [])

@[expose] def kgModRecvModel (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (pq : PqParty) (c : List (BitVec 8)) (rc : BitVec 256) :
    Option (Option (PqParty × List (BitVec 8))) :=
  if c.length > CryptoVerification.SignalSession.stdinCapBytes then some none
  else
    match bhDecodePreKeyMsgE c with
    | some m => pqRecvPrekeyModel X W pq m rc
    | none =>
        match c with
        | t :: body =>
            if t == CryptoVerification.E2E.wireWhisper then pqRecvWhisperModel W pq body rc
            else some none
        | [] => some none

@[expose] def kgModRecv (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (s : KgModPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    Option (KgModPartyState × Nat × Nat × List (BitVec 8)) :=
  match kgModRecvModel X W s.pq c rc with
  | some (some (pq', pt)) =>
      match pq'.session with
      | some (x, g') =>
          let recB := encodeRecordUnderExtras (fun _ => x) g'
          match (CryptoVerification.E2E.bhWireInnerBytes c).map
              (SignalMessage.tryFrom protoSignalCodec) with
          | some (.ok msg) =>
              let (t, ep') := s.bin.epochs.recv msg.senderRatchetKey
              some ({ bin := { party := s.bin.party, bytes := recB, epochs := ep' }, pq := pq' },
                t, msg.counter.toNat + 1, pt)
          | _ =>
              some ({ bin := { party := s.bin.party, bytes := recB, epochs := s.bin.epochs },
                      pq := pq' },
                s.bin.epochs.epoch, 0, pt)
      | none => none
  | _ => none

@[expose] def kgModReceive (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (l : Nat) (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (s : KgModPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    Option (KgModPartyState × Nat × Nat × Plain l) :=
  let call := fun _ : Unit =>
    (kgModRecv X W s c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)
  if !cliKeygenLenOk c then none
  else
    match s.bin.party with
    | .A => if c.head? == some msgTypePreKey then none else call ()
    | .B =>
        match bhDecodePreKeyMsgE c with
        | some m =>
            if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then
              if c == msgTypePreKey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes then call ()
              else none
            else if bhHdrOfPreKeyMsg m == hdr then call ()
            else none
        | none =>
            if CryptoVerification.E2E.bhMalformedPreKeyForBob (!s.bin.bytes.isEmpty) hdr c then call ()
            else if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then none
            else if c.head? == some msgTypeWhisper then call ()
            else none

@[expose] def kgModScheme (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (l : Nat) (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (stA0 stB0 : KgModPartyState) :
    SMSchemeR Unit KgModPartyState (Plain l) (BitVec 512) (BitVec 256) Bytes where
  initA _ := stA0
  initB _ := stB0
  send s m rs := kgModSend W s m.toList rs
  receive s c rc := kgModReceive X W l regIdA hdr s c rc

@[expose] def kgModDrvGuard {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (sid : SignalPqxdh.SessionId S) :
    Option (SignalPqxdh.HandshakeHdr × SignalPqxdh.PreKeyBundleInput ×
      (Fin S.N_id × Fin S.N_recv)) :=
  if ds.insts.any (fun bi => bi.sid == sid) then none
  else
    match ds.sends.find? (fun (s, _, _) => s == sid) with
    | none => none
    | some (_, bnd, hdr) =>
        if ds.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) then none
        else
          match ds.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
              spkB == bnd.spkB && pqspkB == bnd.pqspkB &&
              hdr.spkId == UInt32.ofNat (j.val + 1) &&
              hdr.pqspkId == UInt32.ofNat (j.val + 1)) with
          | none => none
          | some ((u, j), _) =>
              if ds.prins.any (fun (u', pk) => u' == u && pk == bnd.ikB) &&
                 CryptoVerification.E2E.keygenBaseOpkOk ds.toModelDriverBase u j bnd &&
                 CryptoVerification.E2E.keygenOpkAvailable ds.instMeta ds.consumedOpks u j bnd &&
                 (bnd.opkB?.isSome || !ds.corrPrins.contains u) then
                some (hdr, bnd, (u, j))
              else none

@[expose] def kgModInstIkACorrupted {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (bi : KgModInst S l) : Bool :=
  (match CryptoVerification.E2E.bhDrvSessionInitPrin? bi.sid with
   | some u => ds.corrPrins.contains u | none => true) ||
  ds.prins.any (fun (u, pk) => pk == bi.hdr.ikAPk && ds.corrPrins.contains u)

@[expose] def kgModDrvInstClean {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (i : Nat) : Bool :=
  match ds.insts[i]?, ds.instMeta[i]? with
  | some bi, some im =>
      (CryptoVerification.E2E.bhDrvSessionInitPrin? bi.sid).isSome && !im.ikACorrAtAccept &&
        (im.bobAccepted || !ds.revealedSpks.contains bi.respSlot)
  | _, _ => true

@[expose] def kgModDriverSomeInstanceWon {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (b : Bool) : Bool :=
  ds.insts.any (fun bi => match bi.gs with | some gs => gs.b == b && gs.win | none => false)

@[expose] def kgModMetaAfterSM {S : SignalPqxdh.Setup} {l : Nat} {PQC : Type}
    (ds : KgModDriverState S l) (bi : KgModInst S l) (im : ModelDriverInstanceMeta S)
    (q : (cliGameSmSpec l PQC).Domain) (r : (cliGameSmSpec l PQC).Range q) :
    ModelDriverInstanceMeta S :=
  if !im.bobAccepted && CryptoVerification.E2E.bhIsBobAcceptSMResp q r then
    { im with bobAccepted := true, ikACorrAtAccept := kgModInstIkACorrupted ds bi }
  else im

@[expose] def kgModDrvMirror {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (q : SignalPqxdh.KeyIndQuery S)
    (r : SignalPqxdh.KeyIndResponse) : KgModDriverState S l :=
  let dsBase := CryptoVerification.E2E.bhBaseMirror ds.toModelDriverBase q r
  let corrPrins' :=
    match q, r with | .corruptIK u, .corrResp _ _ => u :: ds.corrPrins | _, _ => ds.corrPrins
  let revSpks' :=
    match q, r with
    | .revealSpkSk u j, .spkSkResp _ => (u, j) :: ds.revealedSpks
    | _, _ => ds.revealedSpks
  let consumedOpks' :=
    match q, r with
    | .acceptOPK k j o _, .acceptFreshResp => (k, j, o) :: ds.consumedOpks
    | .acceptOPK k j o _, .drKeyResp _ => (k, j, o) :: ds.consumedOpks
    | _, _ => ds.consumedOpks
  { ds with toModelDriverBase := dsBase, corrPrins := corrPrins', revealedSpks := revSpks',
            consumedOpks := consumedOpks' }

@[expose] def kgModInitiateM (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput) :
    KgModDrvM S l SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if st.sessions.any (fun e => e.sid == sid) then return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
  if !(match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
       | some (_, e) => e.ikAPk == bundle.ikB | none => true) then
    return .noneResp
  if !SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let t_init ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 160))
  let ekASk := CryptoVerification.E2E.tapeEkASk t_init
  let kemCoins := CryptoVerification.E2E.tapeKemCoins t_init
  let sigPkB := SignalPqxdh.resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return .noneResp
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  let hdr : SignalPqxdh.HandshakeHdr :=
    { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := SignalPqxdh.isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    SignalPqxdh.checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
    { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB, spkHonest := spkHon,
      opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
      drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let drKeyRand ← match SignalPqxdh.keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some dk => pure dk
    | none => StateT.lift (liftM SignalPqxdh.sampleDRKey96)
  let entry := { sessEntry with drKeyRand := drKeyRand }
  StateT.lift (set { st with sessions := entry :: st.sessions, roCache := roCache' })
  modify fun ds => { ds with initTapes := (sid, u, bundle, t_init) :: ds.initTapes }
  match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none => return .initUnfreshResp drKeyReal hdr

@[expose] def kgModAcceptOpkM (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    KgModDrvM S l SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if !(hdr.spkId == UInt32.ofNat (j.val + 1) &&
       hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
       hdr.opkId? == some (UInt32.ofNat (o.val + 1)) &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    return .noneResp
  if st.usedRecvOPK.contains (k.val, j.val, o.val) then return .noneResp
  if !SignalPqxdh.koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val) | return .noneResp
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return .noneResp
  let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return .noneResp
  if oEntry.consumed then return .noneResp
  let (replayOk, usedTriples') :=
    SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
      hdr.ekAPk
  let accInp : SignalPqxdh.AcceptKeysInput :=
    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ := SignalPqxdh.Model.acceptKeys P accInp | return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 (some dh4) ss
  let (drKey, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  let opkEntries' := st.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  StateT.lift (set { st with
    opkEntries := opkEntries'
    usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
    seenKyberBaseKeys := usedTriples'
    roCache := roCache' })
  let senderHonest := (SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk).isSome
  StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P
    { sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }))
  match SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp
  | none => return .drKeyResp drKey

@[expose] def kgModAcceptNoOpkM (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    KgModDrvM S l SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if !(hdr.spkId == UInt32.ofNat (j.val + 1) &&
       hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
       hdr.opkId? == none &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    return .noneResp
  if st.usedRecvNoOPK.contains (k.val, j.val, rIdx.val) then return .noneResp
  if !SignalPqxdh.koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val) | return .noneResp
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return .noneResp
  let (replayOk, usedTriples') :=
    SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
      hdr.ekAPk
  let accInp : SignalPqxdh.AcceptKeysInput :=
    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ := SignalPqxdh.Model.acceptKeys P accInp | return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss
  let (drKey, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  StateT.lift (set { st with
    usedRecvNoOPK := (k.val, j.val, rIdx.val) :: st.usedRecvNoOPK
    seenKyberBaseKeys := usedTriples'
    roCache := roCache' })
  let senderHonest := (SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk).isSome
  StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P
    { sid := .recvNoOPK k j rIdx, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }))
  match SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp
  | none => return .drKeyResp drKey

private noncomputable def kgModDrvKeygenKiM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KgModDrvM S l) := QueryImpl.mk fun q =>
  match q with
  | .testSession _ | .revealDhSecrets => return .noneResp
  | .initPrin u => do
      let st ← StateT.lift get
      if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
      let tape ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)))
      let parts := Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitKeygenTape S.N_opk tape
      let ikSk := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw)
      let ikPk := P.x25519Base ikSk
      let regId := CryptoVerification.SignalSession.le32Val parts.regIdBytes.toList
      let entry : SignalPqxdh.PrincipalEntry :=
        { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk,
          corrupted := false }
      StateT.lift (set { st with principals := (u.val, entry) :: st.principals })
      modify fun ds =>
        { kgModDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
          prinTapes := (u, parts) :: ds.prinTapes
          prinRegIds := (u, regId) :: ds.prinRegIds }
      return .initPrinResp ikPk ikPk
  | .genSPK u j => do
      let st ← StateT.lift get
      if st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return .noneResp
      let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
      let ds ← get
      let some (_, parts) := ds.prinTapes.find? (fun (u', _) => u' == u) | return .noneResp
      let spkSk := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.spkSkRaw)
      let spkPk := P.x25519Base spkSk
      let spkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk)
        (CryptoVerification.E2E.vecU8 parts.rSpk)
      let (pqspkPk, pqspkSk) := P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed)
      let pqspkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqspkPk)
        (CryptoVerification.E2E.vecU8 parts.rLr)
      let bEntry : SignalPqxdh.SpkBundleEntry :=
        { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
      StateT.lift (set { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
      let bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := 1, spkB := spkPk, spkSig := spkSig,
          opkB? := none, pqspkId := 1, pqspkB := pqspkPk, pqspkSig := pqspkSig }
      let r := SignalPqxdh.KeyIndResponse.bundleResp bnd
      modify (fun ds => kgModDrvMirror ds (.genSPK u j) r)
      return r
  | .genOPK u j o => do
      let st ← StateT.lift get
      if st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return .noneResp
      let ds ← get
      let some (_, parts) := ds.prinTapes.find? (fun (u', _) => u' == u) | return .noneResp
      let opkSk := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (parts.opkSkRaws.get o))
      let opkPk := P.x25519Base opkSk
      let oEntry : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      StateT.lift (set { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
      let r := SignalPqxdh.KeyIndResponse.pkResp opkPk
      modify (fun ds => kgModDrvMirror ds (.genOPK u j o) r)
      return r
  | .initiateOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isNone || !CryptoVerification.E2E.bhDrvInitiateIkOk P ds.toModelDriverBase bnd then
        return .noneResp
      let r ← kgModInitiateM S P (.sendOPK u i) u bnd
      modify (fun ds => kgModDrvMirror ds (.initiateOPK u i bnd) r)
      return r
  | .initiateNoOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isSome || !CryptoVerification.E2E.bhDrvInitiateIkOk P ds.toModelDriverBase bnd then
        return .noneResp
      let r ← kgModInitiateM S P (.sendNoOPK u i) u bnd
      modify (fun ds => kgModDrvMirror ds (.initiateNoOPK u i bnd) r)
      return r
  | .acceptOPK k j o hdr => do
      let ds ← get
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds.toModelDriverBase hdr ||
          CryptoVerification.E2E.keygenOpkRespPromoted ds.instMeta k j o then
        return .noneResp
      let r ← kgModAcceptOpkM S P k j o hdr
      modify (fun ds => kgModDrvMirror ds (.acceptOPK k j o hdr) r)
      return r
  | .acceptNoOPK k j rIdx hdr => do
      let ds ← get
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds.toModelDriverBase hdr then return .noneResp
      let r ← kgModAcceptNoOpkM S P k j rIdx hdr
      modify (fun ds => kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) r)
      return r
  | .roQuery secrets => do
      let st ← StateT.lift get
      let (dk, roCache') ←
        StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
      StateT.lift (set { st with roCache := roCache' })
      return .drKeyResp dk
  | .corruptIK u => do
      let ds ← get
      if CryptoVerification.E2E.bhNoOpkRespPromoted ds.instMeta u then return .noneResp
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)))
      modify (fun ds => kgModDrvMirror ds (.corruptIK u) r)
      return r
  | q => do
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q))
      modify (fun ds => kgModDrvMirror ds q r)
      return r

@[expose] noncomputable def kgModDrvKeygenStartM (S : SignalPqxdh.Setup) (l : Nat)
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) : KgModDrvM S l (Option Nat) := do
  let ds ← get
  let some (hdr, bnd, (u_resp, j_resp)) := kgModDrvGuard ds sid | return none
  let st0 ← StateT.lift get
  let (.drKeyResp _, st1) ←
    StateT.lift (liftM ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st0))
    | return none
  let (.spkSkResp spkSk, st) ←
    StateT.lift (liftM ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1))
    | return none
  let t_dr ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 32))
  let some (_, u_init, _, t_init) := ds.initTapes.find? (fun (s, _, _, _) => s == sid) | return none
  let some (_, initPrinEntry) := st.principals.find? (fun (idx, _) => idx == u_init.val) | return none
  let some (_, respPrinEntry) := st.principals.find? (fun (idx, _) => idx == u_resp.val) | return none
  let some (_, respSpkEntry) := st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val))
    | return none
  let some (_, regIdA) := ds.prinRegIds.find? (fun (u', _) => u' == u_init) | return none
  let some (_, regIdB) := ds.prinRegIds.find? (fun (u', _) => u' == u_resp) | return none
  let opkEntry? ← match hdr.opkId? with
    | none => pure (some none)
    | some opkId =>
        if opkId.toNat == 0 then pure none
        else
          match st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
          | some (_, oe) =>
              if !oe.consumed then pure (some (some (opkId, oe))) else pure none
          | none => pure none
  let some opkOpt := opkEntry? | return none
  let stA_min : PqParty :=
    { party := .A
      me := ⟨u8Vec 32 initPrinEntry.secIKA0, regIdA⟩
      peerId := some ⟨⟨u8Vec 32 respPrinEntry.ikAPk⟩⟩
      session := none
      signed := []
      oneTime := []
      kyberOneTime := []
      kyberLastResort := [] }
  let b_copy : PreKeyBundleFields :=
    { idPub := u8Vec 32 respPrinEntry.ikAPk
      regId := regIdB
      spkId := 1#32
      spkPub := u8Vec 32 respSpkEntry.spkPk
      spkSig := u8Vec 64 respSpkEntry.spkSig
      kpkId := 1#32
      kpkPub := u8Vec 1568 respSpkEntry.pqspkPk
      kpkSig := u8Vec 64 respSpkEntry.pqspkSig
      opk := opkOpt.map fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk) }
  let some stA0 := kgModInit X W stA_min b_copy (appendInitiateTape t_init t_dr) | return none
  let stB_min : PqParty :=
    { party := .B
      me := ⟨u8Vec 32 respPrinEntry.secIKA0, regIdB⟩
      peerId := some ⟨⟨u8Vec 32 initPrinEntry.ikAPk⟩⟩
      session := none
      signed := [(1#32, ⟨u8Vec 32 respSpkEntry.spkSk, u8Vec 64 respSpkEntry.spkSig, 0#64⟩)]
      oneTime := match opkOpt with
        | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))]
        | none => []
      kyberOneTime := []
      kyberLastResort := [(1#32, ⟨u8Vec 1568 respSpkEntry.pqspkPk, u8Vec 3168 respSpkEntry.pqspkSk,
        u8Vec 64 respSpkEntry.pqspkSig, 0#64⟩, [])] }
  let stB0 : KgModPartyState :=
    { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
      pq := stB_min }
  let scheme := smSchemeCoinLogged (kgModScheme X W l regIdA hdr stA0 stB0)
  let gsDir : Option (GameState KgModPartyState (Plain l) Bytes) :=
    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b => scheme.initState () b)
  let bi : KgModInst S l :=
    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
      regIdA := regIdA, regIdB := regIdB, gs := gsDir }
  let im0 : ModelDriverInstanceMeta S :=
    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
  let st' : SignalPqxdh.KeyIndState S := match hdr.opkId? with
    | none => st
    | some opkId =>
        if opkId.toNat == 0 then st
        else
          { st with opkEntries := st.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
              if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                (idx, { e with consumed := true })
              else (idx, e)) }
  StateT.lift (set st')
  set { ds with insts := ds.insts ++ [bi], instMeta := ds.instMeta ++ [im0] }
  return some ds.insts.length

@[expose] def kgModRunStdSM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KgModDriverState S l) (i : Nat) (bi : KgModInst S l)
    (im : ModelDriverInstanceMeta S) (gs : GameState KgModPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    KgModDrvM S l ((cliGameSmSpec l (BitVec 512)).Range q) := do
  let scheme := smSchemeCoinLogged (kgModScheme X W l bi.regIdA bi.hdr (gs.st .A) (gs.st .B))
  let cfg := kgModConfigSpkS (Msg := Plain l) decT encT
  let gsIn : GameState KgModPartyState (Plain l) Bytes := match q with
    | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
    | _ => gs
  let (r, gsOut) ←
    StateT.lift (StateT.lift
      ((cliOracleImplRM KgModPartyState.bin scheme (2 + 1) qep cfg q).run gsIn))
  let gs' : GameState KgModPartyState (Plain l) Bytes := match q, r with
    | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _) =>
        match gsIn.inTransit .A c with
        | some rMatched => { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
        | none => { gsOut with trans := gs.trans }
    | .inl (.inl (.inr (.B, _))), _ => { gsOut with trans := gs.trans }
    | _, _ => gsOut
  let im' := kgModMetaAfterSM ds bi im q r
  set { ds with insts := ds.insts.set i { bi with gs := some gs' },
                instMeta := ds.instMeta.set i im' }
  return r

@[expose] def kgModStepLocalSM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KgModDriverState S l) (i : Nat) (bi : KgModInst S l)
    (im : ModelDriverInstanceMeta S) (gs : GameState KgModPartyState (Plain l) Bytes) :
    (q : (cliGameSmSpec l (BitVec 512)).Domain) →
      KgModDrvM S l ((cliGameSmSpec l (BitVec 512)).Range q)
  | .inl (.inl (.inr (.A, c))) => do
      if (bhDecodePreKeyMsgE c).isSome then return none
      else kgModRunStdSM S l X W qep decT encT ds i bi im gs (.inl (.inl (.inr (.A, c))))
  | .inl (.inr (.A, c)) => do
      if c.head? == some msgTypePreKey then return none
      else kgModRunStdSM S l X W qep decT encT ds i bi im gs (.inl (.inr (.A, c)))
  | .inl (.inl (.inr (.B, c))) => do
      if (bhPartneredInnerBytes im.bobAccepted bi.regIdA bi.hdr c).isNone then return none
      else kgModRunStdSM S l X W qep decT encT ds i bi im gs (.inl (.inl (.inr (.B, c))))
  | .inl (.inr (.B, c)) => do
      if CryptoVerification.E2E.bhMalformedPreKeyForBob im.bobAccepted bi.hdr c then
        let r ← kgModRunStdSM S l X W qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
        return match r with | some .rejected => none | _ => r
      else if !im.bobAccepted then return none
      else if (bhPartneredInnerBytes true bi.regIdA bi.hdr c).isNone ||
          bhPartneredInTransitA true bi.regIdA bi.hdr c gs then return none
      else kgModRunStdSM S l X W qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
  | q => kgModRunStdSM S l X W qep decT encT ds i bi im gs q

@[expose] def kgModDrvSM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KgModDrvM S l) := QueryImpl.mk fun ⟨i, q⟩ => do
  let ds ← get
  if !kgModDrvInstClean ds i then return bhSmDefaultWithSpqr q
  else
    match ds.insts[i]?, ds.instMeta[i]? with
    | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && kgModInstIkACorrupted ds bi then
          let imCorr : ModelDriverInstanceMeta S :=
            { im with bobAccepted := true, ikACorrAtAccept := true }
          set { ds with instMeta := ds.instMeta.set i imCorr }
          return bhSmDefaultWithSpqr q
        else
          match bi.gs with
          | some gs => kgModStepLocalSM S l X W qep decT encT ds i bi im gs q
          | none =>
              set { ds with instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im q (bhSmDefaultWithSpqr q)) }
              return bhSmDefaultWithSpqr q
    | _, _ => return bhSmDefaultWithSpqr q

@[expose] noncomputable def kgModDrvCtl (S : SignalPqxdh.Setup) (l : Nat)
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (mode : BHDrvMode S) :
    QueryImpl (CryptoVerification.E2E.bhDrCtlSpec S) (KgModDrvM S l) where
  toFun
  | .startDR sid => kgModDrvKeygenStartM S l X W P mode sid

private noncomputable def kgModDrvImpl (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KgModDrvM S l) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KgModDrvM S l) +
    kgModDrvKeygenKiM S l P +
    kgModDrvCtl S l X W P mode +
    kgModDrvSM S l X W qep decT encT

noncomputable def keygenModelExpCoinLogged {Pt : Type} (S : SignalPqxdh.Setup)
    (ℓ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
    if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || kgModDriverSomeInstanceWon ds b)


/-! ### `bhDecodePreKeyMsgE` roundtrip and `PqParty` core-equivalence lemmas -/

theorem prost_key_lt128_kg (t w : Nat) (h : 8 * t + w < 128) :
    CryptoGames.LibsignalSessionApi.Prost.key t w = [BitVec.ofNat 8 (8 * t + w)] := by
  unfold CryptoGames.LibsignalSessionApi.Prost.key
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]
  simp [h]

theorem bhDecodePreKeyMsgE_wirePrekey_kg (m : CryptoVerification.E2E.PreKeyMessageFields) :
    bhDecodePreKeyMsgE (CryptoVerification.E2E.wirePrekey :: m.bytes) = some m := by
  have hraw : CryptoVerification.E2E.bhDecodePreKeyMsgERaw
      (CryptoVerification.E2E.wirePrekey :: m.bytes) = some m := by
    rcases m with ⟨regId, opkId, spkId, kpkId, ⟨kyberCtL, hct⟩, ⟨baseKeyL, hbk⟩, ⟨idPubL, hid⟩, inner⟩
    have hv33 : CryptoGames.LibsignalSessionApi.Prost.varint 33 = [0x21#8] := by
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp
    have hv1569 : CryptoGames.LibsignalSessionApi.Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp only [show ¬(1569 < 128) by omega, ↓reduceDIte]
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp [show 1569 / 128 < 128 by omega]
    let tail8 : List (BitVec 8) := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: kyberCtL
    let tail7 : List (BitVec 8) := 0x38#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint kpkId.toNat ++ tail8)
    let tail6 : List (BitVec 8) := 0x30#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint spkId.toNat ++ tail7)
    let tail5 : List (BitVec 8) := 0x28#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint regId.toNat ++ tail6)
    let tail4 : List (BitVec 8) :=
      0x22#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ (inner ++ tail5))
    let tail3 : List (BitVec 8) := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++ tail4)
    let tail2 : List (BitVec 8) := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++ tail3)
    have hbytes :
        (CryptoVerification.E2E.PreKeyMessageFields.mk regId opkId spkId kpkId
          ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩ ⟨idPubL, hid⟩ inner).bytes =
        CryptoGames.LibsignalSession.versionByte CryptoGames.LibsignalSession.currentVersion ::
          (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) := by
      unfold CryptoVerification.E2E.PreKeyMessageFields.bytes
        CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
        bytesField
        uint32Field djbKey kyberKey
      simp only [List.Vector.toList_mk, List.length_cons, hbk, hid, hct,
        show 32 + 1 = 33 from rfl, show 1568 + 1 = 1569 from rfl,
        prost_key_lt128_kg 2 2 (by omega), prost_key_lt128_kg 3 2 (by omega),
        prost_key_lt128_kg 4 2 (by omega), prost_key_lt128_kg 5 0 (by omega),
        prost_key_lt128_kg 6 0 (by omega), prost_key_lt128_kg 7 0 (by omega),
        prost_key_lt128_kg 8 2 (by omega), hv33, hv1569]
      simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8, List.append_assoc]
    have hopk_parse : CryptoVerification.E2E.bhParseOptPreKeyId
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) =
        some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
      cases opkId with
      | none =>
          simp [uint32Field, tail2, bhParseOptPreKeyId]
      | some v =>
          unfold uint32Field
          rw [prost_key_lt128_kg 1 0 (by omega)]
          simp [CryptoVerification.E2E.bhParseOptPreKeyId, CryptoVerification.E2E.bhReadProstVarint_varint_append]
    rw [hbytes]
    unfold CryptoVerification.E2E.bhDecodePreKeyMsgERaw
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hopk_parse, Option.bind]
    cases opkId with
    | none | some _ =>
        simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8,
          bhParseDjbKeyField, bhParseInnerMsgFieldWithRest,
          bhReadProstVarint_varint_append, bhParseUint32Field,
          bhParseKyberCtField, Option.bind,
          list_take_append_eq_len _ _ 32 hbk, list_drop_append_eq_len _ _ 32 hbk,
          list_take_append_eq_len _ _ 32 hid, list_drop_append_eq_len _ _ 32 hid,
          show kyberCtL.take 1568 = kyberCtL by simp [hct], hbk, hid, hct]
  unfold bhDecodePreKeyMsgE
  rw [hraw]
  simp

theorem bhDecodePreKeyMsgE_eq_some_imp_kg {c : Bytes}
    {m : CryptoVerification.E2E.PreKeyMessageFields} (h : bhDecodePreKeyMsgE c = some m) :
    c = CryptoVerification.E2E.wirePrekey :: m.bytes ∧ c.head? = some CryptoVerification.E2E.wirePrekey := by
  unfold bhDecodePreKeyMsgE at h
  cases hraw : bhDecodePreKeyMsgERaw c with
  | none =>
      rw [hraw] at h
      cases h
  | some m' =>
      rw [hraw] at h
      dsimp only at h
      split_ifs at h with heq
      injection h with h
      subst h
      have hc := beq_iff_eq.mp heq
      exact ⟨hc, by
        rw [hc]
        rfl⟩

theorem bhDecodePreKeyMsgE_head_ne_kg {c : Bytes}
    (h : c.head? ≠ some CryptoVerification.E2E.wirePrekey) : bhDecodePreKeyMsgE c = none := by
  cases hdec : bhDecodePreKeyMsgE c with
  | none => rfl
  | some m => exact absurd (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).2 h

private def PqPartyCoreEq (hdr : SignalPqxdh.HandshakeHdr) (p₁ p₂ : PqParty) : Prop :=
  p₁.party = p₂.party ∧ p₁.me = p₂.me ∧ p₁.peerId = p₂.peerId ∧ p₁.session = p₂.session ∧
  (p₁.party = .B → p₁.session = none →
    p₁.signed = p₂.signed ∧ p₁.kyberLastResort = p₂.kyberLastResort ∧
    List.lookup 1#32 p₁.kyberOneTime = none ∧ p₂.kyberOneTime = [] ∧
    (∀ id, hdr.opkId? = some id → List.lookup id.toBitVec p₁.oneTime = List.lookup id.toBitVec p₂.oneTime))

private theorem pqInitModel_coreEq {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr} {p₁ p₂ : PqParty}
    (hp : p₁.party = p₂.party) (hme : p₁.me = p₂.me) (hpeer : p₁.peerId = p₂.peerId)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    (pqInitModel X W p₁ b t = some none ∧ pqInitModel X W p₂ b t = some none) ∨
    (∃ p₁' p₂' x g, pqInitModel X W p₁ b t = some (some (p₁', [])) ∧ pqInitModel X W p₂ b t = some (some (p₂', [])) ∧
      p₁'.session = some (x, g) ∧ p₂'.session = some (x, g) ∧ PqPartyCoreEq hdr p₁' p₂') := by
  unfold pqInitModel PqParty.trusts
  rw [hpeer]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · have hinit : initiateState X W p₁.party p₁.me b t =
        initiateState X W p₂.party p₂.me b t := by rw [hp, hme]
    rw [hinit]
    cases CryptoVerification.E2E.initiateState X W p₂.party p₂.me b t with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some xg =>
        rcases xg with ⟨x, g⟩
        exact Or.inr ⟨{ p₁ with
            peerId := some ⟨⟨b.idPub⟩⟩
            session := some (x, g) },
          { p₂ with
            peerId := some ⟨⟨b.idPub⟩⟩
            session := some (x, g) }, x, g,
          rfl, rfl, rfl, rfl, hp, hme, rfl, rfl, fun _ h => by cases h⟩

private theorem pqSendModel_coreEq {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr}
    {p₁ p₂ : PqParty} (hcore : PqPartyCoreEq hdr p₁ p₂) (m r : List (BitVec 8)) :
    (pqSendModel W p₁ m r = none ∧ pqSendModel W p₂ m r = none) ∨
    (pqSendModel W p₁ m r = some none ∧ pqSendModel W p₂ m r = some none) ∨
    (∃ p₁' p₂' x g' wire, pqSendModel W p₁ m r = some (some (p₁', wire)) ∧
      pqSendModel W p₂ m r = some (some (p₂', wire)) ∧
      p₁'.session = some (x, g') ∧ p₂'.session = some (x, g') ∧ PqPartyCoreEq hdr p₁' p₂' ∧
      (∀ x0 g0, p₁.session = some (x0, g0) → x = x0) ∧
      lastResortUses p₁' = lastResortUses p₁) := by
  obtain ⟨hp, hme, hpeer, hsess, _⟩ := hcore
  unfold pqSendModel
  cases hs1 : p₁.session with
  | none =>
      rw [← hsess, hs1]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | some xg =>
      rcases xg with ⟨x, g⟩
      rw [← hsess, hs1]
      dsimp only
      cases CryptoGames.LibsignalSession.SessionState.messageEncrypt W.C protoSignalCodec
          (CryptoVerification.E2E.pqxdhSpqrSession W)
          ((CryptoVerification.E2E.pqxdhSessionParams W).sendAddrs g.party) m r g.session with
      | mk res s' =>
          cases res with
          | error e =>
              cases e
              all_goals simp
          | ok msg =>
              dsimp only
              cases g.session.remoteIdentity with
              | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | some k =>
                  dsimp only
                  have htr : p₁.trusts k = p₂.trusts k := by
                    unfold PqParty.trusts
                    rw [hpeer]
                  rw [htr]
                  cases p₂.trusts k
                  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inr ⟨_, _, x, { g with session := s' }, _, rfl, rfl, rfl, rfl,
                      ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩,
                      fun _ _ h0 => by
                        injection h0 with h1
                        exact (Prod.mk.inj h1).1, rfl⟩)

private theorem pqRecvWhisperModel_coreEq {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr}
    {p₁ p₂ : PqParty} (hcore : PqPartyCoreEq hdr p₁ p₂) (body : List (BitVec 8)) (rc : BitVec 256) :
    (pqRecvWhisperModel W p₁ body rc = none ∧ pqRecvWhisperModel W p₂ body rc = none) ∨
    (pqRecvWhisperModel W p₁ body rc = some none ∧ pqRecvWhisperModel W p₂ body rc = some none) ∨
    (∃ p₁' p₂' x g' pt, pqRecvWhisperModel W p₁ body rc = some (some (p₁', pt)) ∧
      pqRecvWhisperModel W p₂ body rc = some (some (p₂', pt)) ∧
      p₁'.session = some (x, g') ∧ p₂'.session = some (x, g') ∧ PqPartyCoreEq hdr p₁' p₂' ∧
      (∀ x0 g0, p₁.session = some (x0, g0) → x = x0) ∧
      lastResortUses p₁' = lastResortUses p₁) := by
  obtain ⟨hp, hme, hpeer, hsess, _⟩ := hcore
  unfold pqRecvWhisperModel pqxdhSessionDecryptModel PqParty.trusts
  cases hs1 : p₁.session with
  | none =>
      rw [← hsess, hs1]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | some xg =>
      rcases xg with ⟨x, g⟩
      rw [← hsess, hs1]
      dsimp only
      cases SignalMessage.tryFrom protoSignalCodec body with
      | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | ok msg =>
          dsimp only
          cases CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C
              (CryptoVerification.E2E.pqxdhSpqrSession W)
              ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with
          | mk res s' =>
              cases res with
              | error e =>
                  cases e
                  all_goals simp
              | ok pt =>
                  dsimp only
                  cases s'.remoteIdentity with
                  | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                  | some k =>
                      dsimp only
                      rw [hpeer]
                      split_ifs
                      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                      · exact Or.inr (Or.inr ⟨_, _, x, { g with session := s' }, pt, rfl, rfl, rfl, rfl,
                          ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩,
                          fun _ _ h0 => by
                            injection h0 with h1
                            exact (Prod.mk.inj h1).1, rfl⟩)

private theorem pqRecvPrekeyModel_coreEq_some {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr} {p₁ p₂ : PqParty}
    {x : CryptoVerification.E2E.RecordExtras} {g : CryptoGames.LibsignalSession.GhostState Bytes}
    (hcore : PqPartyCoreEq hdr p₁ p₂) (hs1 : p₁.session = some (x, g))
    (m : CryptoVerification.E2E.PreKeyMessageFields) (rc : BitVec 256) :
    (pqRecvPrekeyModel X W p₁ m rc = none ∧ pqRecvPrekeyModel X W p₂ m rc = none) ∨
    (pqRecvPrekeyModel X W p₁ m rc = some none ∧ pqRecvPrekeyModel X W p₂ m rc = some none) ∨
    (∃ p₁' p₂' g' pt, pqRecvPrekeyModel X W p₁ m rc = some (some (p₁', pt)) ∧
      pqRecvPrekeyModel X W p₂ m rc = some (some (p₂', pt)) ∧
      p₁'.session = some (x, g') ∧ p₂'.session = some (x, g') ∧ PqPartyCoreEq hdr p₁' p₂' ∧
      lastResortUses p₁' = lastResortUses p₁) := by
  obtain ⟨hp, hme, hpeer, hsess, _⟩ := hcore
  unfold pqRecvPrekeyModel
  cases SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ok inner =>
      dsimp only
      have htr : p₁.trusts ⟨⟨m.idPub⟩⟩ = p₂.trusts ⟨⟨m.idPub⟩⟩ := by
        unfold PqParty.trusts
        rw [hpeer]
      rw [htr, ← hsess, hs1]
      cases p₂.trusts ⟨⟨m.idPub⟩⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases SessionState.tryDecryptFromRecord W.C
            (pqxdhSpqrSession W)
            ((pqxdhSessionParams W).expectedAddrs g.party) inner .preKey rc g.session with
        | mk res s' =>
            cases res with
            | error e =>
                cases e
                all_goals simp
            | ok pt =>
                exact Or.inr (Or.inr ⟨_, _, { g with session := s' }, pt, rfl, rfl, rfl, rfl,
                  ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private theorem pqRecvPrekeyModel_coreEq_none {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr} {p₁ p₂ : PqParty}
    (hcore : PqPartyCoreEq hdr p₁ p₂) (hpB : p₁.party = .B) (hs1 : p₁.session = none)
    (hklr_len : p₁.kyberLastResort.length ≤ 1) (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hkpk : m.kpkId = 1#32) (hopk : m.opkId = hdr.opkId?.map UInt32.toBitVec) (rc : BitVec 256) :
    (pqRecvPrekeyModel X W p₁ m rc = none ∧ pqRecvPrekeyModel X W p₂ m rc = none) ∨
    (pqRecvPrekeyModel X W p₁ m rc = some none ∧ pqRecvPrekeyModel X W p₂ m rc = some none) ∨
    (∃ p₁' p₂' x' g' pt, pqRecvPrekeyModel X W p₁ m rc = some (some (p₁', pt)) ∧
      pqRecvPrekeyModel X W p₂ m rc = some (some (p₂', pt)) ∧
      p₁'.session = some (x', g') ∧ p₂'.session = some (x', g') ∧ PqPartyCoreEq hdr p₁' p₂' ∧
      x'.aliceBaseKey = djbKey m.baseKey ∧ (SignalMessage.tryFrom protoSignalCodec m.inner).isOk = true ∧
      lastResortUses p₁' ≤ lastResortUses p₁ + 1) := by
  obtain ⟨hp, hme, hpeer, hsess, hB⟩ := hcore
  obtain ⟨hsig, hklr, hkot1, hkot2, hopk_lu⟩ := hB hpB hs1
  have hpk_eq : CryptoVerification.SignalSession.preKeysNamedBy p₁ m =
      preKeysNamedBy p₂ m := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    rw [hsig, hkpk, hkot1, hkot2, hklr]
    dsimp only
    cases List.lookup m.spkId p₂.signed
    · rfl
    cases (List.lookup 1#32 p₂.kyberLastResort).map Prod.fst
    · rfl
    dsimp only
    cases hopk_h : hdr.opkId? with
    | none => simp [hopk, hopk_h]
    | some id => simp [hopk, hopk_h, hopk_lu id hopk_h]
  unfold pqRecvPrekeyModel PqParty.trusts
  cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ok inner =>
      dsimp only
      rw [hpeer, ← hsess, hs1, hpk_eq]
      split_ifs
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases preKeysNamedBy p₂ m with
        | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | some k =>
            dsimp only
            have hrec_eq : recvPrekeyState X W p₁.party p₁.me k m rc =
                recvPrekeyState X W p₂.party p₂.me k m rc := by rw [hp, hme]
            rw [hrec_eq]
            cases hrec : CryptoVerification.E2E.recvPrekeyState X W p₂.party p₂.me k m rc with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some opt =>
                cases opt with
                | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                | some res =>
                    rcases res with ⟨x', g', pt⟩
                    dsimp only
                    have habk : x'.aliceBaseKey = djbKey m.baseKey := by
                      unfold recvPrekeyState at hrec
                      rw [htry] at hrec
                      dsimp only at hrec
                      split_ifs at hrec
                      · simp at hrec
                      cases hak : SignalPqxdh.Model.acceptKeys (modelPrims X W)
                          (acceptInput W p₂.me k m) with
                      | none => simp [hak] at hrec
                      | some _ =>
                          rw [hak] at hrec
                          dsimp only at hrec
                          cases hdec : SessionState.tryDecryptFromRecord W.C
                              (pqxdhSpqrSession W)
                              ((pqxdhSessionParams W).expectedAddrs p₂.party)
                              inner .preKey rc _ with
                          | mk rdec _ =>
                              rw [hdec] at hrec
                              cases rdec with
                              | error e =>
                                  cases e
                                  all_goals simp at hrec
                              | ok _ =>
                                  rcases Prod.mk.inj (Option.some.inj (Option.some.inj hrec)) with ⟨rfl, _, _⟩
                                  rfl
                    have hmk_iff : (markKyberUsed p₁ m = none ∧ markKyberUsed p₂ m = none) ∨
                        (∃ st1 st2, markKyberUsed p₁ m = some st1 ∧ markKyberUsed p₂ m = some st2 ∧
                          st1.party = st2.party ∧ st1.me = st2.me) := by
                      unfold markKyberUsed
                      rw [hkpk, hkot1, hkot2, hklr]
                      cases List.lookup 1#32 p₂.kyberLastResort
                      · exact Or.inl ⟨rfl, rfl⟩
                      · dsimp only
                        split_ifs
                        · exact Or.inl ⟨rfl, rfl⟩
                        · exact Or.inr ⟨_, _, rfl, rfl, hp, hme⟩
                    rcases hmk_iff with ⟨hmk1, hmk2⟩ | ⟨st1, st2, hmk1, hmk2, hstp, hstme⟩
                    · rw [hmk1, hmk2]
                      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                    · rw [hmk1, hmk2]
                      have hrm : (removeOpk st1 m).party = (removeOpk st2 m).party ∧
                          (removeOpk st1 m).me = (removeOpk st2 m).me ∧
                          lastResortUses (removeOpk st1 m) = lastResortUses st1 := by
                        unfold removeOpk
                        cases m.opkId
                        all_goals exact ⟨hstp, hstme, rfl⟩
                      refine Or.inr (Or.inr ⟨_, _, x', g', pt, rfl, rfl, rfl, rfl,
                        ⟨hrm.1, hrm.2.1, rfl, rfl, fun _ h => by cases h⟩, habk, rfl, ?_⟩)
                      change lastResortUses (removeOpk st1 m) ≤ _
                      rw [hrm.2.2]
                      unfold markKyberUsed at hmk1
                      rw [hkpk, hkot1] at hmk1
                      cases hl : p₁.kyberLastResort with
                      | nil => simp [hl] at hmk1
                      | cons e tl =>
                          cases tl with
                          | cons _ _ => simp [hl] at hklr_len
                          | nil =>
                              rw [hl] at hmk1
                              cases hlu : List.lookup 1#32 [e] with
                              | none => simp [hlu] at hmk1
                              | some _ =>
                                  rw [hlu] at hmk1
                                  dsimp only at hmk1
                                  split_ifs at hmk1
                                  rcases Option.some.inj hmk1 with rfl
                                  rcases e with ⟨i, k0, s0⟩
                                  unfold lastResortUses
                                  rw [hl]
                                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                                  split_ifs
                                  all_goals simp

/-! ### Single-call CLI-to-model step bridges (`init`, `send`, `recv`, `cliOracleImplRM`) -/

private def KgPartyRel (n : Nat) (hdr : SignalPqxdh.HandshakeHdr) (P : Party)
    (s₁ : KeygenCliPartyState) (s₂ : KgModPartyState) : Prop :=
  s₁.bin = s₂.bin ∧ s₁.bin.party = P ∧ s₁.paths = cliKeygenPartyPaths P n ∧
  ∃ pq₁ : PqParty,
    KeygenDirInv realPEParams P n pq₁ s₁.dir ∧
    lastResortUses pq₁ ≤ 1 ∧ pq₁.kyberLastResort.length ≤ 1 ∧
    PqPartyCoreEq hdr pq₁ s₂.pq ∧
    match pq₁.session with
    | none =>
      P = .B ∧ s₁.bin.bytes = [] ∧ s₁.bin.epochs =
        { epoch := 0
          chains := [] } ∧ lastResortUses pq₁ = 0
    | some (x, g) =>
      s₁.bin.bytes = encodeRecordUnderExtras (fun _ => x) g ∧
        (P = .B → 0 < s₁.bin.epochs.epoch ∧ x.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk))

private theorem filesOf_append_nonPub_right {dir extra : List (String × List (BitVec 8))}
    (hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_npub : ∀ f ∈ extra, isPublicPath f.1 = false) {p : String} (hpub : isPublicPath p = true) :
    filesOf (dir ++ extra) p = filesOf dir p := by
  have hkeys_all : ∀ f ∈ dir ++ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra f)
  by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hpk hkeys_all, filesOf_eq_last_kg _ p hpk hkeys_dir, List.reverse_append,
      List.find?_append]
    have hnone : extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none :=
      List.find?_eq_none.mpr fun e he hm => by
        have h1 := hextra_npub e (List.mem_reverse.mp he)
        unfold isPublicPath at h1 hpub
        rw [eq_of_beq hm, hpub] at h1
        cases h1
    rw [hnone]
    rfl
  · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_all hpk, filesOf_of_not_isKeygenFsKey _ p hkeys_dir hpk]

private theorem filesOf_append_coins_pub {P : Party} {n : Nat} {dir : List (String × List (BitVec 8))}
    {st : PqParty} (hInv : KeygenDirInv realPEParams P n st dir) (coins : List (BitVec 8))
    {p : String} (hpub : isPublicPath p = true) :
    filesOf (dir ++ [] ++ [(coinsFile, coins)]) p = filesOf dir p := by
  rw [List.append_nil]
  exact filesOf_append_nonPub_right (fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hInv.2.2.1 f hf).1)
    (fun f hf => by
      rw [List.mem_singleton] at hf
      subst hf
      exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩)
    (fun f hf => by
      rw [List.mem_singleton] at hf
      subst hf
      unfold isPublicPath
      rw [norm_coinsFile]
      rfl) hpub

private theorem pqStep_klr_len {X : UnreachedPqxdhPrimitives}
    {W : PEParams} {pq₁ pq₁' : PqParty} (hstep : PqStep X W pq₁ pq₁') (hklr : pq₁.kyberLastResort.length ≤ 1) :
    pq₁'.kyberLastResort.length ≤ 1 := by
  have hlen := congrArg List.length (CryptoVerification.SignalSession.pqStep_preserves_shape hstep).2.2.2.2.2.1
  simp only [List.length_map] at hlen
  omega

private theorem pqInputs_files_kg (pq₁ : PqParty) (extra : List (String × List (BitVec 8))) (coins : List (BitVec 8))
    (hextra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1)) :
    ∀ f ∈ encodeDir realPEParams pq₁ ++ extra ++ [(coinsFile, coins)],
      IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (h1 | h2) | rfl
  · exact isKeygenFsKey_encodeDir realPEParams pq₁ f h1
  · exact hextra f h2
  · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩

private theorem keygenRun_coinsOnly_via_hDir {run₀ : CliRun} {P : Party} {n : Nat}
    {st : PqParty} {dir : List (String × List (BitVec 8))} {cmd : Cmd}
    {coins stdin : List (BitVec 8)} {i₁ : Inputs}
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams) (hInv : KeygenDirInv realPEParams P n st dir)
    (hDom : KgSpecDom realPEParams i₁) (hargv : i₁.argv = cmd.argv) (hstdin : i₁.stdin = stdin)
    (hdirs : i₁.dirs = (cliKeygenDirInputs dir cmd [] coins stdin).dirs) (hcmd : ∀ a d, cmd ≠ .init a d)
    (hfiles : i₁.files = encodeDir realPEParams st ++ [] ++ [(coinsFile, coins)])
    (hcoins : coins.length ≤ fileCapBytes) :
    ∃ o₁ o₂, run₀ i₁ = some o₁ ∧ run₀ (cliKeygenDirInputs dir cmd [] coins stdin) = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf (cliKeygenDirInputs dir cmd [] coins stdin).files) o₁ o₂ :=
  keygenRun_via_hDir hDir hInv hDom hargv hstdin hdirs (fun a d h => absurd h (hcmd a d)) hfiles
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) hcoins

private theorem cliKeygenAfter_pqStep_exact {X : UnreachedPqxdhPrimitives} {P : Party} {n : Nat} (hn : n ≤ 100)
    {st st' : PqParty} {dir : List (String × List (BitVec 8))} {i₁ i₂ : Inputs} {out : List (BitVec 8)} {o₂ : Outcome}
    {x : RecordExtras} {g : GhostState Bytes}
    (hInv : KeygenDirInv realPEParams P n st dir) (hstep : PqStep X realPEParams st st')
    (hlr : lastResortUses st' ≤ 1) (hs' : st'.session = some (x, g))
    (hi₁_keys : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hi₂_pub : ∀ p, isPublicPath p = true → filesOf i₂.files p = filesOf dir p)
    (hODRE : OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) (.exited 0 out (filesOf (i₁.files ++
      encodeDir realPEParams st'))) o₂) :
    ∃ dir', cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) =
      some (dir', encodeRecordUnderExtras (fun _ => x) g, out) ∧ KeygenDirInv realPEParams P n st' dir' := by
  obtain ⟨dir', x', g', hs'', haft, hInv'⟩ := cliKeygenAfter_of_pqStep hn hInv hstep (by omega) hi₁_keys hi₂_pub hODRE
  rcases Prod.mk.inj (Option.some.inj (hs'.symm.trans hs'')) with ⟨rfl, rfl⟩
  exact ⟨dir', haft, hInv'⟩

private theorem cliKeygenInitM_eq_kgModInit {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {n : Nat} (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {hdr : SignalPqxdh.HandshakeHdr} {stA_pre stA_min : PqParty} {dirA : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv realPEParams .A n stA_pre dirA) (hsess : stA_pre.session = none)
    (hlr : lastResortUses stA_pre ≤ 1) (hklr : stA_pre.kyberLastResort.length ≤ 1)
    (hp2 : stA_min.party = .A) (hme : stA_pre.me = stA_min.me) (hpeer : stA_pre.peerId = stA_min.peerId)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    let opt1 :=
      (cliKeygenAfter .A (cliKeygenPartyPaths .A n)
        (run₀ (cliKeygenInitInp dirA ((publicBundleOf b).files bundleDir) t))).map
        fun (dir', recA, _) =>
          ({ bin :=
               { party := .A
                 bytes := recA
                 epochs :=
                   { epoch := 0
                     chains := [(⟨b.spkPub⟩, 0)] } }
             paths := cliKeygenPartyPaths .A n
             dir := dir' } : KeygenCliPartyState)
    let opt2 := kgModInit X realPEParams stA_min b t
    (opt1 = none ∧ opt2 = none) ∨ (∃ s₁ s₂, opt1 = some s₁ ∧ opt2 = some s₂ ∧ KgPartyRel n hdr .A s₁ s₂) := by
  dsimp only
  have hbn : ∀ f ∈ (publicBundleOf b).files bundleDir,
      IsKeygenFsKey (Arm64.normalizePath f.1) ∧ Arm64.hasLeadingSlash f.1 = false ∧
      Arm64.hasDotDot f.1 = false ∧ f.2.length ≤ fileCapBytes ∧ isPublicPath f.1 = false := by
    have hbun : ∀ s ∈ ["identity-key", "registration-id", "signed-pre-key", "kyber-pre-key", "one-time-pre-key"],
        Arm64.normalizePath (bundleDir ++ "/" ++ s) = ["bundle", s] ∧
        Arm64.hasLeadingSlash (bundleDir ++ "/" ++ s) = false ∧ Arm64.hasDotDot (bundleDir ++ "/" ++ s) = false ∧
        isPublicPath (bundleDir ++ "/" ++ s) = false := by decide
    have hmk : ∀ s, s ∈ ["identity-key", "registration-id", "signed-pre-key", "kyber-pre-key", "one-time-pre-key"] →
        ∀ (bs : List (BitVec 8)), bs.length ≤ fileCapBytes →
        IsKeygenFsKey (Arm64.normalizePath (bundleDir ++ "/" ++ s)) ∧
        Arm64.hasLeadingSlash (bundleDir ++ "/" ++ s) = false ∧ Arm64.hasDotDot (bundleDir ++ "/" ++ s) = false ∧
        bs.length ≤ fileCapBytes ∧ isPublicPath (bundleDir ++ "/" ++ s) = false := fun s hs _ hlen =>
      let ⟨h1, h2, h3, h4⟩ := hbun s hs
      ⟨Or.inr (Or.inl ⟨"bundle", s, h1, by decide⟩), h2, h3, hlen, h4⟩
    intro f hf
    have hlen := ((publicBundleOf_files_le_fileCap b bundleDir).1 f.1 f.2 hf).2
    simp only [PublicBundle.files, publicBundleOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | hopk
    · exact hmk "identity-key" (by decide) _ hlen
    · exact hmk "registration-id" (by decide) _ hlen
    · exact hmk "signed-pre-key" (by decide) _ hlen
    · exact hmk "kyber-pre-key" (by decide) _ hlen
    · cases hb : b.opk with
      | none => simp [hb] at hopk
      | some _ =>
          rw [hb, Option.map_some, List.mem_singleton] at hopk
          subst hopk
          exact hmk "one-time-pre-key" (by decide) _ hlen
  have hstA_p : stA_pre.party = .A := hInv.1.1
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir hDir hInv ⟨stA_pre, hInv.2.1, Or.inl ⟨hsess, b, t, rfl⟩⟩
    (cmd := .init (keygenPartyAddress .B) bundleDir) (extra := (publicBundleOf b).files bundleDir) (coins := t.toList)
    (stdin := [])
    (by
      unfold pqInitInputs pqInputs
      rw [hstA_p]
      rfl) rfl rfl
    (fun _ _ h => by
      injection h with _ h2
      exact h2.symm) rfl (fun f hf => (hbn f hf).1)
    (fun f hf => ⟨(hbn f hf).2.1, (hbn f hf).2.2.1, (hbn f hf).2.2.2.1⟩)
    (fun h => by
      unfold pqInitInputs pqInputs at h
      simp at h)
    (by
      rw [t.toList_length]
      unfold initiateTapeLen fileCapBytes
      omega)
  have hspec₁ := (hSpec stA_pre hInv.2.1).1 b t hsess
  rw [ho₁] at hspec₁
  injection hspec₁ with ho₁_eq
  subst ho₁_eq
  dsimp only [cliKeygenInitInp]
  rw [ho₂]
  rcases pqInitModel_coreEq (X := X) (W := realPEParams) (hdr := hdr) (hstA_p.trans hp2.symm) hme hpeer b t with
    ⟨hm1, hm2⟩ | ⟨p₁', p₂', x, g, hm1, hm2, hs1', hs2', hcore'⟩
  · left
    rw [cliKeygenAfter_of_nonZero_outcome (P := .A) (n := n) hODRE (by
      rw [hm1]
      intro _ _ h
      cases h)]
    unfold kgModInit
    rw [hm2]
    exact ⟨rfl, rfl⟩
  · right
    have hstep : PqStep X realPEParams stA_pre p₁' := PqStep.init b t p₁' [] hsess hm1
    have hlr_klr : lastResortUses p₁' ≤ 1 ∧ p₁'.kyberLastResort.length ≤ 1 := by
      unfold pqInitModel at hm1
      split_ifs at hm1
      · cases hm1
      cases hinit : CryptoVerification.E2E.initiateState X realPEParams stA_pre.party stA_pre.me b t with
      | none =>
          rw [hinit] at hm1
          cases hm1
      | some _ =>
          rw [hinit] at hm1
          simp only [Option.some.injEq, Prod.mk.injEq] at hm1
          rcases hm1 with ⟨rfl, -⟩
          exact ⟨hlr, hklr⟩
    have hi₂_pub : ∀ p, isPublicPath p = true →
        filesOf (cliKeygenDirInputs dirA (.init (keygenPartyAddress .B) bundleDir)
          ((publicBundleOf b).files bundleDir) t.toList []).files p = filesOf dirA p := fun p hpub => by
      change filesOf (dirA ++ (publicBundleOf b).files bundleDir ++ [(coinsFile, t.toList)]) p = _
      rw [List.append_assoc]
      exact filesOf_append_nonPub_right (fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A n f.1 (hInv.2.2.1 f hf).1)
        (fun f hf => (List.mem_append.mp hf).elim (fun h => (hbn f h).1) fun h => by
          rw [List.mem_singleton] at h
          subst h
          exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩)
        (fun f hf => (List.mem_append.mp hf).elim (fun h => (hbn f h).2.2.2.2) fun h => by
          rw [List.mem_singleton] at h
          subst h
          unfold isPublicPath
          rw [norm_coinsFile]
          rfl) hpub
    rw [hm1] at hODRE
    obtain ⟨dir', haft, hInv'⟩ := cliKeygenAfter_pqStep_exact hn hInv hstep hlr_klr.1 hs1'
      (pqInputs_files_kg stA_pre _ _ fun f hf => (hbn f hf).1) hi₂_pub hODRE
    rw [haft]
    unfold kgModInit
    rw [hm2]
    dsimp only
    rw [hs2']
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, p₁', hInv', hlr_klr.1, hlr_klr.2, hcore', by
      rw [hs1']
      exact ⟨rfl, fun h => by cases h⟩⟩

private theorem cliKeygenSendPure_eq_kgModSend {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {n : Nat} (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {hdr : SignalPqxdh.HandshakeHdr} {P : Party} {s₁ : KeygenCliPartyState} {s₂ : KgModPartyState}
    (hRel : KgPartyRel n hdr P s₁ s₂) {m : List (BitVec 8)} (hm : m.length < 10 ^ 6) (rs : BitVec 512) :
    ∃ (s₁' : KeygenCliPartyState) (s₂' : KgModPartyState) (wire : List (BitVec 8)),
      cliKeygenSendPure run₀ s₁ m rs = (s₁', wire) ∧ kgModSend realPEParams s₂ m rs = (s₂', wire) ∧
      KgPartyRel n hdr P s₁' s₂' := by
  obtain ⟨hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩ := hRel
  have hpq_p : pq₁.party = P := hInv.1.1
  let r64 : List.Vector (BitVec 8) 64 := ⟨coinBytes rs, coinBytes_length rs⟩
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_coinsOnly_via_hDir hDir hInv
    ⟨pq₁, hInv.2.1, Or.inr (Or.inl ⟨m, r64, by omega, rfl⟩)⟩
    (cmd := .send (keygenPartyAddress P.other)) (coins := coinBytes rs) (stdin := m)
    (by
      unfold pqSendInputs pqInputs
      rw [hpq_p]
      rfl) rfl rfl (fun _ _ h => by cases h) rfl
    (by
      rw [coinBytes_length]
      unfold fileCapBytes
      omega)
  have hspec₁ := (hSpec pq₁ hInv.2.1).2.1 m r64 (by omega)
  have hcap1 : ¬(m.length > stdinCapBytes) := by
    unfold stdinCapBytes
    omega
  have hcap2 : ¬(m.length > CryptoVerification.SignalSession.maxPlaintextBytes) := by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes
    omega
  rw [ho₁] at hspec₁
  simp only [hcap1, hcap2, ↓reduceIte] at hspec₁
  injection hspec₁ with ho₁_eq
  subst ho₁_eq
  have hrun₂ : run₀ (cliKeygenSendInp s₁ m rs) = some o₂ := by
    unfold cliKeygenSendInp
    rw [hp]
    exact ho₂
  have hcap_or : (decide (m.length > stdinCapBytes) ||
      decide (m.length > CryptoVerification.SignalSession.maxPlaintextBytes)) = false := by simp [hcap1, hcap2]
  have hfail : ∀ {o}, pqSendModel realPEParams pq₁ m (coinBytes rs) = o →
      pqSendModel realPEParams s₂.pq m (coinBytes rs) = o → (o = none ∨ o = some none) →
      ∃ s₁' s₂' wire, cliKeygenSendPure run₀ s₁ m rs = (s₁', wire) ∧ kgModSend realPEParams s₂ m rs = (s₂', wire) ∧
        KgPartyRel n hdr P s₁' s₂' := fun hm1 hm2 ho => by
    have hnz : ∀ out fs,
        pqxdhExpectedOutcome realPEParams (pqSendInputs realPEParams pq₁ m r64)
          (pqSendModel realPEParams pq₁ m r64.toList) ≠ .exited 0 out fs := by
      change ∀ out fs, pqxdhExpectedOutcome realPEParams _ (pqSendModel realPEParams pq₁ m (coinBytes rs)) ≠ _
      rw [hm1]
      rcases ho with rfl | rfl
      all_goals
        intro _ _ h
        cases h
    refine ⟨s₁, s₂, [], by
        unfold cliKeygenSendPure
        rw [hrun₂, hp, hpaths, cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE hnz],
      by
        unfold kgModSend
        rcases ho with rfl | rfl
        all_goals simp only [hcap_or, Bool.false_eq_true, ↓reduceIte, hm2],
      hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩
  rcases pqSendModel_coreEq (W := realPEParams) hcore m (coinBytes rs) with
    ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨pq₁', pq₂', x, g', wire, hm1, hm2, hs1', hs2', hcore', hx0, hlr'⟩
  · exact hfail hm1 hm2 (Or.inl rfl)
  · exact hfail hm1 hm2 (Or.inr rfl)
  · have hstep : PqStep X realPEParams pq₁ pq₁' := PqStep.send m r64 pq₁' wire (by omega) hm1
    rw [show pqSendModel realPEParams pq₁ m r64.toList = some (some (pq₁', wire)) from hm1] at hODRE
    have hi₂_pub : ∀ p, isPublicPath p = true →
        filesOf (cliKeygenDirInputs s₁.dir (.send (keygenPartyAddress P.other)) [] (coinBytes rs) m).files p =
          filesOf s₁.dir p :=
      fun _ hp => filesOf_append_coins_pub hInv (coinBytes rs) hp
    obtain ⟨dir', haft, hInv'⟩ := cliKeygenAfter_pqStep_exact hn hInv hstep (by omega) hs1'
      (pqInputs_files_kg pq₁ [] (coinBytes rs) fun _ h => by cases h) hi₂_pub hODRE
    refine ⟨{ bin :=
                { party := s₁.bin.party
                  bytes := encodeRecordUnderExtras (fun _ => x) g'
                  epochs := s₁.bin.epochs.send s₁.bin.party }
              paths := s₁.paths
              dir := dir' },
      { bin :=
          { party := s₂.bin.party
            bytes := encodeRecordUnderExtras (fun _ => x) g'
            epochs := s₂.bin.epochs.send s₂.bin.party }
        pq := pq₂' },
      wire,
      by
        unfold cliKeygenSendPure
        rw [hrun₂, hp, hpaths, haft],
      by
        unfold kgModSend
        simp only [hcap_or, Bool.false_eq_true, ↓reduceIte, hm2, hs2'],
      by rw [hbin], hp, hpaths, pq₁', hInv', by omega, pqStep_klr_len hstep hklr, hcore', ?_⟩
    rw [hs1']
    refine ⟨rfl, fun hPB => ?_⟩
    cases hs0 : pq₁.session with
    | none =>
        unfold pqSendModel at hm1
        rw [hs0] at hm1
        cases hm1
    | some xg0 =>
        rcases xg0 with ⟨x0, g0⟩
        rw [hs0] at hsess_inv
        obtain ⟨hep0, habk0⟩ := hsess_inv.2 hPB
        rw [hx0 x0 g0 hs0]
        refine ⟨?_, habk0⟩
        unfold CryptoVerification.E2E.EpochGhost.send
        dsimp only
        split_ifs
        all_goals omega

private theorem cliKeygenReceivePure_eq_kgModReceive {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {n : Nat} (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {l : Nat} {regIdA : BitVec 32} {hdr : SignalPqxdh.HandshakeHdr} (hkpk1 : hdr.pqspkId = 1)
    {P : Party} {s₁ : KeygenCliPartyState} {s₂ : KgModPartyState}
    (hRel : KgPartyRel n hdr P s₁ s₂) (c : List (BitVec 8)) (rc : BitVec 256) :
    (cliKeygenReceivePure run₀ l regIdA hdr s₁ c rc = none ∧ kgModReceive X realPEParams l regIdA hdr s₂ c rc = none) ∨
    (∃ (s₁' : KeygenCliPartyState) (s₂' : KgModPartyState) (t idx : Nat) (pt : Plain l),
      cliKeygenReceivePure run₀ l regIdA hdr s₁ c rc = some (s₁', t, idx, pt) ∧
      kgModReceive X realPEParams l regIdA hdr s₂ c rc = some (s₂', t, idx, pt) ∧ KgPartyRel n hdr P s₁' s₂') := by
  obtain ⟨hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩ := hRel
  have hpq_p : pq₁.party = P := hInv.1.1
  have hp2 : s₂.bin.party = P := by
    rw [← hbin]
    exact hp
  have hrun_step : KgSpecDom realPEParams (pqRecvInputs realPEParams pq₁ c rc) →
      ∃ o₁ o₂, run₀ (pqRecvInputs realPEParams pq₁ c rc) = some o₁ ∧ run₀ (cliKeygenRecvInp s₁ c rc) = some o₂ ∧
        OutcomeDirReadEquiv (filesOf (pqRecvInputs realPEParams pq₁ c rc).files)
          (filesOf (cliKeygenRecvInp s₁ c rc).files) o₁ o₂ := fun hdom => by
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_coinsOnly_via_hDir hDir hInv hdom
      (cmd := .recv (keygenPartyAddress P.other)) (coins := keyToBytes32 rc) (stdin := c)
      (by
        unfold pqRecvInputs pqInputs
        rw [hpq_p]
        rfl) rfl rfl (fun _ _ h => by cases h) rfl (by simp [keyToBytes32, fileCapBytes])
    exact ⟨o₁, o₂, ho₁,
      by
        unfold cliKeygenRecvInp
        rw [hp]
        exact ho₂,
      by
        unfold cliKeygenRecvInp
        rw [hp]
        exact hODRE⟩
  let mapRecv {α : Type} (o : Option (α × Nat × Nat × List (BitVec 8))) : Option (α × Nat × Nat × Plain l) :=
    o.map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)
  have hfail_nz : ∀ {o₁ o₂}, run₀ (cliKeygenRecvInp s₁ c rc) = some o₂ →
      OutcomeDirReadEquiv (filesOf (pqRecvInputs realPEParams pq₁ c rc).files)
        (filesOf (cliKeygenRecvInp s₁ c rc).files) o₁ o₂ →
      (∀ out fs, o₁ ≠ .exited 0 out fs) → kgModRecv X realPEParams s₂ c rc = none →
      mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = none ∧ mapRecv (kgModRecv X realPEParams s₂ c rc) = none :=
    fun ho₂ hODRE hnz hkg =>
      ⟨by
        unfold mapRecv cliKeygenRecvPure
        rw [hp, hpaths, ho₂, cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE hnz]
        rfl,
       by
        unfold mapRecv
        rw [hkg]
        rfl⟩
  have hfail_if : ∀ (hdom : KgSpecDom realPEParams (pqRecvInputs realPEParams pq₁ c rc)) {o₁ : Outcome},
      run₀ (pqRecvInputs realPEParams pq₁ c rc) = (if c.length > stdinCapBytes then
        some (.exited 2 [] (filesOf (pqRecvInputs realPEParams pq₁ c rc).files)) else some o₁) →
      (∀ out fs, o₁ ≠ .exited 0 out fs) → kgModRecv X realPEParams s₂ c rc = none →
      (mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = none ∧ mapRecv (kgModRecv X realPEParams s₂ c rc) = none) ∨
      ∃ s₁' s₂' t idx pt, mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = some (s₁', t, idx, pt) ∧
        mapRecv (kgModRecv X realPEParams s₂ c rc) = some (s₂', t, idx, pt) ∧ KgPartyRel n hdr P s₁' s₂' :=
    fun hdom {o₁} hspec hnz hkg => by
      obtain ⟨_, o₂, ho₁, ho₂, hODRE⟩ := hrun_step hdom
      rw [ho₁] at hspec
      refine Or.inl (hfail_nz ho₂ hODRE ?_ hkg)
      split_ifs at hspec
      · rcases Option.some.inj hspec with rfl
        intro _ _ hc0
        cases hc0
      · exact (Option.some.inj hspec) ▸ hnz
  have hdispatch : ∀ {m₁ m₂ : Option (Option (PqParty × List (BitVec 8)))},
      KgSpecDom realPEParams (pqRecvInputs realPEParams pq₁ c rc) →
      run₀ (pqRecvInputs realPEParams pq₁ c rc) = (if c.length > stdinCapBytes then
        some (.exited 2 [] (filesOf (pqRecvInputs realPEParams pq₁ c rc).files))
        else some (pqxdhExpectedOutcome realPEParams (pqRecvInputs realPEParams pq₁ c rc) m₁)) →
      (¬(c.length > stdinCapBytes) → kgModRecvModel X realPEParams s₂.pq c rc = m₂) →
      ((m₁ = none ∧ m₂ = none) ∨ (m₁ = some none ∧ m₂ = some none) ∨
        ∃ pq₁' pq₂' x' g' pt, m₁ = some (some (pq₁', pt)) ∧ m₂ = some (some (pq₂', pt)) ∧
          PqStep X realPEParams pq₁ pq₁' ∧ pq₁'.session = some (x', g') ∧ pq₂'.session = some (x', g') ∧
          PqPartyCoreEq hdr pq₁' pq₂' ∧ lastResortUses pq₁' ≤ 1 ∧
          (P = .B → x'.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk)) ∧
          ((∀ msg, (bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) ≠ some (.ok msg)) →
            P = .B → 0 < s₂.bin.epochs.epoch) ∧
          (∀ msg, (bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) = some (.ok msg) →
            P = .B → 0 < (s₂.bin.epochs.recv msg.senderRatchetKey).2.epoch)) →
      (mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = none ∧ mapRecv (kgModRecv X realPEParams s₂ c rc) = none) ∨
      ∃ s₁' s₂' t idx pt, mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = some (s₁', t, idx, pt) ∧
        mapRecv (kgModRecv X realPEParams s₂ c rc) = some (s₂', t, idx, pt) ∧ KgPartyRel n hdr P s₁' s₂' := by
    intro m₁ m₂ hdom hspec hmod hres
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step hdom
    rw [ho₁] at hspec
    by_cases hcap : c.length > stdinCapBytes
    · simp only [hcap, ↓reduceIte] at hspec
      injection hspec with h
      subst h
      exact Or.inl (hfail_nz ho₂ hODRE (fun _ _ hc0 => by cases hc0) (by
        unfold kgModRecv kgModRecvModel
        simp [hcap]))
    · simp only [hcap, ↓reduceIte] at hspec
      injection hspec with h
      subst h
      have hfail_m : (m₁ = none ∧ m₂ = none) ∨ (m₁ = some none ∧ m₂ = some none) →
          mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = none ∧ mapRecv (kgModRecv X realPEParams s₂ c rc) = none := by
        intro ho
        refine hfail_nz ho₂ hODRE ?_ ?_
        · rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩
          all_goals
            intro _ _ hc0
            cases hc0
        · unfold kgModRecv
          rw [hmod hcap]
          rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩
          all_goals rfl
      rcases hres with h0 | h1 |
        ⟨pq₁', pq₂', x', g', pt, rfl, hm2, hstep, hs1', hs2', hcore', hlr', habk', hep_n, hep_o⟩
      · exact Or.inl (hfail_m (Or.inl h0))
      · exact Or.inl (hfail_m (Or.inr h1))
      · have hi₂_pub : ∀ p, isPublicPath p = true →
            filesOf (cliKeygenRecvInp s₁ c rc).files p = filesOf s₁.dir p :=
          fun _ hpub => filesOf_append_coins_pub hInv (keyToBytes32 rc) hpub
        obtain ⟨dir', haft, hInv'⟩ := cliKeygenAfter_pqStep_exact hn hInv hstep hlr' hs1'
          (pqInputs_files_kg pq₁ [] (keyToBytes32 rc) fun _ h => by cases h) hi₂_pub hODRE
        have hrel_post : ∀ ep', (P = .B → 0 < ep'.epoch) →
            KgPartyRel n hdr P
              { bin :=
                  { party := P
                    bytes := encodeRecordUnderExtras (fun _ => x') g'
                    epochs := ep' }
                paths := cliKeygenPartyPaths P n
                dir := dir' }
              { bin :=
                  { party := s₂.bin.party
                    bytes := encodeRecordUnderExtras (fun _ => x') g'
                    epochs := ep' }
                pq := pq₂' } := fun ep' hep' =>
          ⟨by rw [hp2], rfl, rfl, pq₁', hInv', hlr', pqStep_klr_len hstep hklr, hcore',
            by
              rw [hs1']
              exact ⟨rfl, fun hPB => ⟨hep' hPB, habk' hPB⟩⟩⟩
        right
        unfold mapRecv cliKeygenRecvPure kgModRecv
        rw [hp, hpaths, ho₂, haft, hmod hcap, hm2]
        dsimp only
        rw [hs2', hbin]
        cases hinner : (bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
        | none => exact ⟨_, _, _, _, _, rfl, rfl, hrel_post _ (hep_n fun _ hm => by simp [hinner] at hm)⟩
        | some res =>
            cases res with
            | error _ => exact ⟨_, _, _, _, _, rfl, rfl, hrel_post _ (hep_n fun _ hm => by simp [hinner] at hm)⟩
            | ok msg => exact ⟨_, _, _, _, _, rfl, rfl, hrel_post _ (hep_o msg hinner)⟩
  have hep_recv_pos : ∀ (eg : EpochGhost) (rk : PublicKey),
      0 < eg.epoch → 0 < (eg.recv rk).2.epoch := fun eg rk h => by
    unfold EpochGhost.recv
    cases eg.chains.find? (·.1 == rk)
    all_goals
      dsimp only
      omega
  have hcall_whisper : (c.head? == some wireWhisper) = true → c.length < 2 ^ 32 →
      (mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = none ∧ mapRecv (kgModRecv X realPEParams s₂ c rc) = none) ∨
      ∃ s₁' s₂' t idx pt, mapRecv (cliKeygenRecvPure run₀ s₁ c rc) = some (s₁', t, idx, pt) ∧
        mapRecv (kgModRecv X realPEParams s₂ c rc) = some (s₂', t, idx, pt) ∧ KgPartyRel n hdr P s₁' s₂' :=
    fun hw hclen => by
      cases hc : c with
      | nil =>
          rw [hc] at hw
          cases hw
      | cons b0 body =>
          rw [hc] at hw
          have hb0 : b0 = wireWhisper := Option.some.inj (eq_of_beq hw)
          subst hb0
          have hblen : body.length < 2 ^ 32 := by
            rw [hc] at hclen
            simp at hclen
            omega
          have hdec_none : bhDecodePreKeyMsgE c = none := bhDecodePreKeyMsgE_head_ne_kg (by
            rw [hc]
            simp [wireWhisper, wirePrekey])
          have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.1 body rc hblen
          rw [← hc] at hspec₁
          rw [← hc]
          refine hdispatch ⟨pq₁, hInv.2.1, Or.inr (Or.inr (Or.inl ⟨body, rc, hblen, by rw [hc]⟩))⟩ hspec₁
            (fun hcap => by
              unfold kgModRecvModel
              rw [ite_eq_right (fun h => absurd h hcap), hdec_none, hc]) ?_
          rcases pqRecvWhisperModel_coreEq (W := realPEParams) hcore body rc with
            h0 | h1 | ⟨pq₁', pq₂', x, g', pt, hm1, hm2, hs1', hs2', hcore', hx0, hlr'⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · have hs0_info : P = .B → 0 < s₂.bin.epochs.epoch ∧ x.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk) :=
              fun hPB => by
                cases hs0 : pq₁.session with
                | none =>
                    unfold pqRecvWhisperModel at hm1
                    rw [hs0] at hm1
                    cases hm1
                | some xg0 =>
                    rcases xg0 with ⟨x0, g0⟩
                    rw [hs0] at hsess_inv
                    obtain ⟨hep0, habk0⟩ := hsess_inv.2 hPB
                    exact ⟨hbin ▸ hep0, (hx0 x0 g0 hs0) ▸ habk0⟩
            exact Or.inr (Or.inr ⟨pq₁', pq₂', x, g', pt, hm1, hm2, PqStep.recvWhisper body rc pq₁' pt hblen hm1,
              hs1', hs2', hcore', by omega, fun hPB => (hs0_info hPB).2, fun _ hPB => (hs0_info hPB).1,
              fun msg _ hPB => hep_recv_pos _ _ (hs0_info hPB).1⟩)
  unfold cliKeygenReceivePure kgModReceive
  cases hlen : cliKeygenLenOk c with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Or.inl ⟨trivial, trivial⟩
  | true =>
      have hclen_lt : c.length < 2 ^ 32 := by
        unfold cliKeygenLenOk shortCiphertext at hlen
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
        exact hlen.1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hp2]
      cases P with
      | A =>
          cases hpk : (c.head? == some msgTypePreKey) with
          | true =>
              simp only [↓reduceIte]
              exact Or.inl ⟨trivial, trivial⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hw : (c.head? == some wireWhisper) with
              | true => exact hcall_whisper hw hclen_lt
              | false =>
                  have hne_pk : c.head? ≠ some wirePrekey := fun h => by
                    have : (c.head? == some msgTypePreKey) = true := beq_iff_eq.mpr h
                    rw [this] at hpk
                    cases hpk
                  have hne_w : c.head? ≠ some wireWhisper := fun h => by
                    have : (c.head? == some wireWhisper) = true := beq_iff_eq.mpr h
                    rw [this] at hw
                    cases hw
                  exact hfail_if
                    ⟨pq₁, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rc, hclen_lt, hne_w, hne_pk, rfl⟩))))⟩
                    ((hSpec pq₁ hInv.2.1).2.2.2.2.1 c rc hclen_lt hne_w hne_pk)
                    (fun _ _ hc0 => by cases hc0)
                    (by
                      unfold kgModRecv kgModRecvModel
                      split_ifs
                      · rfl
                      rw [bhDecodePreKeyMsgE_head_ne_kg hne_pk]
                      cases hc : c with
                      | nil => rfl
                      | cons b0 _ =>
                          rw [hc] at hne_w
                          simp [beq_eq_false_iff_ne.mpr fun h => hne_w (congrArg some h)])
      | B =>
          rw [hbin]
          cases hdec : bhDecodePreKeyMsgE c with
          | none =>
              cases hmal : bhMalformedPreKeyForBob (!s₂.bin.bytes.isEmpty) hdr c with
              | true =>
                  simp only [↓reduceIte]
                  have hpre : (!s₂.bin.bytes.isEmpty) = false → pq₁.session = none := fun he => by
                    cases hs0 : pq₁.session with
                    | none => rfl
                    | some xg0 =>
                        rcases xg0 with ⟨x0, g0⟩
                        rw [hs0] at hsess_inv
                        rw [← hbin, hsess_inv.1, encodeRecordX_isEmpty_eq_false] at he
                        cases he
                  have hpost : (!s₂.bin.bytes.isEmpty) = true → ∀ x g, pq₁.session = some (x, g) →
                      x.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk) ∧ g.session.sessionVersion = 4#32 :=
                    fun _ x g hs0 => by
                      rw [hs0] at hsess_inv
                      obtain ⟨⟨g₀, hR, _, hgs⟩, _, _⟩ := hInv.2.1.1 x g hs0
                      exact ⟨(hsess_inv.2 rfl).2, by
                        rw [← hgs, (reachPq_invCli hR).sessionVersion_eq]
                        rfl⟩
                  obtain ⟨body, hc_eq, hrej⟩ :=
                    pksmRejectedAt_of_bhMalformedPreKeyForBob (st := pq₁) hmal hpre hpost
                  have hblen : body.length < 2 ^ 32 := by
                    rw [hc_eq] at hclen_lt
                    simp at hclen_lt
                    omega
                  have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.2.2 body rc hblen hrej
                  rw [← hc_eq] at hspec₁
                  exact hfail_if
                    ⟨pq₁, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨body, rc, hblen, hrej, by rw [hc_eq]⟩))))⟩
                    hspec₁ (fun _ _ hc0 => by cases hc0)
                    (by
                      unfold kgModRecv kgModRecvModel
                      split_ifs
                      · rfl
                      · rw [hdec, hc_eq]
                        simp [wirePrekey, wireWhisper])
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  split_ifs with h1 hw
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact hcall_whisper hw hclen_lt
                  · exact Or.inl ⟨rfl, rfl⟩
          | some m =>
              have hinner_lt : m.inner.length + 2048 < 2 ^ 32 := by
                unfold cliKeygenLenOk at hlen
                rw [hdec] at hlen
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
                exact hlen.2
              have hc_eq : c = wirePrekey :: m.bytes := (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1
              have hmod_pk : ¬(c.length > stdinCapBytes) →
                  kgModRecvModel X realPEParams s₂.pq c rc = pqRecvPrekeyModel X realPEParams s₂.pq m rc :=
                fun hcap => by
                unfold kgModRecvModel
                simp only [hcap, ↓reduceIte, hdec]
              cases hempty : (s₂.bin.bytes.isEmpty || s₂.bin.epochs.epoch == 0) with
              | true =>
                  simp only [↓reduceIte]
                  cases hexp : (c == msgTypePreKey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes) with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact Or.inl ⟨trivial, trivial⟩
                  | true =>
                      simp only [↓reduceIte]
                      have hs_none : pq₁.session = none := by
                        cases hs0 : pq₁.session with
                        | none => rfl
                        | some xg0 =>
                            rcases xg0 with ⟨x0, g0⟩
                            rw [hs0] at hsess_inv
                            obtain ⟨hbytes0, hB0⟩ := hsess_inv
                            obtain ⟨hep0, _⟩ := hB0 rfl
                            rw [← hbin, hbytes0,
                              encodeRecordX_isEmpty_eq_false] at hempty
                            simp only [Bool.false_or, beq_iff_eq] at hempty
                            omega
                      have hm_eq : m = bhExpectedPreKeyMsg regIdA hdr m.inner := by
                        have h1 := hdec
                        rw [eq_of_beq hexp] at h1
                        change bhDecodePreKeyMsgE (wirePrekey :: _) = _ at h1
                        rw [bhDecodePreKeyMsgE_wirePrekey_kg] at h1
                        exact (Option.some.inj h1).symm
                      have hkpk_m : m.kpkId = 1#32 := by
                        rw [hm_eq]
                        unfold bhExpectedPreKeyMsg
                        rw [hkpk1]
                        rfl
                      have hopk_m : m.opkId = hdr.opkId?.map UInt32.toBitVec := by
                        rw [hm_eq]
                        unfold bhExpectedPreKeyMsg
                        cases hdr.opkId? with
                        | none => rfl
                        | some v =>
                            dsimp only [Option.map_some]
                            congr 1
                            apply BitVec.eq_of_toNat_eq
                            simp
                      have hmatch : ∀ x g, pq₁.session = some (x, g) →
                          PqSessionMatches x g m := fun _ _ h => by
                        rw [hs_none] at h
                        cases h
                      have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.1 m rc hinner_lt hmatch
                      rw [← hc_eq] at hspec₁
                      refine hdispatch
                        ⟨pq₁, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hinner_lt, hmatch, by rw [hc_eq]⟩)))⟩
                        hspec₁ hmod_pk ?_
                      rcases pqRecvPrekeyModel_coreEq_none (X := X) (W := realPEParams) hcore hpq_p hs_none hklr m
                          hkpk_m hopk_m rc with
                        h0 | h1 | ⟨pq₁', pq₂', x', g', pt, hm1, hm2, hs1', hs2', hcore', habk', htry_ok, hlr_add⟩
                      · exact Or.inl h0
                      · exact Or.inr (Or.inl h1)
                      · rw [hs_none] at hsess_inv
                        obtain ⟨_, _, hep0_eq, hlr0⟩ := hsess_inv
                        refine Or.inr (Or.inr ⟨pq₁', pq₂', x', g', pt, hm1, hm2,
                          PqStep.recvPrekey m rc pq₁' pt hinner_lt hmatch hm1, hs1', hs2', hcore', by omega,
                          fun _ => by
                            rw [habk', hm_eq]
                            rfl, ?_, ?_⟩)
                        · intro hno _
                          cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
                          | error _ =>
                              rw [htry] at htry_ok
                              cases htry_ok
                          | ok msg =>
                              exact absurd (by
                                unfold bhWireInnerBytes
                                rw [hdec]
                                simp [htry]) (hno msg)
                        · intro msg _ _
                          rw [← hbin, hep0_eq]
                          unfold EpochGhost.recv
                          simp
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hhdr : (bhHdrOfPreKeyMsg m == hdr) with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact Or.inl ⟨trivial, trivial⟩
                  | true =>
                      simp only [↓reduceIte]
                      cases hs0 : pq₁.session with
                      | none =>
                          rw [hs0] at hsess_inv
                          rw [← hbin, hsess_inv.2.1] at hempty
                          simp at hempty
                      | some xg0 =>
                          rcases xg0 with ⟨x0, g0⟩
                          rw [hs0] at hsess_inv
                          obtain ⟨hep0, habk0⟩ := hsess_inv.2 rfl
                          have hbk_m : m.baseKey = u8Vec 32 hdr.ekAPk := by
                            have h1 := congrArg SignalPqxdh.HandshakeHdr.ekAPk (eq_of_beq hhdr)
                            dsimp only [bhHdrOfPreKeyMsg] at h1
                            rw [← h1, u8Vec_vecU8]
                          have hmatch : ∀ x g, pq₁.session = some (x, g) →
                              PqSessionMatches x g m := fun x g hsg => by
                            rw [hs0] at hsg
                            injection hsg with h
                            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                            obtain ⟨⟨_, hR, _, hgs⟩, _, _⟩ := hInv.2.1.1 x0 g0 hs0
                            exact ⟨by rw [habk0, hbk_m], by
                              rw [← hgs, (reachPq_invCli hR).sessionVersion_eq]⟩
                          have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.1 m rc hinner_lt hmatch
                          rw [← hc_eq] at hspec₁
                          refine hdispatch
                            ⟨pq₁, hInv.2.1,
                              Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hinner_lt, hmatch, by rw [hc_eq]⟩)))⟩
                            hspec₁ hmod_pk ?_
                          rcases pqRecvPrekeyModel_coreEq_some (X := X) (W := realPEParams) hcore hs0 m rc with
                            h0 | h1 | ⟨pq₁', pq₂', g', pt, hm1, hm2, hs1', hs2', hcore', hlr'⟩
                          · exact Or.inl h0
                          · exact Or.inr (Or.inl h1)
                          · exact Or.inr (Or.inr ⟨pq₁', pq₂', x0, g', pt, hm1, hm2,
                              PqStep.recvPrekey m rc pq₁' pt hinner_lt hmatch hm1, hs1', hs2', hcore', by omega,
                              fun _ => habk0, fun _ _ => hbin ▸ hep0, fun msg _ _ => hep_recv_pos _ _ (hbin ▸ hep0)⟩)

/-! ### `GameState` relation and `cliOracleImplRM` step bridge for Hop A1 -/

private def KgGameStateRel {ℓ : ℕ} (n : Nat) (hdr : SignalPqxdh.HandshakeHdr)
    (gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes) (gs₂ : GameState KgModPartyState (Plain ℓ) Bytes) : Prop :=
  cliKeygenMapGameState KeygenCliPartyState.bin gs₁ = cliKeygenMapGameState KgModPartyState.bin gs₂ ∧
  ∀ P, KgPartyRel n hdr P (gs₁.st P) (gs₂.st P)

private theorem kgGameStateRel_obs {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes} {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) {α : Type} (f : ∀ {St}, GameState St (Plain ℓ) Bytes → α)
    (hf : ∀ {St} (g : GameState St (Plain ℓ) Bytes) (p : St → BinState), f (cliKeygenMapGameState p g) = f g) :
    f gs₁ = f gs₂ := by
  rw [← hf gs₁ KeygenCliPartyState.bin, ← hf gs₂ KgModPartyState.bin, h.1]

private theorem kgGameStateRel_map {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes} {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂)
    (f : ∀ {St}, GameState St (Plain ℓ) Bytes → GameState St (Plain ℓ) Bytes)
    (hf : ∀ {St} (g : GameState St (Plain ℓ) Bytes) (p : St → BinState),
      cliKeygenMapGameState p (f g) = f (cliKeygenMapGameState p g)) :
    cliKeygenMapGameState KeygenCliPartyState.bin (f gs₁) =
      cliKeygenMapGameState KgModPartyState.bin (f gs₂) := by
  rw [hf, hf, h.1]

private theorem kgGameStateRel_bhAlignTransForBob {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes} {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (bobAcc : Bool) (regIdA : BitVec 32) (c : Bytes) :
    KgGameStateRel n hdr (bhAlignTransForBob bobAcc regIdA hdr c gs₁) (bhAlignTransForBob bobAcc regIdA hdr c gs₂) := by
  have htr : gs₁.trans = gs₂.trans := kgGameStateRel_obs h GameState.trans fun _ _ => rfl
  unfold bhAlignTransForBob
  rw [htr]
  split_ifs
  · exact h
  cases hpar : bhPartneredInnerBytes true regIdA hdr c with
  | none => exact h
  | some inner =>
      exact ⟨kgGameStateRel_map h
        (fun g => { g with trans := bhAlignTransList inner c gs₂.trans })
        (fun _ _ => rfl), h.2⟩

theorem stateT_run_lift_bind_kg {m : Type → Type} [Monad m] [LawfulMonad m]
    {σ α β : Type} (x : m α) (f : α → StateT σ m β) (s : σ) :
    ((StateT.lift x >>= f).run s) = x >>= fun a => (f a).run s := by
      simp [StateT.run_bind, StateT.run_lift]

theorem kgWriterT_run_liftM {α : Type} (p : ProbComp α) : (liftM p : CoinLogM α).run = (fun a => (a, [])) <$> p := rfl

theorem kgWriterT_run_liftM_bind {α β : Type} (p : ProbComp α) (f : α → CoinLogM β) :
    ((liftM p : CoinLogM α) >>= f).run = p >>= fun a => (f a).run := by
  rw [kgWriterT_run_bind, kgWriterT_run_liftM, bind_map_left]
  simp only [List.nil_append, id_map']

theorem kgWriterT_run_tell_bind {α : Type} (w : List (BitVec 512)) (f : PUnit → CoinLogM α) :
    ((MonadWriter.tell w : CoinLogM PUnit) >>= f).run = (fun (a, w') => (a, w ++ w')) <$> (f ()).run := by
  rw [kgWriterT_run_bind]
  change (pure ((), w) : ProbComp _) >>= _ = _
  rw [pure_bind]

private theorem cliOracleImplRM_hopA1_step {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {n ℓ qep : Nat} {Pt : Type}
    (hn : n ≤ 100) (hℓ : ℓ < 10 ^ 6)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {regIdA : BitVec 32} {hdr : SignalPqxdh.HandshakeHdr} (hkpk1 : hdr.pqspkId = 1)
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes} {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (hRel : KgGameStateRel n hdr gs₁ gs₂) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) {β : Type}
    (cont₁ : ((cliGameSmSpec ℓ (BitVec 512)).Range q × GameState KeygenCliPartyState (Plain ℓ) Bytes) ×
      List (BitVec 512) → ProbComp β)
    (cont₂ : ((cliGameSmSpec ℓ (BitVec 512)).Range q × GameState KgModPartyState (Plain ℓ) Bytes) ×
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r gs₁' gs₂' w, KgGameStateRel n hdr gs₁' gs₂' → cont₁ ((r, gs₁'), w) =ᵈ cont₂ ((r, gs₂'), w)) :
    let sc₁ := smSchemeCoinLogged (cliKeygenSchemePure run₀ ℓ regIdA hdr (gs₁.st .A) (gs₁.st .B))
    let sc₂ := smSchemeCoinLogged (kgModScheme X realPEParams ℓ regIdA hdr (gs₂.st .A) (gs₂.st .B))
    let cfg₁ := cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT
    let cfg₂ := kgModConfigSpkS (Msg := Plain ℓ) decT encT
    (((cliOracleImplRM KeygenCliPartyState.bin sc₁ (2 + 1) qep cfg₁ q).run gs₁).run >>= cont₁) =ᵈ
      (((cliOracleImplRM KgModPartyState.bin sc₂ (2 + 1) qep cfg₂ q).run gs₂).run >>= cont₂) := by
  intro sc₁ sc₂ cfg₁ cfg₂
  have htb : cliKeygenMapGameState (fun _ => (⟨.A, [], ⟨0, []⟩⟩ : BinState)) gs₁ =
      cliKeygenMapGameState (fun _ => (⟨.A, [], ⟨0, []⟩⟩ : BinState)) gs₂ :=
    congrArg (cliKeygenMapGameState fun _ => _) hRel.1
  have hst_upd : ∀ {s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
      {s₂ : GameState KgModPartyState (Plain ℓ) Bytes} (h : KgGameStateRel n hdr s₁ s₂) (P : Party)
      {p₁' p₂'}, KgPartyRel n hdr P p₁' p₂' →
      ∀ Q, KgPartyRel n hdr Q (Function.update s₁.st P p₁' Q) (Function.update s₂.st P p₂' Q) :=
    fun {_ _} h P {_ _} hp' Q => by
      by_cases hQP : Q = P
      · subst hQP
        simp [hp']
      · simp [hQP, h.2 Q]
  have hmap_upd : ∀ {s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
      {s₂ : GameState KgModPartyState (Plain ℓ) Bytes} (h : KgGameStateRel n hdr s₁ s₂) (P : Party)
      {p₁' p₂'}, KgPartyRel n hdr P p₁' p₂' →
      (fun Q => (Function.update s₁.st P p₁' Q).bin) = (fun Q => (Function.update s₂.st P p₂' Q).bin) :=
    fun {_ _} h P {_ _} hp' => funext fun Q => (hst_upd h P hp' Q).1
  have hwin : gs₁.win = gs₂.win := kgGameStateRel_obs hRel GameState.win fun _ _ => rfl
  have hb_eq : gs₁.b = gs₂.b := kgGameStateRel_obs hRel GameState.b fun _ _ => rfl
  have hch_eq : gs₁.chall = gs₂.chall := kgGameStateRel_obs hRel GameState.chall fun _ _ => rfl
  have hacc : ∀ {s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
      {s₂ : GameState KgModPartyState (Plain ℓ) Bytes} (h : KgGameStateRel n hdr s₁ s₂) (P : Party) {p₁' p₂'},
      KgPartyRel n hdr P p₁' p₂' → ∀ pos,
      KgGameStateRel n hdr (s₁.accept P p₁' pos) (s₂.accept P p₂' pos) := fun {_ _} h P {_ p₂'} hp' pos =>
    ⟨by
      have h1 := congrArg (fun g => g.accept P p₂'.bin pos) h.1
      have hst_acc : ∀ {St : Type} (s : GameState St (Plain ℓ) Bytes) (f : St → BinState) p',
          (fun Q => f (Function.update s.st P p' Q)) = Function.update (fun Q => f (s.st Q)) P (f p') :=
        fun s f p' => funext fun Q => by
          by_cases hQP : Q = P
          · subst hQP
            simp
          · simp [hQP]
      simpa only [cliKeygenMapGameState, GameState.accept, GameState.delete, hst_acc, hp'.1,
        Function.comp_def] using h1,
     hst_upd h P hp'⟩
  have hsetWin : ∀ {s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
      {s₂ : GameState KgModPartyState (Plain ℓ) Bytes}, KgGameStateRel n hdr s₁ s₂ →
      KgGameStateRel n hdr { s₁ with win := true } { s₂ with win := true } := fun h =>
    ⟨kgGameStateRel_map h (fun g => { g with win := true }) fun _ _ => rfl, h.2⟩
  have hleak_rel : ∀ {s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
      {s₂ : GameState KgModPartyState (Plain ℓ) Bytes}, KgGameStateRel n hdr s₁ s₂ → ∀ t,
      KgGameStateRel n hdr (s₁.leak t) (s₂.leak t) := fun h t =>
    ⟨by
      have h1 := congrArg (fun g => g.leak t) h.1
      simpa only [cliKeygenMapGameState, GameState.leak] using h1, h.2⟩
  have hepMgmt : ∀ P bad,
      (gs₁.epMgmt (2 + 1) qep P bad = none ∧ gs₂.epMgmt (2 + 1) qep P bad = none) ∨
      (∃ s₁ s₂, gs₁.epMgmt (2 + 1) qep P bad = some s₁ ∧ gs₂.epMgmt (2 + 1) qep P bad = some s₂ ∧
        KgGameStateRel n hdr s₁ s₂) := fun P bad => by
    unfold GameState.epMgmt
    rw [kgGameStateRel_obs hRel GameState.epoch fun _ _ => rfl,
      kgGameStateRel_obs hRel (fun g => g.safeCh (2 + 1) P) fun _ _ => rfl]
    split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨_, _, rfl, rfl, ⟨kgGameStateRel_map (hleak_rel hRel (gs₂.epoch P + 1)) (fun g =>
        { g with
          epoch := Function.update g.epoch P (g.epoch P + 1)
          idx := Function.update g.idx P 0 }) (fun _ _ => rfl), hRel.2⟩⟩
    · exact Or.inr ⟨_, _, rfl, rfl, ⟨kgGameStateRel_map hRel (fun g =>
        { g with
          epoch := Function.update g.epoch P (g.epoch P + 1)
          idx := Function.update g.idx P 0 }) (fun _ _ => rfl), hRel.2⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨gs₁, gs₂, rfl, rfl, hRel⟩
  have hpure : ∀ r,
      (((pure r : StateT _ CoinLogM _).run gs₁).run >>= cont₁) =ᵈ
        (((pure r : StateT _ CoinLogM _).run gs₂).run >>= cont₂) := fun r => by
    simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact hcont r gs₁ gs₂ [] hRel
  have hset_pure : ∀ {gs₁' gs₂'} (r : (cliGameSmSpec ℓ (BitVec 512)).Range q), KgGameStateRel n hdr gs₁' gs₂' →
      (((set gs₁' >>= fun _ => pure r : StateT _ CoinLogM _).run gs₁).run >>= cont₁) =ᵈ
        (((set gs₂' >>= fun _ => pure r : StateT _ CoinLogM _).run gs₂).run >>= cont₂) := fun r hRel' => by
    simp only [StateT.run_bind, StateT.run_pure]
    exact hcont r _ _ [] hRel'
  have hsend_tail : ∀ {s₁ s₂} (P : Party) (ep₁ : ℕ) (m : Plain ℓ) (coins : BitVec 512) (isChall : Bool)
      (c₁ : (Option Bytes × GameState KeygenCliPartyState (Plain ℓ) Bytes) × List (BitVec 512) → ProbComp β)
      (c₂ : (Option Bytes × GameState KgModPartyState (Plain ℓ) Bytes) × List (BitVec 512) → ProbComp β),
      (∀ r gs₁' gs₂' w, KgGameStateRel n hdr gs₁' gs₂' → c₁ ((r, gs₁'), w) =ᵈ c₂ ((r, gs₂'), w)) →
      KgGameStateRel n hdr s₁ s₂ → ep₁ = s₂.epoch P →
      (((StateT.lift (sc₁.send (s₁.st P) m coins) >>= fun x =>
          set (s₁.record (2 + 1) P x.1 ⟨⟨P, ep₁, s₁.idx P + 1⟩, m, x.2⟩ isChall) >>=
          fun _ => pure (some x.2)).run s₁).run >>= c₁) =ᵈ
        (((StateT.lift (sc₂.send (s₂.st P) m coins) >>= fun x =>
          set (s₂.record (2 + 1) P x.1 ⟨⟨P, s₂.epoch P, s₂.idx P + 1⟩, m, x.2⟩ isChall) >>=
          fun _ => pure (some x.2)).run s₂).run >>= c₂) := fun {s₁ s₂} P ep₁ m coins isChall c₁ c₂ hc hRel1 hep_eq => by
    obtain ⟨st₁', st₂', wire, hsend₁, hsend₂, hRelP⟩ := cliKeygenSendPure_eq_kgModSend (X := X) hn hSpec hDir
      (hRel1.2 P) (by
        rw [m.toList_length]
        exact hℓ) coins
    have hep1 : s₁.epoch = s₂.epoch := kgGameStateRel_obs hRel1 GameState.epoch fun _ _ => rfl
    have hidx1 : s₁.idx = s₂.idx := kgGameStateRel_obs hRel1 GameState.idx fun _ _ => rfl
    rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
    simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, bind_assoc,
      kgWriterT_run_tell_bind, StateT.run_bind, StateT.run_set, StateT.run_pure, kgWriterT_run_pure,
      pure_bind, map_pure, List.append_nil, hep_eq, hidx1]
    rw [hsend₁, hsend₂]
    refine hc (some wire) _ _ [coins] ⟨?_, hst_upd hRel1 P hRelP⟩
    have hst_rec : (fun Q => (Function.update s₁.st P st₁' Q).bin) =
        (fun Q => (Function.update s₂.st P st₂' Q).bin) := hmap_upd hRel1 P hRelP
    have hsafe : s₁.safeCh (2 + 1) P = s₂.safeCh (2 + 1) P :=
      kgGameStateRel_obs hRel1 (fun g => g.safeCh (2 + 1) P) fun _ _ => rfl
    have htL : s₁.tL = s₂.tL := kgGameStateRel_obs hRel1 GameState.tL fun _ _ => rfl
    have htr : s₁.trans = s₂.trans := kgGameStateRel_obs hRel1 GameState.trans fun _ _ => rfl
    have hch : s₁.chall = s₂.chall := kgGameStateRel_obs hRel1 GameState.chall fun _ _ => rfl
    have hco : s₁.comp = s₂.comp := kgGameStateRel_obs hRel1 GameState.comp fun _ _ => rfl
    have hma : s₁.maxAcc = s₂.maxAcc := kgGameStateRel_obs hRel1 GameState.maxAcc fun _ _ => rfl
    have hbb : s₁.b = s₂.b := kgGameStateRel_obs hRel1 GameState.b fun _ _ => rfl
    have hwn : s₁.win = s₂.win := kgGameStateRel_obs hRel1 GameState.win fun _ _ => rfl
    have hlk : s₁.leaks = s₂.leaks := kgGameStateRel_obs hRel1 GameState.leaks fun _ _ => rfl
    unfold cliKeygenMapGameState GameState.record
    simp [hst_rec, hsafe, hep1, hidx1, htL, htr, hch, hco, hma, hbb, hwn, hlk]
  rcases q with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change (((transmitRM sc₁ (2 + 1) qep cfg₁ (P, m, r)).run gs₁).run >>= cont₁) =ᵈ
      (((transmitRM sc₂ (2 + 1) qep cfg₂ (P, m, r)).run gs₂).run >>= cont₂)
    unfold transmitRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, htb, hwin]
    split_ifs
    any_goals exact hpure none
    rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc, stateT_run_lift_bind_kg,
      kgWriterT_run_liftM_bind, bind_assoc]
    refine EvalDistEq.bind_right _ fun ⟨coins, bad⟩ => ?_
    rcases hepMgmt P bad with ⟨h1, h2⟩ | ⟨_, _, h1, h2, hRel1⟩
    · rw [h1, h2]
      exact hpure none
    · rw [h1, h2]
      exact hsend_tail P _ m coins false cont₁ cont₂ hcont hRel1
        (congrFun (kgGameStateRel_obs hRel1 GameState.epoch fun _ _ => rfl) P)
  · change (((challRM sc₁ (2 + 1) qep cfg₁ (P, m₀, m₁, r)).run gs₁).run >>= cont₁) =ᵈ
      (((challRM sc₂ (2 + 1) qep cfg₂ (P, m₀, m₁, r)).run gs₂).run >>= cont₂)
    unfold challRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS,
      htb, hwin, hb_eq]
    cases (!(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK
      (cliKeygenMapGameState (fun _ => (⟨.A, [], ⟨0, []⟩⟩ : BinState)) gs₂) P)
    swap
    · simp only [↓reduceIte]
      exact hpure none
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases gs₂.win
    swap
    · simp only [↓reduceIte]
      exact hpure none
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc, stateT_run_lift_bind_kg,
      kgWriterT_run_liftM_bind, bind_assoc]
    refine EvalDistEq.bind_right _ fun ⟨coins, bad⟩ => ?_
    rcases hepMgmt P bad with ⟨h1, h2⟩ | ⟨_, s₂, h1, h2, hRel1⟩
    · rw [h1, h2]
      exact hpure none
    · rw [h1, h2]
      dsimp only
      rw [kgGameStateRel_obs hRel1 (fun g => g.safeCh (2 + 1) P) fun _ _ => rfl,
        kgGameStateRel_obs hRel1 GameState.epoch fun _ _ => rfl]
      cases (!s₂.safeCh (2 + 1) P ||
        !(bhConfigSpkS (Msg := Plain ℓ) decT encT).base.challAllowedIn (s₂.epoch P))
      swap
      · simp only [↓reduceIte]
        exact hpure none
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hsend_tail P (s₂.epoch P) (((bhConfigSpkS (Msg := Plain ℓ) decT encT).base.challMsg
        (s₂.epoch P)).getD (if gs₂.b then m₁ else m₀)) coins true cont₁ cont₂ hcont hRel1 rfl
  · change (((deliverRM sc₁ cfg₁ (P, c)).run gs₁).run >>= cont₁) =ᵈ
      (((deliverRM sc₂ cfg₂ (P, c)).run gs₂).run >>= cont₂)
    unfold deliverRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, hwin]
    split_ifs
    · exact hpure none
    rw [kgGameStateRel_obs hRel (fun g => g.inTransit P.other c) fun _ _ => rfl]
    cases gs₂.inTransit P.other c with
    | none => exact hpure none
    | some rec =>
        rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc, stateT_run_lift_bind_kg,
          kgWriterT_run_liftM_bind, bind_assoc]
        refine EvalDistEq.bind_right _ fun rc => ?_
        rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
        rcases cliKeygenReceivePure_eq_kgModReceive (X := X) (l := ℓ) hn hSpec hDir hkpk1 (hRel.2 P) c rc with
          ⟨h1, h2⟩ | ⟨_, _, _, _, _, h1, h2, hRelP⟩
        · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
          rw [h1, h2]
          dsimp only
          rw [htb]
          split_ifs
          · exact hset_pure (some .rejected) (hsetWin hRel)
          · exact hpure (some .rejected)
        · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
          rw [h1, h2]
          dsimp only
          rw [htb, hch_eq]
          cases ((bhConfigSpkS (Msg := Plain ℓ) decT encT).base.deliverWin &&
              (bhConfigSpkS (Msg := Plain ℓ) decT encT).must
                (cliKeygenMapGameState (fun _ => (⟨.A, [], ⟨0, []⟩⟩ : BinState)) gs₂) P rec &&
              !decide ((_, _, _) = (rec.pos.epoch, rec.pos.idx, rec.msg)))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hset_pure _ (hacc hRel P hRelP rec.pos)
          · simp only [↓reduceIte]
            exact hset_pure _ (hsetWin (hacc hRel P hRelP rec.pos))
  · change (((injectRM sc₁ (2 + 1) qep cfg₁ (P, c)).run gs₁).run >>= cont₁) =ᵈ
      (((injectRM sc₂ (2 + 1) qep cfg₂ (P, c)).run gs₂).run >>= cont₂)
    unfold injectRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS,
      hwin, kgGameStateRel_obs hRel (fun g => g.inTransit P.other c) fun _ _ => rfl,
      kgGameStateRel_obs hRel (fun g => g.safeInj (2 + 1)) fun _ _ => rfl]
    split_ifs
    · exact hpure none
    rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc, stateT_run_lift_bind_kg,
      kgWriterT_run_liftM_bind, bind_assoc]
    refine EvalDistEq.bind_right _ fun rc => ?_
    rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
    rcases cliKeygenReceivePure_eq_kgModReceive (X := X) (l := ℓ) hn hSpec hDir hkpk1 (hRel.2 P) c rc with
      ⟨h1, h2⟩ | ⟨_, _, t', i', pt', h1, h2, hRelP⟩
    · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
      rw [h1, h2]
      exact hpure (some .rejected)
    · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
      rw [h1, h2]
      dsimp only
      by_cases hq : qep + 1 < t'
      · simp only [hq, ↓reduceIte]
        exact hpure (some .rejected)
      · simp only [hq, ↓reduceIte,
          kgGameStateRel_obs hRel (fun g => g.trivial (2 + 1) ⟨P.other, t', i'⟩) fun _ _ => rfl]
        split_ifs
        · exact hset_pure (some (.accepted t' i' (some pt'))) (hacc hRel P hRelP ⟨P.other, t', i'⟩)
        · exact hset_pure (some .rejected) (hsetWin hRel)
        · exact hpure (some .rejected)
  · change ((liftM ((Option.map KeygenCliPartyState.bin <$> corrR cfg₁ P).run gs₁) : CoinLogM _).run >>=
      cont₁) =ᵈ
      ((liftM ((Option.map KgModPartyState.bin <$> corrR cfg₂ P).run gs₂) : CoinLogM _).run >>= cont₂)
    rw [kgWriterT_run_liftM, kgWriterT_run_liftM]
    unfold corrR
    simp only [StateT.run_map, StateT.run_bind, StateT.run_get, pure_bind, cfg₁, cfg₂, cliKeygenConfigSpkS,
      kgModConfigSpkS, hwin, htb,
      kgGameStateRel_obs hRel (fun g => g.corrAllowed P) fun _ _ => rfl,
      kgGameStateRel_obs hRel (fun g => inWindow g P) fun _ _ => rfl]
    split_ifs
    · simp only [StateT.run_pure, map_pure, pure_bind]
      exact hcont none gs₁ gs₂ [] hRel
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Option.map_some]
      rw [(hRel.2 P).1]
      exact hcont (some (gs₂.st P).bin) _ _ [] ⟨by
        have hst : (fun Q => (gs₁.st Q).bin) = (fun Q => (gs₂.st Q).bin) := funext fun Q => (hRel.2 Q).1
        have hep : gs₁.epoch = gs₂.epoch := kgGameStateRel_obs hRel GameState.epoch fun _ _ => rfl
        have hidx : gs₁.idx = gs₂.idx := kgGameStateRel_obs hRel GameState.idx fun _ _ => rfl
        have htL : gs₁.tL = gs₂.tL := kgGameStateRel_obs hRel GameState.tL fun _ _ => rfl
        have htr : gs₁.trans = gs₂.trans := kgGameStateRel_obs hRel GameState.trans fun _ _ => rfl
        have hco : gs₁.comp = gs₂.comp := kgGameStateRel_obs hRel GameState.comp fun _ _ => rfl
        have hma : gs₁.maxAcc = gs₂.maxAcc := kgGameStateRel_obs hRel GameState.maxAcc fun _ _ => rfl
        have hlk : gs₁.leaks = gs₂.leaks := kgGameStateRel_obs hRel GameState.leaks fun _ _ => rfl
        unfold cliKeygenMapGameState GameState.afterCorr GameState.leak
        simp [hst, hep, hidx, htL, htr, hch_eq, hco, hma, hb_eq, hwin, hlk], hRel.2⟩

/-! ### `pqKeygenModel` lookup helpers for Hop A1 `.startDR` -/

private theorem lookup_oneTime_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) (o : Fin n) :
    List.lookup (BitVec.ofNat 32 (o.val + 1)) (pqKeygenModel W xeddsaSign P n t).1.oneTime =
      some (some (CryptoGames.Ratchet.clampScalar (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 +
        352 * o.val)).take 32)))) := by
  have hmem : (BitVec.ofNat 32 (o.val + 1),
    some (CryptoGames.Ratchet.clampScalar (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 +
    352 * o.val)).take 32)))) ∈ (pqKeygenModel W xeddsaSign P n t).1.oneTime := by
    unfold pqKeygenModel
    simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range]
    exact ⟨o.val, o.isLt, rfl⟩
  have hgo : ∀ {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k0 : α) (v : β),
      (l.map Prod.fst).Nodup → (k0, v) ∈ l → List.lookup k0 l = some v := by
    intro _ _ _ _ l k0 v hnd hm
    induction l with
    | nil => cases hm
    | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [List.lookup]
        · have hne : (k0 == hd.1) = false := beq_eq_false_iff_ne.mpr fun h => by
            subst h
            exact hnd.1 (List.mem_map.mpr ⟨(hd.1, v), htl, rfl⟩)
          simp only [List.lookup, hne]
          exact ih hnd.2 htl
  exact hgo _ _ _ (pqKeygenModel_inSpecDomain W xeddsaSign P n hn t).2.2.2.1 hmem

/-! ### Hop A1 state relation and full driver simulation (`keygenCliExpCoinLogged =ᵈ keygenModelExpCoinLogged`) -/

private theorem list_find?_map_if_val {α β : Type} [BEq α] (l : List (α × β)) (k q : α) (g : β → β) :
    (l.map fun x => if x.1 == k then (x.1, g x.2) else (x.1, x.2)).find? (fun x => x.1 == q) =
      (l.find? (fun x => x.1 == q)).map fun x => if x.1 == k then (x.1, g x.2) else (x.1, x.2) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨idx, e⟩
      simp only [List.map_cons]
      cases hk : (idx == k)
      all_goals
        cases hp : (idx == q)
        all_goals simp [ih, hk, hp]

theorem st2_run_get_bind {σ τ α : Type} (f : σ → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((get >>= f).run s).run k) = ((f s).run s).run k := by simp [StateT.run_bind, StateT.run_get]

theorem st2_run_lift_get_bind {σ τ α : Type} (f : τ → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((StateT.lift get >>= f).run s).run k) = ((f k).run s).run k := by
      simp [StateT.run_bind, StateT.run_lift, StateT.run_get]

theorem st2_run_lift_prob_bind {σ τ α β : Type} (p : ProbComp α) (f : α →
    StateT σ (StateT τ CoinLogM) β) (s : σ) (k : τ) :
    ((((StateT.lift (liftM p) >>= f).run s).run k).run) = p >>= fun a => (((f a).run s).run k).run := by
  rw [stateT_run_lift_bind_kg]
  change (((StateT.lift (liftM p : CoinLogM α) >>= fun a => (f a).run s).run k).run) = _
  rw [stateT_run_lift_bind_kg]
  exact kgWriterT_run_liftM_bind p fun a => ((f a).run s).run k

theorem st2_run_lift_prob {σ τ α : Type} (p : ProbComp α) (s : σ) (k : τ) :
    ((((StateT.lift (liftM p) : StateT σ (StateT τ CoinLogM) α).run s).run k).run) = (fun a => (((a, s), k),
      [])) <$> p := by
  have h := st2_run_lift_prob_bind p (fun a => (pure a : StateT σ (StateT τ CoinLogM) α)) s k
  simp only [bind_pure, StateT.run_pure, kgWriterT_run_pure] at h
  rw [map_eq_bind_pure_comp]
  exact h

theorem st2_run_lift_set_bind {σ τ α : Type} (k' : τ) (f : PUnit → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((StateT.lift (set k') >>= f).run s).run k) = ((f ()).run s).run k' := by
      simp [StateT.run_bind, StateT.run_lift, StateT.run_set]

theorem st2_run_set_bind {σ τ α : Type} (s' : σ) (f : PUnit → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((set s' >>= f).run s).run k) = ((f ()).run s').run k := by simp [StateT.run_bind, StateT.run_set]

theorem st2_run_modify_bind {σ τ α : Type} (g : σ → σ) (f : PUnit → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((modify g >>= f).run s).run k) = ((f ()).run (g s)).run k := by
      simp [StateT.run_bind, StateT.run_modify]

theorem st2_run_lift_liftStateT_bind {σ τ α β : Type} (m : StateT τ ProbComp α) (f : α →
    StateT σ (StateT τ CoinLogM) β) (s : σ) (k : τ) :
    ((((StateT.lift (liftStateT m) >>= f).run s).run k).run) = (m.run k) >>= fun (a,
      k') => (((f a).run s).run k').run := by
  rw [stateT_run_lift_bind_kg]
  unfold liftStateT
  rw [StateT.run_bind]
  dsimp only [StateT.run]
  exact kgWriterT_run_liftM_bind (m.run k) fun x => ((f x.1).run s).run x.2

theorem st2_run_bind {σ τ α β : Type} (m : StateT σ (StateT τ CoinLogM) α) (f : α →
    StateT σ (StateT τ CoinLogM) β) (s : σ) (k : τ) :
    ((((m >>= f).run s).run k).run) =
      (((m.run s).run k).run) >>= fun (((a, s'), k'), w₁) => (fun (x, w₂) => (x,
        w₁ ++ w₂)) <$> (((f a).run s').run k').run := by
  simp only [StateT.run_bind, kgWriterT_run_bind]

theorem st2_run_liftQueryImplStateT2_bhNoExt_bind {S : SignalPqxdh.Setup} {ℓ : Nat} {α : Type}
    (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain) (f : (cliGameSmSpec ℓ (BitVec 512)).Range sq →
      KeygenCliDrvMT S ℓ CoinLogM α)
    (ds : KeygenCliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    ((((liftQueryImplStateT2 (n := CoinLogM) (CryptoVerification.E2E.bhNoExtWithSpqr (M := KeygenCliDrvM S ℓ)) sq >>=
      f).run ds).run kst).run) =
      (((f (bhSmDefaultWithSpqr sq)).run ds).run kst).run := by
  rw [st2_run_bind]
  change ((((liftM (pure ((bhSmDefaultWithSpqr sq, ds), kst)) : CoinLogM _)).run) >>= _) = _
  rw [kgWriterT_run_liftM]
  simp only [map_pure, pure_bind, List.nil_append, Prod.mk.eta,
    show (fun x : ((α × KeygenCliDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512) => x) =
      id from rfl, id_map]

private theorem list_forall₂_find?_key {α β γ : Type} {R : α × β → α × γ → Prop}
    (hkey : ∀ x y, R x y → x.1 = y.1) {l₁ : List (α × β)} {l₂ : List (α × γ)} (h : List.Forall₂ R l₁ l₂) (p : α →
      Bool) :
    (l₁.find? (fun x => p x.1) = none ∧ l₂.find? (fun y => p y.1) = none) ∨
    (∃ x y, l₁.find? (fun x => p x.1) = some x ∧ l₂.find? (fun y => p y.1) = some y ∧ R x y) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons x y _ _ hxy _ ih =>
      simp only [List.find?_cons, hkey x y hxy]
      cases p y.1
      · exact ih
      · exact Or.inr ⟨x, y, rfl, rfl, hxy⟩

private theorem list_forall₂_any {α β : Type} {R : α → β → Prop} {p₁ : α → Bool} {p₂ : β → Bool}
    (hp : ∀ x y, R x y → p₁ x = p₂ y) {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    l₁.any p₁ = l₂.any p₂ := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [List.any_cons, hp _ _ hxy, ih]

private theorem list_forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : Nat) :
    (l₁[i]? = none ∧ l₂[i]? = none) ∨ (∃ x y, l₁[i]? = some x ∧ l₂[i]? = some y ∧ R x y) := by
  induction h generalizing i with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hxy _ ih =>
      cases i with
      | zero => exact Or.inr ⟨_, _, rfl, rfl, hxy⟩
      | succ j => exact ih j

private def KgPrinPairRel {S : SignalPqxdh.Setup}
    (e₁ : Fin S.N_id × List (String × List (BitVec 8)))
    (e₂ : Fin S.N_id × Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.KeygenTapeParts S.N_opk) : Prop :=
  e₁.1 = e₂.1 ∧ ∃ (t : List.Vector (BitVec 8) (keygenTapeLen S.N_opk)),
    Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitKeygenTape S.N_opk t = e₂.2 ∧
    e₁.2 = cliKeygenReadBack (cliKeygenAllPaths S.N_opk) (filesOf (encodeKeygenOut realPEParams
      (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t).1
        (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t).2 t.toList))

private def KgInstRel {S : SignalPqxdh.Setup} {l : Nat} (n : Nat) (bi₁ : KeygenCliInst S l)
    (bi₂ : KgModInst S l) : Prop :=
  bi₁.sid = bi₂.sid ∧ bi₁.hdr = bi₂.hdr ∧ bi₁.hdr.pqspkId = 1 ∧ bi₁.idBBytes = bi₂.idBBytes ∧
  bi₁.respSlot = bi₂.respSlot ∧ bi₁.regIdA = bi₂.regIdA ∧ bi₁.regIdB = bi₂.regIdB ∧
  match bi₁.gs, bi₂.gs with
  | none, none => True
  | some gs₁, some gs₂ => KgGameStateRel n bi₁.hdr gs₁ gs₂
  | _, _ => False

theorem kgWriterT_run_map_liftM_pure_bind {α β γ : Type} (f : α → β) (a : α) (g : β → CoinLogM γ) :
    ((f <$> (liftM (pure a : ProbComp α) : CoinLogM α)) >>= g).run = (g (f a)).run := by
  rw [map_eq_bind_pure_comp, bind_assoc, kgWriterT_run_liftM_bind, pure_bind]
  simp only [Function.comp_apply, pure_bind]

theorem modelPrimsWithKeygen_sigSign :
    (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).sigSign = CryptoGames.XEdDSA.realXeddsaSign := rfl

private theorem pqKeygen_spk_sig_eq
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (idSkRaw spkSkRaw : List.Vector (BitVec 8) 32) (rSpk : List.Vector (BitVec 8) 64) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    vecU8 (realXeddsaSignVec (clampScalar idSkRaw)
      (djbKey (keyPairOf realPEParams.C (clampScalar spkSkRaw)).publicKey.bytes) rSpk) =
    P.sigSign (vecU8 (clampScalar idSkRaw)) (SignalPqxdh.encodeEC (P.x25519Base (vecU8 (clampScalar spkSkRaw))))
      (vecU8 rSpk) := by
  intro P
  have hmsg : toU8 (djbKey (keyPairOf realPEParams.C (clampScalar spkSkRaw)).publicKey.bytes) =
      SignalPqxdh.encodeEC (P.x25519Base (vecU8 (clampScalar spkSkRaw))) := by
    unfold djbKey SignalPqxdh.encodeEC
    simp only [toU8, List.map_cons]
    exact congrArg (0x05 :: ·) (realPEParams_keyPairOf_pub _)
  dsimp only [P]
  rw [modelPrimsWithKeygen_sigSign]
  exact (vecU8_realXeddsaSignVec hP (clampScalar idSkRaw) _ rSpk).trans (by rw [hmsg])

private theorem pqKeygen_kem_pair_eq (lrSeed : List.Vector (BitVec 8) 64) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (vecU8 (toByteVec 1568 (kyber1024KeyPair lrSeed.toList).1),
     vecU8 (toByteVec 3168 (kyber1024KeyPair lrSeed.toList).2)) =
    P.kemKeyGen (vecU8 lrSeed) :=
  (kyber1024KemKeyGen_vecU8 lrSeed).symm

private theorem pqKeygen_klr_sig_eq
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (idSkRaw : List.Vector (BitVec 8) 32) (lrSeed rLr : List.Vector (BitVec 8) 64) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    vecU8 (realXeddsaSignVec (clampScalar idSkRaw)
      (kyberKey (toByteVec 1568 (kyber1024KeyPair lrSeed.toList).1)) rLr) =
    P.sigSign (vecU8 (clampScalar idSkRaw)) (SignalPqxdh.encodeKEM (P.kemKeyGen (vecU8 lrSeed)).1)
      (vecU8 rLr) := by
  intro P
  have hmsg : toU8 (kyberKey (toByteVec 1568 (kyber1024KeyPair lrSeed.toList).1)) =
      SignalPqxdh.encodeKEM (P.kemKeyGen (vecU8 lrSeed)).1 := by
    have hpk1 : vecU8 (toByteVec 1568 (kyber1024KeyPair lrSeed.toList).1) = (P.kemKeyGen (vecU8 lrSeed)).1 := by
      have hkp : (vecU8 (toByteVec 1568 (kyber1024KeyPair lrSeed.toList).1),
          vecU8 (toByteVec 3168 (kyber1024KeyPair lrSeed.toList).2)) = P.kemKeyGen (vecU8 lrSeed) :=
        pqKeygen_kem_pair_eq lrSeed
      rw [← hkp]
    unfold kyberKey SignalPqxdh.encodeKEM
    simp only [toU8, List.map_cons]
    exact congrArg (List.cons (UInt8.ofBitVec 0x08#8)) hpk1
  dsimp only [P]
  rw [modelPrimsWithKeygen_sigSign]
  exact (vecU8_realXeddsaSignVec hP (clampScalar idSkRaw) _ rLr).trans (by rw [hmsg])

private theorem pqxdhKeyIndImpl_nonKey_det (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (q : SignalPqxdh.KeyIndQuery S)
    (hq : (∃ sid, q = .testSession sid) ∨ (∃ sid, q = .revealSessionKey sid) ∨ (∃ sk, q = .registerKey sk))
    (kst : SignalPqxdh.KeyIndState S) :
    ∃ r st', ((SignalPqxdh.pqxdhKeyIndImpl false S P q).run kst) = pure (r, st') ∧
      st'.principals = kst.principals ∧ st'.spkBundles = kst.spkBundles ∧ st'.opkEntries = kst.opkEntries := by
  rcases hq with ⟨sid, rfl⟩ | ⟨sid, rfl⟩ | ⟨sk, rfl⟩
  · unfold SignalPqxdh.pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (!SignalPqxdh.isKeyIndSessionTestable kst sid)
    swap
    · exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases kst.sessions.find? (fun e => e.sid == sid) with
      | some _ =>
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          exact ⟨_, _, rfl, rfl, rfl, rfl⟩
      | none =>
          cases kst.respSessions.find? (fun r => r.sid == sid) with
          | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
          | some _ =>
              simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · unfold SignalPqxdh.pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases kst.sessions.find? (fun e => e.sid == sid) with
    | some _ =>
        dsimp only
        split_ifs
        · exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    | none =>
        cases kst.respSessions.find? (fun r => r.sid == sid) with
        | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
        | some _ =>
            dsimp only
            split_ifs
            · exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · unfold SignalPqxdh.pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases SignalPqxdh.registerAdvKey P kst.advKeys sk with
    | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
    | some _ =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem pqxdhKeyIndImpl_revealSpkSk_det (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (kst : SignalPqxdh.KeyIndState S) :
    ∃ r st', ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u j)).run kst) = pure (r, st') ∧
      st'.principals = kst.principals ∧ st'.opkEntries = kst.opkEntries ∧
      (st'.spkBundles = kst.spkBundles ∨
        st'.spkBundles = kst.spkBundles.map fun (idx, b) =>
          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases kst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
  | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, Or.inl rfl⟩
  | some _ =>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      exact ⟨_, _, rfl, rfl, rfl, Or.inr rfl⟩

private theorem pqxdhKeyIndImpl_corruptIK_det (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (u : Fin S.N_id) (kst : SignalPqxdh.KeyIndState S) :
    ∃ r st', ((SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)).run kst) = pure (r, st') ∧
      st'.spkBundles = kst.spkBundles ∧ st'.opkEntries = kst.opkEntries ∧
      (st'.principals = kst.principals ∨
        st'.principals = kst.principals.map fun (idx, e) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) := by
  unfold SignalPqxdh.pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases kst.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, Or.inl rfl⟩
  | some _ =>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      exact ⟨_, _, rfl, rfl, rfl, Or.inr rfl⟩

private theorem list_find?_map_if_val_eq_some {α β : Type} [BEq α] {l : List (α × β)} {k q : α} {g : β → β} {v' : β}
    (h : (l.map fun x => if x.1 == k then (x.1, g x.2) else (x.1, x.2)).find? (fun x => x.1 == q) = some (q, v')) :
    ∃ v, l.find? (fun x => x.1 == q) = some (q, v) ∧ (v' = g v ∨ v' = v) := by
  rw [list_find?_map_if_val] at h
  cases hp : l.find? (fun x => x.1 == q) with
  | none => simp [hp] at h
  | some x =>
      rcases x with ⟨idx, v⟩
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      split_ifs at h
      all_goals
        obtain ⟨hq, hv⟩ := Prod.mk.inj h
        subst hq
        first
        | exact ⟨v, rfl, Or.inl hv.symm⟩
        | exact ⟨v, rfl, Or.inr hv.symm⟩

private structure KgHopA1DsRel (S : SignalPqxdh.Setup) (l : Nat)
    (ds₁ : KeygenCliDriverState S l) (ds₂ : KgModDriverState S l) : Prop where
  baseEq : ds₁.toModelDriverBase = ds₂.toModelDriverBase
  regIdsEq : ds₁.prinRegIds = ds₂.prinRegIds
  instMetaEq : ds₁.instMeta = ds₂.instMeta
  initTapesEq : ds₁.initTapes = ds₂.initTapes
  corrPrinsEq : ds₁.corrPrins = ds₂.corrPrins
  revealedSpksEq : ds₁.revealedSpks = ds₂.revealedSpks
  consumedOpksEq : ds₁.consumedOpks = ds₂.consumedOpks
  instsRel : List.Forall₂ (KgInstRel S.N_opk) ds₁.insts ds₂.insts
  dirsRel : List.Forall₂ KgPrinPairRel ds₁.prinDirs ds₂.prinTapes

private structure KgHopA1KstRel (S : SignalPqxdh.Setup) (l : Nat)
    (ds₂ : KgModDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop where
  prinTapeOk : ∀ (u : Fin S.N_id) parts,
    ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts) →
    (∃ e, kst₂.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) ∧
      e.secIKA0 = vecU8 (clampScalar parts.idSkRaw) ∧
      e.secIKAsign = e.secIKA0 ∧
      e.ikAPk = (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).x25519Base e.secIKA0 ∧
      e.ikSignPk = e.ikAPk) ∧
    ds₂.prinRegIds.find? (fun (u', _) => u' == u) = some (u, le32Val parts.regIdBytes.toList)
  prinHasTape : ∀ (u : Fin S.N_id) e,
    kst₂.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) →
    ∃ parts, ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts)
  spkOk : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) bEntry,
    kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) = some ((u.val, j.val), bEntry) →
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ∃ parts, ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts) ∧
      bEntry.spkSk = vecU8 (clampScalar parts.spkSkRaw) ∧
      bEntry.spkPk = P.x25519Base bEntry.spkSk ∧
      bEntry.spkSig = P.sigSign (vecU8 (clampScalar parts.idSkRaw)) (SignalPqxdh.encodeEC bEntry.spkPk)
        (vecU8 parts.rSpk) ∧
      (bEntry.pqspkPk, bEntry.pqspkSk) = P.kemKeyGen (vecU8 parts.lrSeed) ∧
      bEntry.pqspkSig = P.sigSign (vecU8 (clampScalar parts.idSkRaw)) (SignalPqxdh.encodeKEM bEntry.pqspkPk)
        (vecU8 parts.rLr)
  opkOk : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) oEntry,
    kst₂.opkEntries.find? (fun (idx, _) => idx == (u.val, j.val, o.val)) = some ((u.val, j.val, o.val), oEntry) →
    ∃ parts, ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts) ∧
      oEntry.opkSk = vecU8 (clampScalar (parts.opkSkRaws.get o)) ∧
      oEntry.opkPk = (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).x25519Base oEntry.opkSk
  bundlesInKst : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) pk,
    ((u, j), pk) ∈ ds₂.bundles → (kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val))).isSome
  opksInKst : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) pk,
    ((u, j, o), pk) ∈ ds₂.opks → (kst₂.opkEntries.find? (fun (idx, _) => idx == (u.val, j.val, o.val))).isSome
  initTapesInKst : ∀ sid (u : Fin S.N_id) bnd t_init,
    (sid, u, bnd, t_init) ∈ ds₂.initTapes → (kst₂.principals.find? (fun (idx, _) => idx == u.val)).isSome
  sendsOpkEq : ∀ sid bnd hdr, (sid, bnd, hdr) ∈ ds₂.sends → hdr.opkId? = bnd.opkB?.map Prod.fst

private structure KgHopA1Rel (S : SignalPqxdh.Setup) (l : Nat)
    (ds₁ : KeygenCliDriverState S l) (kst₁ : SignalPqxdh.KeyIndState S)
    (ds₂ : KgModDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop where
  kstEq : kst₁ = kst₂
  dsRel : KgHopA1DsRel S l ds₁ ds₂
  kstRel : KgHopA1KstRel S l ds₂ kst₂

private theorem kgHopA1Rel_upd_kst {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst kst' : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst ds₂ kst)
    (hp : kst'.principals = kst.principals ∨
      ∃ u : Fin S.N_id, kst'.principals = kst.principals.map fun (idx, (e : SignalPqxdh.PrincipalEntry)) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
    (hs : kst'.spkBundles = kst.spkBundles ∨
      ∃ key : Nat × Nat, kst'.spkBundles = kst.spkBundles.map fun (idx, (b : SignalPqxdh.SpkBundleEntry)) =>
        if idx == key then (idx, { b with revealed := true }) else (idx, b))
    (ho : kst'.opkEntries = kst.opkEntries ∨
      ∃ key : Nat × Nat × Nat, kst'.opkEntries = kst.opkEntries.map fun (idx, (e : SignalPqxdh.OpkEntry)) =>
        if idx == key then (idx, { e with consumed := true }) else (idx, e)) :
    KgHopA1Rel S l ds₁ kst' ds₂ kst' := by
  have hisSome : ∀ {α β : Type} [BEq α] [LawfulBEq α] {l l' : List (α × β)} (g : β → β) (k : α),
      (l' = l ∨ ∃ key, l' = l.map fun (idx, v) => if idx == key then (idx, g v) else (idx, v)) →
      (l.find? (fun (idx, _) => idx == k)).isSome = true → (l'.find? (fun (idx, _) => idx == k)).isSome = true :=
    fun g k hl hm => by
      rcases hl with rfl | ⟨_, rfl⟩
      · exact hm
      · rw [list_find?_map_if_val (g := g), Option.isSome_map]
        exact hm
  refine ⟨rfl, h.dsRel, ⟨?_, ?_, ?_, ?_,
    fun u' j' pk hm => hisSome (fun b => { b with revealed := true }) _ hs (h.kstRel.bundlesInKst u' j' pk hm),
    fun u' j' o' pk hm => hisSome (fun e => { e with consumed := true }) _ ho (h.kstRel.opksInKst u' j' o' pk hm),
    fun sid' u' bnd' t' hm =>
      hisSome (fun e => { e with corrupted := true }) _ (hp.imp_right fun ⟨u, hu⟩ => ⟨u.val, hu⟩)
        (h.kstRel.initTapesInKst sid' u' bnd' t' hm),
    h.kstRel.sendsOpkEq⟩⟩
  · rcases hp with hp | ⟨u, hp⟩
    · exact hp ▸ h.kstRel.prinTapeOk
    · intro u' parts' hpt
      obtain ⟨⟨e, hfe, h1, h2, h3, h4⟩, hreg⟩ := h.kstRel.prinTapeOk u' parts' hpt
      refine ⟨⟨if u'.val == u.val then { e with corrupted := true } else e, ?_,
        by
          split_ifs
          all_goals exact h1,
        by
          split_ifs
          all_goals exact h2,
        by
          split_ifs
          all_goals exact h3,
        by
          split_ifs
          all_goals exact h4⟩, hreg⟩
      rw [hp, list_find?_map_if_val (g := fun (e : SignalPqxdh.PrincipalEntry) => { e with corrupted := true }), hfe]
      simp only [Option.map_some]
      split_ifs
      all_goals rfl
  · rcases hp with hp | ⟨_, hp⟩
    · exact hp ▸ h.kstRel.prinHasTape
    · intro u' _ hfind
      obtain ⟨e, hprev, _⟩ := list_find?_map_if_val_eq_some
        (g := fun (e : SignalPqxdh.PrincipalEntry) => { e with corrupted := true }) (hp ▸ hfind)
      exact h.kstRel.prinHasTape u' e hprev
  · rcases hs with hs | ⟨_, hs⟩
    · exact hs ▸ h.kstRel.spkOk
    · intro u' j' _ hfind
      obtain ⟨b, hprev, heq⟩ := list_find?_map_if_val_eq_some
        (g := fun (b : SignalPqxdh.SpkBundleEntry) => { b with revealed := true }) (hs ▸ hfind)
      rcases heq with rfl | rfl
      · exact h.kstRel.spkOk u' j' b hprev
      · exact h.kstRel.spkOk u' j' _ hprev
  · rcases ho with ho | ⟨_, ho⟩
    · exact ho ▸ h.kstRel.opkOk
    · intro u' j' o' _ hfind
      obtain ⟨e, hprev, heq⟩ := list_find?_map_if_val_eq_some
        (g := fun (e : SignalPqxdh.OpkEntry) => { e with consumed := true }) (ho ▸ hfind)
      rcases heq with rfl | rfl
      · exact h.kstRel.opkOk u' j' o' e hprev
      · exact h.kstRel.opkOk u' j' o' _ hprev

private theorem kgHopA1DsRel_mirror {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    (h : KgHopA1DsRel S l ds₁ ds₂) (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    KgHopA1DsRel S l (keygenDrvMirror ds₁ q r) (kgModDrvMirror ds₂ q r) := by
  have hmf : (keygenDrvMirror ds₁ q r).toModelDriverBase = (kgModDrvMirror ds₂ q r).toModelDriverBase ∧
      (keygenDrvMirror ds₁ q r).corrPrins = (kgModDrvMirror ds₂ q r).corrPrins ∧
      (keygenDrvMirror ds₁ q r).revealedSpks = (kgModDrvMirror ds₂ q r).revealedSpks ∧
      (keygenDrvMirror ds₁ q r).consumedOpks = (kgModDrvMirror ds₂ q r).consumedOpks := by
    unfold keygenDrvMirror kgModDrvMirror
    dsimp only
    rw [h.baseEq, h.corrPrinsEq, h.revealedSpksEq, h.consumedOpksEq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨hmf.1, h.regIdsEq, h.instMetaEq, h.initTapesEq, hmf.2.1, hmf.2.2.1, hmf.2.2.2, h.instsRel, h.dirsRel⟩

private theorem kgHopA1Rel_mirror_other {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst ds₂ kst) (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse)
    (hnb : ∀ u j bnd, q = .genSPK u j → r ≠ .bundleResp bnd)
    (hno : ∀ u j o pk, q = .genOPK u j o → r ≠ .pkResp pk)
    (hns₁ : ∀ u i bnd hdr, q = .initiateOPK u i bnd → r = .hdrResp hdr → hdr.opkId? = bnd.opkB?.map Prod.fst)
    (hns₂ : ∀ u i bnd hdr, q = .initiateNoOPK u i bnd → r = .hdrResp hdr → hdr.opkId? = bnd.opkB?.map Prod.fst) :
    KgHopA1Rel S l (keygenDrvMirror ds₁ q r) kst (kgModDrvMirror ds₂ q r) kst := by
  refine ⟨rfl, kgHopA1DsRel_mirror h.dsRel q r,
    ⟨h.kstRel.prinTapeOk, h.kstRel.prinHasTape, h.kstRel.spkOk, h.kstRel.opkOk, ?_, ?_, h.kstRel.initTapesInKst, ?_⟩⟩
  · intro u j pk hmem
    cases q with
    | genSPK u' j' =>
        cases r with
        | bundleResp bnd => exact absurd rfl (hnb u' j' bnd rfl)
        | _ => exact h.kstRel.bundlesInKst u j pk hmem
    | _ =>
        cases r
        all_goals exact h.kstRel.bundlesInKst u j pk hmem
  · intro u j o pk hmem
    cases q with
    | genOPK u' j' o' =>
        cases r with
        | pkResp pk' => exact absurd rfl (hno u' j' o' pk' rfl)
        | _ => exact h.kstRel.opksInKst u j o pk hmem
    | _ =>
        cases r
        all_goals exact h.kstRel.opksInKst u j o pk hmem
  · intro sid bnd hdr hmem
    cases q with
    | initiateOPK u i _ | initiateNoOPK u i _ =>
        cases r with
        | hdrResp _ =>
            dsimp only [kgModDrvMirror, bhBaseMirror] at hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · rcases Prod.mk.inj heq with ⟨_, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              first
              | exact hns₁ u i bnd hdr rfl rfl
              | exact hns₂ u i bnd hdr rfl rfl
            · exact h.kstRel.sendsOpkEq sid bnd hdr htl
        | _ => exact h.kstRel.sendsOpkEq sid bnd hdr hmem
    | _ =>
        cases r
        all_goals exact h.kstRel.sendsOpkEq sid bnd hdr hmem

private abbrev HopA1Step {S : SignalPqxdh.Setup} {l : Nat} {α : Type}
    (ds₁ : KeygenCliDriverState S l) (kst₁ : SignalPqxdh.KeyIndState S)
    (ds₂ : KgModDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S)
    (m₁ : KeygenCliDrvMT S l CoinLogM α) (m₂ : KgModDrvM S l α) : Prop :=
  ∀ {β : Type}
    (cont₁ : (((α × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (cont₂ : (((α × KgModDriverState S l) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β),
    (∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) →
    ((((m₁.run ds₁).run kst₁).run) >>= cont₁) =ᵈ ((((m₂.run ds₂).run kst₂).run) >>= cont₂)

private theorem hopA1Step_pure {S : SignalPqxdh.Setup} {l : Nat} {α : Type}
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂) (a : α) :
    HopA1Step ds₁ kst₁ ds₂ kst₂ (pure a) (pure a) := fun _ _ hcont => by
  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
  exact hcont a ds₁ kst₁ ds₂ kst₂ [] hRel

private theorem hopA1_ite {S : SignalPqxdh.Setup} {l : Nat} {α β : Type}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst : SignalPqxdh.KeyIndState S}
    {c : Prop} [Decidable c]
    {a₁ b₁ : KeygenCliDrvMT S l CoinLogM α} {a₂ b₂ : KgModDrvM S l α}
    {cont₁ : (((α × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β}
    {cont₂ : (((α × KgModDriverState S l) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β}
    (ht : ((((a₁.run ds₁).run kst).run >>= cont₁) =ᵈ (((a₂.run ds₂).run kst).run >>= cont₂)))
    (he : ((((b₁.run ds₁).run kst).run >>= cont₁) =ᵈ (((b₂.run ds₂).run kst).run >>= cont₂))) :
    ((((if c then a₁ else b₁).run ds₁).run kst).run >>= cont₁) =ᵈ
      ((((if c then a₂ else b₂).run ds₂).run kst).run >>= cont₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact ht
  · simp only [hc, ↓reduceIte]
    exact he

private theorem hopA1_initiate_step {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bnd : SignalPqxdh.PreKeyBundleInput) {β : Type}
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      (∀ hdr, r = .hdrResp hdr → hdr.opkId? = bnd.opkB?.map Prod.fst) →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((CryptoVerification.E2E.cliDrvKeygenInitiateM (M := CoinLogM) S (l := l) P sid u bnd).run ds₁).run kst).run >>=
      cont₁) =ᵈ
      ((((kgModInitiateM S (l := l) P sid u bnd).run ds₂).run kst).run >>= cont₂) := by
  intro P
  unfold CryptoVerification.E2E.cliDrvKeygenInitiateM kgModInitiateM
  rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
  have hnone : (((pure SignalPqxdh.KeyIndResponse.noneResp : KeygenCliDrvMT S l CoinLogM _).run ds₁).run kst).run >>=
      cont₁ =ᵈ
      (((pure SignalPqxdh.KeyIndResponse.noneResp : KgModDrvM S l _).run ds₂).run kst).run >>= cont₂ := by
    simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
  refine hopA1_ite hnone ?_
  cases hu : kst.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact hnone
  | some pe =>
      rcases pe with ⟨_, _⟩
      refine hopA1_ite hnone (hopA1_ite hnone ?_)
      rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
      refine EvalDistEq.bind_right _ fun t_init => hopA1_ite hnone ?_
      cases P.kemEncaps bnd.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
      | none => exact hnone
      | some kp =>
          rcases kp with ⟨_, _⟩
          dsimp only
          rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
          refine EvalDistEq.bind_right _ fun ⟨_, roCache'⟩ => ?_
          dsimp only
          cases SignalPqxdh.checkBundleProvenance P kst.principals kst.spkBundles kst.opkEntries bnd
          dsimp only
          have hafter : ∀ entry, KgHopA1Rel S l
              { ds₁ with initTapes := (sid, u, bnd, t_init) :: ds₁.initTapes }
              { kst with
                sessions := entry :: kst.sessions
                roCache := roCache' }
              { ds₂ with initTapes := (sid, u, bnd, t_init) :: ds₂.initTapes }
              { kst with
                sessions := entry :: kst.sessions
                roCache := roCache' } := fun _ =>
            ⟨rfl,
              ⟨hRel.dsRel.baseEq, hRel.dsRel.regIdsEq, hRel.dsRel.instMetaEq, by simp [hRel.dsRel.initTapesEq],
                hRel.dsRel.corrPrinsEq, hRel.dsRel.revealedSpksEq, hRel.dsRel.consumedOpksEq,
                hRel.dsRel.instsRel, hRel.dsRel.dirsRel⟩,
              ⟨hRel.kstRel.prinTapeOk, hRel.kstRel.prinHasTape, hRel.kstRel.spkOk, hRel.kstRel.opkOk,
                hRel.kstRel.bundlesInKst, hRel.kstRel.opksInKst,
                fun sid' u' bnd' t' hmem => by
                  rcases List.mem_cons.mp hmem with heq | htl
                  · rcases Prod.mk.inj heq with ⟨_, h2⟩
                    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
                    simp only [hu, Option.isSome_some]
                  · exact hRel.kstRel.initTapesInKst sid' u' bnd' t' htl,
                hRel.kstRel.sendsOpkEq⟩⟩
          cases SignalPqxdh.keyIndPartnerRandKey? P kst.respSessions _
          · rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
            refine EvalDistEq.bind_right _ fun _ => ?_
            simp only [st2_run_lift_set_bind, st2_run_modify_bind]
            cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
            · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont _ _ _ _ _ [] (hafter _) fun _ h => by cases h
            · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont _ _ _ _ _ [] (hafter _) fun _ h => by
                cases h
                rfl
          · simp only [pure_bind, st2_run_lift_set_bind, st2_run_modify_bind]
            cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
            · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont _ _ _ _ _ [] (hafter _) fun _ h => by cases h
            · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont _ _ _ _ _ [] (hafter _) fun _ h => by
                cases h
                rfl

private theorem hopA1_recordResp_step {S : SignalPqxdh.Setup} {l : Nat} {β : Type}
    (P : SignalPqxdh.Primitives) (entry : SignalPqxdh.KeyIndRespEntry S) (r : SignalPqxdh.KeyIndResponse)
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kstMid : SignalPqxdh.KeyIndState S}
    (hRelMid : KgHopA1Rel S l ds₁ kstMid ds₂ kstMid)
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r' ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r', ds₁'), kst₁'), w) =ᵈ cont₂ (((r', ds₂'), kst₂'), w)) :
    (((((StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P entry)) >>= fun _ =>
        pure r : KeygenCliDrvMT S l CoinLogM SignalPqxdh.KeyIndResponse).run ds₁).run kstMid).run) >>= cont₁) =ᵈ
      (((((StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P entry)) >>= fun _ =>
        pure r : KgModDrvM S l SignalPqxdh.KeyIndResponse).run ds₂).run kstMid).run) >>= cont₂) := by
  rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, bind_assoc, bind_assoc]
  unfold SignalPqxdh.recordKeyIndResp
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases kstMid.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s entry) with
  | some _ =>
      simp only [StateT.run_set, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont r ds₁ _ ds₂ _ []
        (kgHopA1Rel_upd_kst (kst' := _) hRelMid (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
  | none =>
      change (((StateT.lift SignalPqxdh.sampleDRKey96 >>= _).run kstMid) >>= _) =ᵈ
        (((StateT.lift SignalPqxdh.sampleDRKey96 >>= _).run kstMid) >>= _)
      rw [stateT_run_lift_bind_kg, bind_assoc, bind_assoc]
      refine EvalDistEq.bind_right _ fun _ => ?_
      simp only [StateT.run_set, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont r ds₁ _ ds₂ _ []
        (kgHopA1Rel_upd_kst (kst' := _) hRelMid (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))

private theorem hopA1_bind_mirror {S : SignalPqxdh.Setup} {l : Nat} {β : Type}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst : SignalPqxdh.KeyIndState S}
    {m₁ : KeygenCliDrvMT S l CoinLogM SignalPqxdh.KeyIndResponse}
    {m₂ : KgModDrvM S l SignalPqxdh.KeyIndResponse}
    {Pred : SignalPqxdh.KeyIndResponse → KeygenCliDriverState S l → SignalPqxdh.KeyIndState S →
      KgModDriverState S l → SignalPqxdh.KeyIndState S → List (BitVec 512) → Prop}
    (q : SignalPqxdh.KeyIndQuery S)
    (hm : ∀ (c₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
          List (BitVec 512)) → ProbComp β)
        (c₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
          List (BitVec 512)) → ProbComp β),
        (∀ r ds₁' kst₁' ds₂' kst₂' w, Pred r ds₁' kst₁' ds₂' kst₂' w →
          c₁ (((r, ds₁'), kst₁'), w) =ᵈ c₂ (((r, ds₂'), kst₂'), w)) →
        ((((m₁.run ds₁).run kst).run) >>= c₁) =ᵈ ((((m₂.run ds₂).run kst).run) >>= c₂))
    (hmir : ∀ r ds₁' kst₁' ds₂' kst₂' w, Pred r ds₁' kst₁' ds₂' kst₂' w →
      KgHopA1Rel S l (keygenDrvMirror ds₁' q r) kst₁' (kgModDrvMirror ds₂' q r) kst₂')
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    ((((m₁ >>= fun r => modify (fun ds => keygenDrvMirror ds q r) >>= fun _ =>
        pure r).run ds₁).run kst).run >>= cont₁) =ᵈ
      ((((m₂ >>= fun r => modify (fun ds => kgModDrvMirror ds q r) >>= fun _ =>
        pure r).run ds₂).run kst).run >>= cont₂) := by
  rw [st2_run_bind, st2_run_bind, bind_assoc, bind_assoc]
  refine hm _ _ fun r ds₁' kst₁' ds₂' kst₂' w hP => ?_
  dsimp only
  rw [st2_run_modify_bind, st2_run_modify_bind]
  simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
  exact hcont r _ kst₁' _ kst₂' w (hmir r ds₁' kst₁' ds₂' kst₂' w hP)

private theorem hopA1_det_ki_mirror {S : SignalPqxdh.Setup} {l : Nat}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S)
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst kst' : SignalPqxdh.KeyIndState S}
    {r : SignalPqxdh.KeyIndResponse}
    (hki : ((SignalPqxdh.pqxdhKeyIndImpl false S P q).run kst) = pure (r, kst'))
    (hRel' : KgHopA1Rel S l (keygenDrvMirror ds₁ q r) kst' (kgModDrvMirror ds₂ q r) kst') :
    HopA1Step ds₁ kst ds₂ kst
      (StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q)) >>= fun r0 =>
        modify (fun ds => keygenDrvMirror ds q r0) >>= fun _ => pure r0)
      (StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q)) >>= fun r0 =>
        modify (fun ds => kgModDrvMirror ds q r0) >>= fun _ => pure r0) := fun _ _ hcont => by
  rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, hki, pure_bind, pure_bind]
  dsimp only
  rw [st2_run_modify_bind, st2_run_modify_bind]
  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
  exact hcont r _ kst' _ kst' [] hRel'

private theorem find?_cons_pair_cases {α β : Type} [BEq α] [LawfulBEq α] {k k' : α} {v v' : β}
    {l : List (α × β)} (h : ((k, v) :: l).find? (fun x => x.1 == k') = some (k', v')) :
    (k = k' ∧ v = v') ∨ (k ≠ k' ∧ l.find? (fun x => x.1 == k') = some (k', v')) := by
  simp only [List.find?_cons] at h
  by_cases hk : (k == k') = true
  · have hkeq := eq_of_beq hk
    subst hkeq
    simp only [beq_self_eq_true] at h
    injection h with h
    exact Or.inl ⟨rfl, (Prod.mk.inj h).2⟩
  · simp only [Bool.not_eq_true] at hk
    rw [hk] at h
    exact Or.inr ⟨fun heq => by simp [heq] at hk, h⟩

private theorem hopA1_accept_steps {S : SignalPqxdh.Setup} {l : Nat} (P : SignalPqxdh.Primitives)
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst) (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : SignalPqxdh.HandshakeHdr) :
    (∀ o : Fin S.N_opk,
      HopA1Step ds₁ kst ds₂ kst
        (cliDrvKeygenAcceptOpkM (M := CoinLogM) S (l := l) P k j o hdr)
        (kgModAcceptOpkM S (l := l) P k j o hdr)) ∧
    (∀ rIdx : Fin S.N_no_opk,
      HopA1Step ds₁ kst ds₂ kst
        (cliDrvKeygenAcceptNoOpkM (M := CoinLogM) S (l := l) P k j rIdx hdr)
        (kgModAcceptNoOpkM S (l := l) P k j rIdx hdr)) := by
  constructor
  · intro o _ c₁ c₂ hc
    have hn0 := hopA1Step_pure hRel .noneResp c₁ c₂ hc
    unfold cliDrvKeygenAcceptOpkM kgModAcceptOpkM
    rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
    refine hopA1_ite hn0 (hopA1_ite hn0 (hopA1_ite hn0 ?_))
    cases kst.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact hn0
    | some pe =>
        rcases pe with ⟨_, _⟩
        cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => exact hn0
        | some sb =>
            rcases sb with ⟨_, _⟩
            cases kst.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => exact hn0
            | some oe =>
                rcases oe with ⟨_, _⟩
                dsimp only
                refine hopA1_ite hn0 ?_
                cases SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId
                  hdr.spkId hdr.ekAPk
                dsimp only
                cases SignalPqxdh.Model.acceptKeys P _
                · exact hn0
                cases P.kemDecaps _ hdr.kemCt
                · exact hn0
                dsimp only
                rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
                refine EvalDistEq.bind_right _ fun ⟨_, _⟩ => ?_
                dsimp only
                rw [st2_run_lift_set_bind, st2_run_lift_set_bind]
                cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk
                all_goals
                  refine hopA1_recordResp_step P _ _ ?_ c₁ c₂ hc
                  exact kgHopA1Rel_upd_kst hRel (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨(k.val, j.val, o.val), rfl⟩)
  · intro rIdx _ c₁ c₂ hc
    have hn0 := hopA1Step_pure hRel .noneResp c₁ c₂ hc
    unfold cliDrvKeygenAcceptNoOpkM kgModAcceptNoOpkM
    rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
    refine hopA1_ite hn0 (hopA1_ite hn0 (hopA1_ite hn0 ?_))
    cases kst.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact hn0
    | some pe =>
        rcases pe with ⟨_, _⟩
        cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => exact hn0
        | some sb =>
            rcases sb with ⟨_, _⟩
            dsimp only
            cases SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId
              hdr.spkId hdr.ekAPk
            dsimp only
            cases SignalPqxdh.Model.acceptKeys P _
            · exact hn0
            cases P.kemDecaps _ hdr.kemCt
            · exact hn0
            dsimp only
            rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
            refine EvalDistEq.bind_right _ fun ⟨_, _⟩ => ?_
            dsimp only
            rw [st2_run_lift_set_bind, st2_run_lift_set_bind]
            cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk
            all_goals
              refine hopA1_recordResp_step P _ _ ?_ c₁ c₂ hc
              exact kgHopA1Rel_upd_kst hRel (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

private theorem hopA1_ki_step {S : SignalPqxdh.Setup} {l : Nat}
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    {run₀ : CliRun} (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂) (q : (SignalPqxdh.keyIndSpec S).Domain) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    HopA1Step ds₁ kst₁ ds₂ kst₂
      (cliDrvKeygenKiM S l P (cliKeygenRunCoinLogged run₀) q) (kgModDrvKeygenKiM S l P q) := by
  intro P _ cont₁ cont₂ hcont
  have hKstEq : kst₁ = kst₂ := hRel.kstEq
  subst hKstEq
  have hn : S.N_opk ≤ 100 := hSetup.2.2
  have hnone := hopA1Step_pure hRel SignalPqxdh.KeyIndResponse.noneResp cont₁ cont₂ hcont
  have hmir_simple : ∀ {ds₁' ds₂' kst'} (h : KgHopA1Rel S l ds₁' kst' ds₂' kst')
      (q' : SignalPqxdh.KeyIndQuery S) (r' : SignalPqxdh.KeyIndResponse),
      (∀ u j, q' ≠ .genSPK u j) → (∀ u j o, q' ≠ .genOPK u j o) →
      (∀ u i bnd, q' ≠ .initiateOPK u i bnd) → (∀ u i bnd, q' ≠ .initiateNoOPK u i bnd) →
      KgHopA1Rel S l (keygenDrvMirror ds₁' q' r') kst' (kgModDrvMirror ds₂' q' r') kst' :=
    fun h q' r' h1 h2 h3 h4 => kgHopA1Rel_mirror_other h q' r'
      (fun u j _ he => absurd he (h1 u j)) (fun u j o _ he => absurd he (h2 u j o))
      (fun u i bnd _ he _ => absurd he (h3 u i bnd)) (fun u i bnd _ he _ => absurd he (h4 u i bnd))
  have hInitMir : ∀ (q' : SignalPqxdh.KeyIndQuery S) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
      (bnd : SignalPqxdh.PreKeyBundleInput),
      (∀ u' j', q' ≠ .genSPK u' j') → (∀ u' j' o', q' ≠ .genOPK u' j' o') →
      (∀ u' i' bnd', q' = .initiateOPK u' i' bnd' → bnd' = bnd) →
      (∀ u' i' bnd', q' = .initiateNoOPK u' i' bnd' → bnd' = bnd) →
      ((((cliDrvKeygenInitiateM (M := CoinLogM) S (l := l) P sid u bnd >>= fun r =>
          modify (fun ds => keygenDrvMirror ds q' r) >>= fun _ => pure r).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((kgModInitiateM S (l := l) P sid u bnd >>= fun r =>
          modify (fun ds => kgModDrvMirror ds q' r) >>= fun _ => pure r).run ds₂).run kst₁).run >>= cont₂) :=
    fun q' sid u bnd h1 h2 h3 h4 =>
      hopA1_bind_mirror (Pred := fun r ds₁' kst₁' ds₂' kst₂' _ =>
          KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' ∧ ∀ hdr, r = .hdrResp hdr → hdr.opkId? = bnd.opkB?.map Prod.fst) q'
        (fun c₁ c₂ hc => hopA1_initiate_step hRel sid u bnd c₁ c₂
          fun r ds₁' kst₁' ds₂' kst₂' w hr hhdr => hc r ds₁' kst₁' ds₂' kst₂' w ⟨hr, hhdr⟩)
        (fun r _ _ _ _ _ ⟨hr, hhdr⟩ => by
          have hk := hr.kstEq
          subst hk
          exact kgHopA1Rel_mirror_other hr q' r (fun u' j' _ he => absurd he (h1 u' j'))
            (fun u' j' o' _ he => absurd he (h2 u' j' o'))
            (fun u' i' bnd' hdr hq hrr => (h3 u' i' bnd' hq) ▸ hhdr hdr hrr)
            (fun u' i' bnd' hdr hq hrr => (h4 u' i' bnd' hq) ▸ hhdr hdr hrr))
        cont₁ cont₂ hcont
  have hAccMir : ∀ (q' : SignalPqxdh.KeyIndQuery S)
      {m₁ : KeygenCliDrvMT S l CoinLogM SignalPqxdh.KeyIndResponse} {m₂ : KgModDrvM S l SignalPqxdh.KeyIndResponse},
      HopA1Step ds₁ kst₁ ds₂ kst₁ m₁ m₂ →
      (∀ u j, q' ≠ .genSPK u j) → (∀ u j o, q' ≠ .genOPK u j o) →
      (∀ u i bnd, q' ≠ .initiateOPK u i bnd) → (∀ u i bnd, q' ≠ .initiateNoOPK u i bnd) →
      ((((m₁ >>= fun r => modify (fun ds => keygenDrvMirror ds q' r) >>= fun _ => pure r).run ds₁).run kst₁).run >>=
        cont₁) =ᵈ
      ((((m₂ >>= fun r => modify (fun ds => kgModDrvMirror ds q' r) >>= fun _ => pure r).run ds₂).run kst₁).run >>=
        cont₂) := fun q' {_ _} hm h1 h2 h3 h4 =>
    hopA1_bind_mirror (Pred := fun _ ds₁' kst₁' ds₂' kst₂' _ => KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂') q'
      (fun c₁ c₂ hc => hm c₁ c₂ hc)
      (fun r _ _ _ _ _ hr => by
        have hk := hr.kstEq
        subst hk
        exact hmir_simple hr q' r h1 h2 h3 h4) cont₁ cont₂ hcont
  cases q with
  | testSession _ | revealDhSecrets => exact hnone
  | initPrin u =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      cases hany : kst₁.principals.any (fun (idx, _) => idx == u.val) with
      | true =>
          simp only [↓reduceIte]
          exact hnone
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
          refine EvalDistEq.bind_right _ fun tape => ?_
          have hrun := hKg .B S.N_opk hn tape
          obtain ⟨hid, hreg, _, _, _⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tape
          obtain ⟨hpub_id, hpub_reg, _, _, _⟩ := keygenPub_readbacks realPEParams realXeddsaSignVec .B hn tape
          obtain ⟨hpriv_id, _, _, _⟩ := keygenPriv_readbacks realPEParams realXeddsaSignVec .B hn tape
          let parts := splitKeygenTape S.N_opk tape
          let r := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tape
          let dir_u :=
            cliKeygenReadBack (cliKeygenAllPaths S.N_opk) (filesOf (encodeKeygenOut realPEParams r.1 r.2 tape.toList))
          have hik_pk : keygenPubIdentityKey? dir_u = some (P.x25519Base (vecU8 (clampScalar parts.idSkRaw))) :=
            hpub_id.trans (by
              rw [hid]
              exact congrArg some (realPEParams_keyPairOf_pub _))
          have hreg_id : keygenPubRegId? dir_u = some (le32Val parts.regIdBytes.toList) :=
            hpub_reg.trans (by rw [hreg])
          have hik_sk : keygenPrivIdentitySk? dir_u = some (vecU8 (clampScalar parts.idSkRaw)) :=
            hpriv_id.trans (congrArg (some ∘ vecU8) hid)
          have hrun' : run₀ (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape) =
              some (.exited 0 [] (filesOf (encodeKeygenOut realPEParams r.1 r.2 tape.toList))) := hrun
          rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
          simp only [cliKeygenRunCoinLogged, hrun']
          rw [kgWriterT_run_liftM_bind, pure_bind]
          simp only
          have hdir_def : cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
              (filesOf (encodeKeygenOut realPEParams r.1 r.2 tape.toList)) = dir_u := rfl
          rw [hdir_def, hik_pk, hreg_id, hik_sk]
          dsimp only
          rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_modify_bind, st2_run_modify_bind]
          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
          have hfind_p_none : kst₁.principals.find? (fun (idx, _) => idx == u.val) = none :=
            List.find?_eq_none.mpr fun x hx heq => by
              have : kst₁.principals.any (fun (idx, _) => idx == u.val) = true := List.any_eq_true.mpr ⟨x, hx, heq⟩
              rw [hany] at this
              cases this
          have hne_pt : ∀ u' parts', ds₂.prinTapes.find? (fun (u'', _) => u'' == u') = some (u', parts') →
              (u == u') = false := fun u' parts' hpt => beq_eq_false_iff_ne.mpr fun h => by
            subst h
            obtain ⟨⟨_, hfe, _⟩, _⟩ := hRel.kstRel.prinTapeOk u parts' hpt
            rw [hfind_p_none] at hfe
            cases hfe
          have hds' := kgHopA1DsRel_mirror hRel.dsRel (.initPrin u)
            (.initPrinResp (P.x25519Base (vecU8 (clampScalar parts.idSkRaw)))
              (P.x25519Base (vecU8 (clampScalar parts.idSkRaw))))
          refine hcont _ _ _ _ _ []
            ⟨rfl,
              ⟨hds'.baseEq, congrArg (List.cons _) hds'.regIdsEq, hds'.instMetaEq, hds'.initTapesEq,
                hds'.corrPrinsEq, hds'.revealedSpksEq, hds'.consumedOpksEq, hds'.instsRel,
                .cons ⟨rfl, tape, rfl, rfl⟩ hds'.dirsRel⟩,
              ⟨?_, ?_, ?_, ?_, hRel.kstRel.bundlesInKst, hRel.kstRel.opksInKst, ?_, hRel.kstRel.sendsOpkEq⟩⟩
          · intro u' parts' hfind
            rcases find?_cons_pair_cases hfind with ⟨rfl, rfl⟩ | ⟨hne, htl⟩
            · exact ⟨⟨_, by
                  simp only [List.find?_cons, beq_self_eq_true]
                  rfl,
                rfl, rfl, rfl, rfl⟩, by
                  simp only [List.find?_cons, beq_self_eq_true]⟩
            · simp only [List.find?_cons, beq_false_of_ne hne,
                beq_eq_false_iff_ne.mpr fun hv => hne (Fin.ext hv)]
              exact hRel.kstRel.prinTapeOk u' parts' htl
          · intro u' e' hfind
            rcases find?_cons_pair_cases hfind with ⟨hu', _⟩ | ⟨hne, htl⟩
            · rcases Fin.ext hu' with rfl
              exact ⟨parts, by
                simp only [List.find?_cons, beq_self_eq_true]
                rfl⟩
            · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr fun h => hne (congrArg Fin.val h)]
              exact hRel.kstRel.prinHasTape u' e' htl
          · intro u' j' bEntry hfind
            obtain ⟨parts', hpt, h1, h2, h3, h4, h5⟩ := hRel.kstRel.spkOk u' j' bEntry hfind
            exact ⟨parts', by
              simp only [List.find?_cons, hne_pt u' parts' hpt]
              exact hpt, h1, h2, h3, h4, h5⟩
          · intro u' j' o' oEntry hfind
            obtain ⟨parts', hpt, h1, h2⟩ := hRel.kstRel.opkOk u' j' o' oEntry hfind
            exact ⟨parts', by
              simp only [List.find?_cons, hne_pt u' parts' hpt]
              exact hpt, h1, h2⟩
          · intro sid' u' bnd' t' hmem
            simp only [List.find?_cons]
            cases u.val == u'.val
            · exact hRel.kstRel.initTapesInKst sid' u' bnd' t' hmem
            · rfl
  | genSPK u j =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      split_ifs
      · exact hnone
      cases hu : kst₁.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hnone
      | some pe =>
          rcases pe with ⟨idx, uEntry⟩
          have hidx : idx = u.val := by simpa using List.find?_some hu
          subst hidx
          dsimp only
          rw [st2_run_get_bind, st2_run_get_bind]
          rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hRel.dsRel.dirsRel (fun u' => u' == u) with
            ⟨h1, h2⟩ | ⟨⟨u₁, dir_u⟩, ⟨u₂, parts⟩, h1, h2, hpair⟩
          · simp only [h1, h2]
            exact hnone
          · have hu2 : u₂ = u := by simpa using List.find?_some h2
            subst u₂
            obtain ⟨hu1, tape, hsplit, hdir_eq⟩ := hpair
            dsimp only at hu1 hdir_eq
            subst u₁
            obtain ⟨⟨e_u, hfe_u, hsk_u, hsign_u, _, _⟩, _⟩ := hRel.kstRel.prinTapeOk u parts h2
            rw [hu] at hfe_u
            injection hfe_u with hfe_u
            rcases Prod.mk.inj hfe_u with ⟨_, rfl⟩
            obtain ⟨_, _, hspk_eq, hklr_eq, _⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tape
            obtain ⟨_, _, hspk_f, hklr_f, _⟩ := keygenPub_readbacks realPEParams realXeddsaSignVec .B hn tape
            obtain ⟨_, hspk_sk_f, _, hklr_sk_f⟩ := keygenPriv_readbacks realPEParams realXeddsaSignVec .B hn tape
            have hspk_r := hspk_f hspk_eq
            have hklr_r := hklr_f hklr_eq
            have hspk_sk_r := hspk_sk_f hspk_eq
            have hklr_sk_r := hklr_sk_f hklr_eq
            rw [← hdir_eq, hsplit] at hspk_r hklr_r hspk_sk_r hklr_sk_r
            have hspk_sig := (pqKeygen_spk_sig_eq hP parts.idSkRaw parts.spkSkRaw parts.rSpk).trans
              (by rw [← hsk_u, ← hsign_u])
            have hkp := pqKeygen_kem_pair_eq parts.lrSeed
            have hkp1 : vecU8 (toByteVec 1568 (kyber1024KeyPair parts.lrSeed.toList).1) =
                (P.kemKeyGen (vecU8 parts.lrSeed)).1 := by rw [← hkp]
            have hkp2 : vecU8 (toByteVec 3168 (kyber1024KeyPair parts.lrSeed.toList).2) =
                (P.kemKeyGen (vecU8 parts.lrSeed)).2 := by rw [← hkp]
            have hklr_sig := (pqKeygen_klr_sig_eq hP parts.idSkRaw parts.lrSeed parts.rLr).trans
              (by rw [← hsk_u, ← hsign_u])
            rw [realPEParams_keyPairOf_pub, hspk_sig] at hspk_r
            rw [hkp1, hklr_sig] at hklr_r
            rw [hkp2] at hklr_sk_r
            rw [h1, h2]
            dsimp only
            rw [hspk_r, hklr_r, hspk_sk_r, hklr_sk_r]
            dsimp only
            rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_modify_bind, st2_run_modify_bind]
            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
            refine hcont _ _ _ _ _ []
              ⟨rfl, kgHopA1DsRel_mirror hRel.dsRel (.genSPK u j) _,
                ⟨hRel.kstRel.prinTapeOk, hRel.kstRel.prinHasTape, ?_, hRel.kstRel.opkOk, ?_,
                  hRel.kstRel.opksInKst, hRel.kstRel.initTapesInKst, hRel.kstRel.sendsOpkEq⟩⟩
            · intro u' j' bEntry' hfind
              rcases find?_cons_pair_cases hfind with ⟨hkey, rfl⟩ | ⟨_, htl⟩
              · rcases Prod.mk.inj hkey with ⟨hu', hj'⟩
                rcases Fin.ext hu' with rfl
                rcases Fin.ext hj' with rfl
                exact ⟨parts, h2, rfl, rfl, by rw [hsign_u, hsk_u], by dsimp only [P], by rw [hsign_u, hsk_u]⟩
              · exact hRel.kstRel.spkOk u' j' bEntry' htl
            · intro u' j' pk hmem
              unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
              simp only [List.find?_cons]
              rcases List.mem_cons.mp hmem with heq | htl
              · rcases Prod.mk.inj heq with ⟨hp1, _⟩
                rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
                simp
              · cases ((u.val, j.val) == (u'.val, j'.val))
                · exact hRel.kstRel.bundlesInKst u' j' pk htl
                · rfl
  | genOPK u j o =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      split_ifs
      · exact hnone
      rw [st2_run_get_bind, st2_run_get_bind]
      rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hRel.dsRel.dirsRel (fun u' => u' == u) with
        ⟨h1, h2⟩ | ⟨⟨u₁, dir_u⟩, ⟨u₂, parts⟩, h1, h2, hpair⟩
      · simp only [h1, h2]
        exact hnone
      · have hu2 : u₂ = u := by simpa using List.find?_some h2
        subst u₂
        obtain ⟨hu1, tape, hsplit, hdir_eq⟩ := hpair
        dsimp only at hu1 hdir_eq
        subst u₁
        obtain ⟨_, _, _, _, hopk_eq⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tape
        have hopk_pub := (keygenPub_readbacks realPEParams realXeddsaSignVec .B hn tape).2.2.2.2 o.isLt
        have hopk_sk := (keygenPriv_readbacks realPEParams realXeddsaSignVec .B hn tape).2.2.1 o.isLt
        dsimp only at hopk_pub hopk_sk
        rw [← hdir_eq, hopk_eq o, hsplit] at hopk_pub hopk_sk
        rw [realPEParams_keyPairOf_pub] at hopk_pub
        rw [h1, h2]
        dsimp only
        rw [hopk_pub, hopk_sk]
        dsimp only
        rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_modify_bind, st2_run_modify_bind]
        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        refine hcont _ _ _ _ _ []
          ⟨rfl, kgHopA1DsRel_mirror hRel.dsRel (.genOPK u j o) _,
            ⟨hRel.kstRel.prinTapeOk, hRel.kstRel.prinHasTape, hRel.kstRel.spkOk, ?_,
              hRel.kstRel.bundlesInKst, ?_, hRel.kstRel.initTapesInKst, hRel.kstRel.sendsOpkEq⟩⟩
        · intro u' j' o' oEntry' hfind
          rcases find?_cons_pair_cases hfind with ⟨hkey, rfl⟩ | ⟨_, htl⟩
          · rcases Prod.mk.inj hkey with ⟨hu', hjo⟩
            rcases Prod.mk.inj hjo with ⟨hj', ho'⟩
            rcases Fin.ext hu' with rfl
            rcases Fin.ext hj' with rfl
            rcases Fin.ext ho' with rfl
            exact ⟨parts, h2, rfl, rfl⟩
          · exact hRel.kstRel.opkOk u' j' o' oEntry' htl
        · intro u' j' o' pk hmem
          unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
          simp only [List.find?_cons]
          rcases List.mem_cons.mp hmem with heq | htl
          · rcases Prod.mk.inj heq with ⟨hp1, _⟩
            rcases Prod.mk.inj hp1 with ⟨rfl, hjo⟩
            rcases Prod.mk.inj hjo with ⟨rfl, rfl⟩
            simp
          · cases ((u.val, j.val, o.val) == (u'.val, j'.val, o'.val))
            · exact hRel.kstRel.opksInKst u' j' o' pk htl
            · rfl
  | initiateOPK u i bnd =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.dsRel.baseEq]
      split_ifs
      · exact hnone
      · exact hInitMir (.initiateOPK u i bnd) (.sendOPK u i) u bnd (by simp) (by simp)
          (fun _ _ _ h => by
            injection h with _ _ h
            exact h.symm)
          (fun _ _ _ h => by cases h)
  | initiateNoOPK u i bnd =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.dsRel.baseEq]
      split_ifs
      · exact hnone
      · exact hInitMir (.initiateNoOPK u i bnd) (.sendNoOPK u i) u bnd (by simp) (by simp)
          (fun _ _ _ h => by cases h)
          (fun _ _ _ h => by
            injection h with _ _ h
            exact h.symm)
  | acceptOPK k j o hdr =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.dsRel.baseEq, hRel.dsRel.instMetaEq]
      split_ifs
      · exact hnone
      · exact hAccMir (.acceptOPK k j o hdr) ((hopA1_accept_steps P hRel k j hdr).1 o)
          (by simp) (by simp) (by simp) (by simp)
  | acceptNoOPK k j rIdx hdr =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.dsRel.baseEq]
      split_ifs
      · exact hnone
      · exact hAccMir (.acceptNoOPK k j rIdx hdr) ((hopA1_accept_steps P hRel k j hdr).2 rIdx)
          (by simp) (by simp) (by simp) (by simp)
  | roQuery secrets =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind, st2_run_lift_prob_bind, st2_run_lift_prob_bind,
        bind_assoc, bind_assoc]
      refine EvalDistEq.bind_right _ fun ⟨dk, _⟩ => ?_
      rw [st2_run_lift_set_bind, st2_run_lift_set_bind]
      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont (.drKeyResp dk) ds₁ _ ds₂ _ [] (kgHopA1Rel_upd_kst hRel (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
  | corruptIK u =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.dsRel.instMetaEq]
      split_ifs
      · exact hnone
      · obtain ⟨r, st', hki, hs', ho', hp'⟩ := pqxdhKeyIndImpl_corruptIK_det S P u kst₁
        exact hopA1_det_ki_mirror P (.corruptIK u) hki
          (hmir_simple (kgHopA1Rel_upd_kst hRel (hp'.elim Or.inl fun h => Or.inr ⟨u, h⟩) (Or.inl hs') (Or.inl ho'))
            (.corruptIK u) r (by simp) (by simp) (by simp) (by simp)) cont₁ cont₂ hcont
  | revealSessionKey sid =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      obtain ⟨r, st', hki, hp', hs', ho'⟩ :=
        pqxdhKeyIndImpl_nonKey_det S P (.revealSessionKey sid) (Or.inr (Or.inl ⟨sid, rfl⟩)) kst₁
      exact hopA1_det_ki_mirror P (.revealSessionKey sid) hki
        (hmir_simple (kgHopA1Rel_upd_kst hRel (Or.inl hp') (Or.inl hs') (Or.inl ho'))
          (.revealSessionKey sid) r (by simp) (by simp) (by simp) (by simp)) cont₁ cont₂ hcont
  | revealSpkSk u j =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      obtain ⟨r, st', hki, hp', ho', hs'⟩ := pqxdhKeyIndImpl_revealSpkSk_det S P u j kst₁
      exact hopA1_det_ki_mirror P (.revealSpkSk u j) hki
        (hmir_simple (kgHopA1Rel_upd_kst hRel (Or.inl hp') (hs'.elim Or.inl fun h => Or.inr ⟨(u.val, j.val), h⟩)
          (Or.inl ho')) (.revealSpkSk u j) r (by simp) (by simp) (by simp) (by simp)) cont₁ cont₂ hcont
  | registerKey sk =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      obtain ⟨r, st', hki, hp', hs', ho'⟩ :=
        pqxdhKeyIndImpl_nonKey_det S P (.registerKey sk) (Or.inr (Or.inr ⟨sk, rfl⟩)) kst₁
      exact hopA1_det_ki_mirror P (.registerKey sk) hki
        (hmir_simple (kgHopA1Rel_upd_kst hRel (Or.inl hp') (Or.inl hs') (Or.inl ho'))
          (.registerKey sk) r (by simp) (by simp) (by simp) (by simp)) cont₁ cont₂ hcont

private theorem kgModDrvGuard_facts {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst) (hNrecv : S.N_recv = 1)
    {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr} {bnd : SignalPqxdh.PreKeyBundleInput}
    {u_resp : Fin S.N_id} {j_resp : Fin S.N_recv}
    (hguard : kgModDrvGuard ds₂ sid = some (hdr, bnd, (u_resp, j_resp))) :
    hdr.pqspkId = 1 ∧ hdr.opkId? = bnd.opkB?.map Prod.fst ∧
      (∃ pk, ((u_resp, j_resp), pk) ∈ ds₂.bundles) ∧
      keygenBaseOpkOk ds₂.toModelDriverBase u_resp j_resp bnd = true := by
  unfold kgModDrvGuard at hguard
  split_ifs at hguard
  cases hsnd : ds₂.sends.find? (fun (s, _, _) => s == sid) with
  | none => simp [hsnd] at hguard
  | some se =>
      rcases se with ⟨s0, bnd0, hdr0⟩
      rw [hsnd] at hguard
      dsimp only at hguard
      split_ifs at hguard
      cases hbnd : ds₂.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
          spkB == bnd0.spkB && pqspkB == bnd0.pqspkB && hdr0.spkId == UInt32.ofNat (j.val + 1) &&
            hdr0.pqspkId == UInt32.ofNat (j.val + 1)) with
      | none =>
          rw [hbnd] at hguard
          cases hguard
      | some be =>
          rcases be with ⟨⟨u0, j0⟩, pk0⟩
          rw [hbnd] at hguard
          dsimp only at hguard
          split_ifs at hguard with h3
          injection hguard with hguard
          rcases Prod.mk.inj hguard with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, huj⟩
          rcases Prod.mk.inj huj with ⟨rfl, rfl⟩
          have hsat := List.find?_some hbnd
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat h3
          exact ⟨by
              rw [hsat.2, show j0.val = 0 by omega]
              rfl,
            hRel.kstRel.sendsOpkEq s0 bnd0 hdr0 (List.mem_of_find?_eq_some hsnd),
            ⟨pk0, List.mem_of_find?_eq_some hbnd⟩, h3.1.1.2⟩

private theorem kgHopA1Rel_resolvePrin {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l} {st : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ st ds₂ st) (hn : S.N_opk ≤ 100)
    (u : Fin S.N_id) {parts : KeygenTapeParts S.N_opk}
    (hpt : ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts)) :
    ∃ (e : SignalPqxdh.PrincipalEntry) (dir_raw : List (String × List (BitVec 8)))
      (t : List.Vector (BitVec 8) (keygenTapeLen S.N_opk)),
      st.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) ∧
      ds₁.prinDirs.find? (fun (u', _) => u' == u) = some (u, dir_raw) ∧
      ds₂.prinRegIds.find? (fun (u', _) => u' == u) = some (u, le32Val parts.regIdBytes.toList) ∧
      splitKeygenTape S.N_opk t = parts ∧
      dir_raw = cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
        (filesOf (encodeKeygenOut realPEParams
          (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t).1
          (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t).2 t.toList)) ∧
      e.secIKA0 = vecU8 (clampScalar parts.idSkRaw) ∧
      keygenDirLookup dir_raw publicIdentityKeyFile = some (djbKey (u8Vec 32 e.ikAPk)) := by
  obtain ⟨⟨e, hfe, hsk, _, hpk, _⟩, hreg⟩ := hRel.kstRel.prinTapeOk u parts hpt
  rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hRel.dsRel.dirsRel (fun u' => u' == u) with
    ⟨_, h2⟩ | ⟨⟨u1, dir_raw⟩, ⟨u2, parts'⟩, hdir_f, hpt', hpair⟩
  · rw [hpt] at h2
    cases h2
  · rw [hpt] at hpt'
    injection hpt' with hpt'
    rcases Prod.mk.inj hpt' with ⟨rfl, rfl⟩
    obtain ⟨hu1, t, hsplit, hdir_eq⟩ := hpair
    dsimp only at hu1 hdir_eq
    subst u1
    obtain ⟨hid, _, _, _, _⟩ := pqKeygenModel_fields_from_parts .B S.N_opk t
    have hik : keygenDirLookup dir_raw publicIdentityKeyFile = some (djbKey (u8Vec 32 e.ikAPk)) := by
      rw [hdir_eq, keygenDirLookup_readBack_encodeKeygenOut realPEParams realXeddsaSignVec .B hn t
        (by simp [cliKeygenAllPaths]) (pqKeygenModel_pubIdentityKey_mem realPEParams realXeddsaSignVec .B S.N_opk t),
        hid, hsplit]
      congr 2
      rw [hpk, hsk, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]
    exact ⟨e, dir_raw, t, hfe, hdir_f, hreg, hsplit, hdir_eq, hsk, hik⟩

private theorem hopA1_start_step {S : SignalPqxdh.Setup} {l : Nat}
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    {run₀ : CliRun} {X : UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (mode : BHDrvMode S)
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂) (sid : SignalPqxdh.SessionId S) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    HopA1Step ds₁ kst₁ ds₂ kst₂
      (cliDrvKeygenStartM S l P (cliKeygenRunCoinLogged run₀) mode sid)
      (kgModDrvKeygenStartM S l X realPEParams P mode sid) := by
  intro P _ cont₁ cont₂ hcont
  have hKstEq : kst₁ = kst₂ := hRel.kstEq
  subst hKstEq
  have hn : S.N_opk ≤ 100 := hSetup.2.2
  have hnone := hopA1Step_pure hRel (none : Option Nat) cont₁ cont₂ hcont
  have hguard_eq : keygenDrvGuard ds₁ sid = kgModDrvGuard ds₂ sid := by
    unfold keygenDrvGuard kgModDrvGuard
    rw [list_forall₂_any (fun _ _ hr => by rw [hr.1]) hRel.dsRel.instsRel, hRel.dsRel.baseEq]
    split_ifs
    · rfl
    cases ds₂.sends.find? (fun (s, _, _) => s == sid) with
    | none => rfl
    | some se =>
        rcases se with ⟨_, bnd, hdr⟩
        dsimp only
        rw [list_forall₂_any (fun _ _ hr => by rw [hr.2.1]) hRel.dsRel.instsRel, hRel.dsRel.instMetaEq,
          hRel.dsRel.consumedOpksEq, hRel.dsRel.corrPrinsEq]
        split_ifs
        · rfl
        cases ds₂.bundles.find? (fun x => x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
            hdr.spkId == UInt32.ofNat (x.1.2.val + 1) && hdr.pqspkId == UInt32.ofNat (x.1.2.val + 1))
        all_goals rfl
  unfold cliDrvKeygenStartM kgModDrvKeygenStartM
  rw [st2_run_get_bind, st2_run_get_bind, hguard_eq]
  cases hguard : kgModDrvGuard ds₂ sid with
  | none => exact hnone
  | some gval =>
      rcases gval with ⟨hdr, bnd, u_resp, j_resp⟩
      dsimp only
      obtain ⟨hkpk1, hhdr_opk, ⟨pk_b, hmem_bnd⟩, hopk_ok⟩ := kgModDrvGuard_facts hRel hSetup.2.1 hguard
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      obtain ⟨r₁, st1, hts_eq, hts_p, hts_s, hts_o⟩ :=
        pqxdhKeyIndImpl_nonKey_det S P (.testSession sid) (Or.inl ⟨sid, rfl⟩) kst₁
      rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, hts_eq, pure_bind, pure_bind]
      cases r₁
      all_goals try exact hnone
      · dsimp only
        obtain ⟨r₂, st, hrspk_eq, hr_p, hr_o, hr_s⟩ := pqxdhKeyIndImpl_revealSpkSk_det S P u_resp j_resp st1
        rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, hrspk_eq, pure_bind, pure_bind]
        cases r₂
        all_goals try exact hnone
        · rename_i spkSk
          dsimp only
          have hRel_st : KgHopA1Rel S l ds₁ st ds₂ st :=
            kgHopA1Rel_upd_kst (kgHopA1Rel_upd_kst hRel (Or.inl hts_p) (Or.inl hts_s) (Or.inl hts_o))
              (Or.inl hr_p) (hr_s.elim Or.inl fun h => Or.inr ⟨(u_resp.val, j_resp.val), h⟩) (Or.inl hr_o)
          rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
          refine EvalDistEq.bind_right _ fun t_dr => ?_
          rw [hRel_st.dsRel.initTapesEq]
          cases hit : ds₂.initTapes.find? (fun (s, _, _, _) => s == sid) with
          | none => exact hnone
          | some it =>
              rcases it with ⟨s_it, u_init, bnd_it, t_init⟩
              dsimp only
              have hInitP_isSome := hRel_st.kstRel.initTapesInKst s_it u_init bnd_it t_init
                (List.mem_of_find?_eq_some hit)
              cases hInitP : st.principals.find? (fun (idx, _) => idx == u_init.val) with
              | none =>
                  rw [hInitP] at hInitP_isSome
                  cases hInitP_isSome
              | some peA =>
                  rcases peA with ⟨idxA, initPrinEntry⟩
                  have hidxA : idxA = u_init.val := by simpa using List.find?_some hInitP
                  subst hidxA
                  obtain ⟨partsA, hptA⟩ := hRel_st.kstRel.prinHasTape u_init initPrinEntry hInitP
                  obtain ⟨eA', dirA_raw, tA, hfeA', hdirA_f, hregA, hsplitA, hdirA_eq, hskA, hikA_file⟩ :=
                    kgHopA1Rel_resolvePrin hRel_st hn u_init hptA
                  rw [hInitP] at hfeA'
                  injection hfeA' with hfeA'
                  rcases Prod.mk.inj hfeA' with ⟨_, rfl⟩
                  have hRespSpk_isSome := hRel_st.kstRel.bundlesInKst u_resp j_resp pk_b hmem_bnd
                  cases hRespSpk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
                  | none =>
                      rw [hRespSpk] at hRespSpk_isSome
                      cases hRespSpk_isSome
                  | some beB =>
                      rcases beB with ⟨idxB, respSpkEntry⟩
                      have hidxB : idxB = (u_resp.val, j_resp.val) := by simpa using List.find?_some hRespSpk
                      subst hidxB
                      obtain ⟨partsB, hptB, hspkSkB, hspkPkB, hspkSigB, hkemB, hklrSigB⟩ :=
                        hRel_st.kstRel.spkOk u_resp j_resp respSpkEntry hRespSpk
                      obtain ⟨respPrinEntry, dirB_raw, tB, hRespP, hdirB_f, hregB, hsplitB, hdirB_eq, hskB,
                        hikB_file⟩ := kgHopA1Rel_resolvePrin hRel_st hn u_resp hptB
                      obtain ⟨hidA, hregA_m, _, _, _⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tA
                      obtain ⟨hidB, hregB_m, hspkB_m, hklrB_m, hopkB_m⟩ :=
                        pqKeygenModel_fields_from_parts .B S.N_opk tB
                      have hspk_sigB : vecU8 (realXeddsaSignVec (clampScalar partsB.idSkRaw)
                          (djbKey (keyPairOf realPEParams.C (clampScalar partsB.spkSkRaw)).publicKey.bytes)
                          partsB.rSpk) = respSpkEntry.spkSig := by
                        have h := pqKeygen_spk_sig_eq hP partsB.idSkRaw partsB.spkSkRaw partsB.rSpk
                        dsimp only at h
                        rw [h, ← hspkSkB, ← hspkPkB, ← hspkSigB]
                      have hspkB_read : keygenPubSignedPreKey? dirB_raw =
                          some (1, respSpkEntry.spkPk, respSpkEntry.spkSig) := by
                        have hsp_r := (keygenPub_readbacks realPEParams realXeddsaSignVec .B hn tB).2.2.1 hspkB_m
                        dsimp only at hsp_r
                        rw [hdirB_eq, hsp_r, hsplitB, realPEParams_keyPairOf_pub, hspk_sigB, ← hspkSkB, ← hspkPkB]
                      obtain ⟨hkpB1, hkpB2⟩ := Prod.mk.inj ((pqKeygen_kem_pair_eq partsB.lrSeed).trans hkemB.symm)
                      have hspkSigB_vec : realXeddsaSignVec (clampScalar partsB.idSkRaw)
                          (djbKey (keyPairOf realPEParams.C (clampScalar partsB.spkSkRaw)).publicKey.bytes)
                          partsB.rSpk = u8Vec 64 respSpkEntry.spkSig := by rw [← hspk_sigB, u8Vec_vecU8]
                      have hklrSigB_vec : realXeddsaSignVec (clampScalar partsB.idSkRaw)
                          (kyberKey (toByteVec 1568 (kyber1024KeyPair partsB.lrSeed.toList).1)) partsB.rLr =
                          u8Vec 64 respSpkEntry.pqspkSig := by
                        have h := pqKeygen_klr_sig_eq hP partsB.idSkRaw partsB.lrSeed partsB.rLr
                        dsimp only at h
                        rw [← hkemB] at h
                        dsimp only at h
                        rw [← hklrSigB] at h
                        rw [← h, u8Vec_vecU8]
                      let st_next : SignalPqxdh.KeyIndState S := match hdr.opkId? with
                        | none => st
                        | some opkId =>
                            if opkId.toNat == 0 then st
                            else
                              { st with
                                opkEntries := st.opkEntries.map fun (idx, (e : SignalPqxdh.OpkEntry)) =>
                                  if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                                    (idx, { e with consumed := true })
                                  else (idx, e) }
                      rw [hRel_st.dsRel.regIdsEq]
                      simp only [hdirA_f, hdirB_f, hregA, hregB, hikA_file, hikB_file, hspkB_read, hRespP]
                      have hopk_step :
                          (∃ opkId o oe, hdr.opkId? = some opkId ∧ (opkId.toNat == 0) = false ∧
                            opkId.toNat - 1 = o ∧
                            st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, o)) =
                              some ((u_resp.val, j_resp.val, o), oe) ∧ oe.consumed = true) ∨
                          ∃ (opkIdx? : Option (Fin S.N_opk)) (opkOpt : Option (UInt32 × SignalPqxdh.OpkEntry)),
                            hdr.opkId? = opkIdx?.map (fun o => UInt32.ofNat (o.val + 1)) ∧
                            ((hdr.opkId? = none ∧ opkOpt = none) ∨
                              ∃ opkId o oe, hdr.opkId? = some opkId ∧ opkOpt = some (opkId, oe) ∧
                                (opkId.toNat == 0) = false ∧ opkId.toNat - 1 = o ∧
                                st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, o)) =
                                  some ((u_resp.val, j_resp.val, o), oe) ∧ oe.consumed = false) ∧
                            KgHopA1Rel S l ds₁ st_next ds₂ st_next ∧
                            opkIdx?.map (fun o => (BitVec.ofNat 32 (o.val + 1),
                              (keyPairOf realPEParams.C (clampScalar
                                (toByteVec 32 ((tB.toList.drop (452 + 352 * o.val)).take 32)))).publicKey.bytes)) =
                              opkOpt.map (fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk)) ∧
                            (∀ id, hdr.opkId? = some id →
                              List.lookup id.toBitVec
                                (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB).1.oneTime =
                              List.lookup id.toBitVec
                                (match opkOpt with
                                  | some (id', oe) => [(id'.toBitVec, some (u8Vec 32 oe.opkSk))]
                                  | none => [])) := by
                        cases hbo : bnd.opkB? with
                        | none =>
                            rw [hbo] at hhdr_opk
                            exact Or.inr ⟨none, none, by simp [hhdr_opk], Or.inl ⟨hhdr_opk, rfl⟩,
                              by
                                simp only [st_next, hhdr_opk]
                                exact hRel_st,
                              rfl, fun _ h => by simp [hhdr_opk] at h⟩
                        | some bp =>
                            rcases bp with ⟨opkId, opkPk⟩
                            rw [hbo] at hhdr_opk
                            dsimp only [Option.map_some] at hhdr_opk
                            unfold keygenBaseOpkOk at hopk_ok
                            simp only [hbo, List.any_eq_true] at hopk_ok
                            rcases hopk_ok with ⟨⟨⟨u', j', o⟩, pk'⟩, hmem_o, hcond⟩
                            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                            obtain ⟨⟨⟨⟨hu', hj'⟩, hid_eq⟩, htonat⟩, _⟩ := hcond
                            subst u' j'
                            have ho_isSome := hRel_st.kstRel.opksInKst u_resp j_resp o pk' hmem_o
                            cases hfo : st.opkEntries.find? (fun (idx, _) =>
                                idx == (u_resp.val, j_resp.val, o.val)) with
                            | none =>
                                rw [hfo] at ho_isSome
                                cases ho_isSome
                            | some op =>
                                rcases op with ⟨idxO, oe⟩
                                have hidxO : idxO = (u_resp.val, j_resp.val, o.val) := by
                                  simpa using List.find?_some hfo
                                subst hidxO
                                obtain ⟨partsO, hptO, hosk, hopk⟩ := hRel_st.kstRel.opkOk u_resp j_resp o oe hfo
                                have hparts_eq : partsO = partsB :=
                                  (Prod.mk.inj (Option.some.inj (hptB.symm.trans hptO))).2.symm
                                subst hparts_eq
                                have ho_lt := o.isLt
                                have hid_nat : opkId.toNat = o.val + 1 := by
                                  rw [← hid_eq]
                                  exact Nat.mod_eq_of_lt (by omega)
                                have hnz : (opkId.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
                                have hsub : opkId.toNat - 1 = o.val := by omega
                                cases hcons : oe.consumed with
                                | true => exact Or.inl ⟨opkId, o.val, oe, hhdr_opk, hnz, hsub, hfo, hcons⟩
                                | false =>
                                    have hbv : opkId.toBitVec = BitVec.ofNat 32 (o.val + 1) := by
                                      rw [← hid_eq]
                                      rfl
                                    refine Or.inr ⟨some o, some (opkId, oe),
                                      by
                                        rw [hhdr_opk, ← hid_eq]
                                        rfl,
                                      Or.inr ⟨opkId, o.val, oe, hhdr_opk, rfl, hnz, hsub, hfo, hcons⟩,
                                      by
                                        simp only [st_next, hhdr_opk, hnz, Bool.false_eq_true, ↓reduceIte]
                                        exact kgHopA1Rel_upd_kst hRel_st (Or.inl rfl) (Or.inl rfl)
                                          (Or.inr ⟨(u_resp.val, j_resp.val, opkId.toNat - 1), rfl⟩),
                                      by
                                        simp only [Option.map_some, hbv]
                                        exact congrArg (fun x => some (BitVec.ofNat 32 (o.val + 1), x)) (by
                                          rw [hopkB_m o, hsplitB, hopk, hosk, ← realPEParams_keyPairOf_pub,
                                            u8Vec_vecU8]),
                                      fun id' hid' => by
                                        rcases Option.some.inj (hhdr_opk ▸ hid') with rfl
                                        dsimp only
                                        rw [hbv, lookup_oneTime_keygen realPEParams realXeddsaSignVec .B hn tB o,
                                          hopkB_m o, hsplitB]
                                        simp only [List.lookup, beq_self_eq_true]
                                        rw [hosk, u8Vec_vecU8]⟩
                      rcases hopk_step with ⟨opkId, o, oe, hhdr_s, hnz, hsub, hfo, hcons⟩ |
                        ⟨opkIdx?, opkOpt, hhdr_map, hstep_red, hRel_next, hopk_bundle, hopk_lookup⟩
                      · simp only [hhdr_s, hnz, hsub, hfo, hcons, Bool.false_eq_true, Bool.not_true,
                          Bool.not_false, ↓reduceIte, pure_bind]
                        exact hnone
                      · suffices hmain :
                            ((((do
                              let some bundleFiles := copyPublicBundle dirB_raw hdr.opkId? | return none
                              let some stA0 ← StateT.lift (StateT.lift (cliKeygenInitM (cliKeygenRunCoinLogged run₀)
                                (cliKeygenPartyPaths .A S.N_opk)
                                (dirA_raw.filter (fun x : String × List (BitVec 8) => x.1 != addressFile) ++
                                  [(addressFile, textBytes (keygenPartyAddress .A).text),
                                   (identityFile (partyAddressName .B), djbKey (u8Vec 32 respPrinEntry.ikAPk))])
                                bundleFiles (u8Vec 32 respSpkEntry.spkPk) (appendInitiateTape t_init t_dr)))
                                | return none
                              let stB0 : KeygenCliPartyState :=
                                { bin := ⟨.B, [], ⟨0, []⟩⟩
                                  paths := cliKeygenPartyPaths .B S.N_opk
                                  dir := dirB_raw ++
                                    [(identityFile (partyAddressName .A),
                                      djbKey (u8Vec 32 initPrinEntry.ikAPk))] }
                              let gs0 := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map fun b =>
                                (cliKeygenSchemeM (cliKeygenRunCoinLogged run₀) l
                                  (le32Val partsA.regIdBytes.toList) hdr stA0 stB0).initState () b
                              let bi : KeygenCliInst S l :=
                                { sid := sid
                                  hdr := hdr
                                  idBBytes := bnd.ikB
                                  respSlot := (u_resp, j_resp)
                                  regIdA := le32Val partsA.regIdBytes.toList
                                  regIdB := le32Val partsB.regIdBytes.toList
                                  gs := gs0 }
                              let im0 : ModelDriverInstanceMeta S :=
                                { respPrin := some u_resp
                                  respSpkIdx := some j_resp
                                  instOpkId? := bnd.opkB?.map Prod.fst }
                              StateT.lift (set st_next)
                              set { ds₁ with
                                prinRegIds := ds₂.prinRegIds
                                insts := ds₁.insts ++ [bi]
                                instMeta := ds₁.instMeta ++ [im0]
                                initTapes := ds₂.initTapes }
                              return some ds₁.insts.length : KeygenCliDrvMT S l CoinLogM (Option Nat)).run
                              ds₁).run kst₁).run >>= cont₁) =ᵈ
                            ((((do
                              let stA_min : PqParty :=
                                { party := .A
                                  me := ⟨u8Vec 32 initPrinEntry.secIKA0, le32Val partsA.regIdBytes.toList⟩
                                  peerId := some ⟨⟨u8Vec 32 respPrinEntry.ikAPk⟩⟩
                                  session := none
                                  signed := []
                                  oneTime := []
                                  kyberOneTime := []
                                  kyberLastResort := [] }
                              let b_copy : PreKeyBundleFields :=
                                { idPub := u8Vec 32 respPrinEntry.ikAPk
                                  regId := le32Val partsB.regIdBytes.toList
                                  spkId := 1#32
                                  spkPub := u8Vec 32 respSpkEntry.spkPk
                                  spkSig := u8Vec 64 respSpkEntry.spkSig
                                  kpkId := 1#32
                                  kpkPub := u8Vec 1568 respSpkEntry.pqspkPk
                                  kpkSig := u8Vec 64 respSpkEntry.pqspkSig
                                  opk := opkOpt.map fun p : UInt32 × SignalPqxdh.OpkEntry =>
                                    (p.1.toBitVec, u8Vec 32 p.2.opkPk) }
                              let some stA0 := kgModInit X realPEParams stA_min b_copy (appendInitiateTape t_init t_dr)
                                | return none
                              let stB_min : PqParty :=
                                { party := .B
                                  me := ⟨u8Vec 32 respPrinEntry.secIKA0, le32Val partsB.regIdBytes.toList⟩
                                  peerId := some ⟨⟨u8Vec 32 initPrinEntry.ikAPk⟩⟩
                                  session := none
                                  signed := [(1#32, ⟨u8Vec 32 respSpkEntry.spkSk,
                                    u8Vec 64 respSpkEntry.spkSig, 0#64⟩)]
                                  oneTime := match opkOpt with
                                    | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))]
                                    | none => []
                                  kyberOneTime := []
                                  kyberLastResort := [(1#32, ⟨u8Vec 1568 respSpkEntry.pqspkPk,
                                    u8Vec 3168 respSpkEntry.pqspkSk, u8Vec 64 respSpkEntry.pqspkSig, 0#64⟩, [])] }
                              let stB0 : KgModPartyState := ⟨⟨.B, [], ⟨0, []⟩⟩, stB_min⟩
                              let gs0 := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map fun b =>
                                (smSchemeCoinLogged (kgModScheme X realPEParams l
                                  (le32Val partsA.regIdBytes.toList) hdr stA0 stB0)).initState () b
                              let bi : KgModInst S l :=
                                { sid := sid
                                  hdr := hdr
                                  idBBytes := bnd.ikB
                                  respSlot := (u_resp, j_resp)
                                  regIdA := le32Val partsA.regIdBytes.toList
                                  regIdB := le32Val partsB.regIdBytes.toList
                                  gs := gs0 }
                              let im0 : ModelDriverInstanceMeta S :=
                                { respPrin := some u_resp
                                  respSpkIdx := some j_resp
                                  instOpkId? := bnd.opkB?.map Prod.fst }
                              StateT.lift (set st_next)
                              set { ds₂ with
                                insts := ds₂.insts ++ [bi]
                                instMeta := ds₂.instMeta ++ [im0] }
                              return some ds₂.insts.length : KgModDrvM S l (Option Nat)).run ds₂).run kst₁).run >>=
                              cont₂) by
                          rcases hstep_red with ⟨h1, rfl⟩ | ⟨_, _, _, h1, rfl, hnz, hsub, hfo, hcons⟩
                          · simp only [st_next, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at hmain ⊢
                            exact hmain
                          · simp only [st_next, h1, hnz, hsub, hfo, hcons, Bool.not_false, Bool.not_true,
                              Bool.false_eq_true, ↓reduceIte, pure_bind] at hmain ⊢
                            exact hmain
                        let regIdA := le32Val partsA.regIdBytes.toList
                        let regIdB := le32Val partsB.regIdBytes.toList
                        let b_copy : PreKeyBundleFields :=
                          { idPub := u8Vec 32 respPrinEntry.ikAPk
                            regId := regIdB
                            spkId := 1#32
                            spkPub := u8Vec 32 respSpkEntry.spkPk
                            spkSig := u8Vec 64 respSpkEntry.spkSig
                            kpkId := 1#32
                            kpkPub := u8Vec 1568 respSpkEntry.pqspkPk
                            kpkSig := u8Vec 64 respSpkEntry.pqspkSig
                            opk := opkOpt.map fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk) }
                        have hcopy_eq : copyPublicBundle dirB_raw hdr.opkId? =
                            some ((publicBundleOf b_copy).files bundleDir) := by
                          rw [hdirB_eq, hhdr_map]
                          have hcp := copyPublicBundle_keygen_eq_publicBundleOf realPEParams realXeddsaSignVec .B hn
                            tB hspkB_m hklrB_m opkIdx?
                          dsimp only at hcp
                          rw [hcp]
                          refine congrArg (fun x => some ((publicBundleOf x).files bundleDir)) ?_
                          dsimp only [b_copy]
                          simp only [PreKeyBundleFields.mk.injEq]
                          obtain ⟨eB', hfeB', _, _, hpkB, _⟩ := (hRel_st.kstRel.prinTapeOk u_resp partsB hptB).1
                          rcases Prod.mk.inj (Option.some.inj (hRespP.symm.trans hfeB')) with ⟨_, rfl⟩
                          exact ⟨by rw [hregB_m, hsplitB], hopk_bundle, trivial,
                            by rw [hsplitB, hspkPkB, hspkSkB, ← realPEParams_keyPairOf_pub, u8Vec_vecU8],
                            by rw [hsplitB, hspkSigB_vec], trivial, by rw [hsplitB, ← hkpB1, u8Vec_vecU8],
                            by rw [hsplitB, hklrSigB_vec],
                            by rw [hidB, hsplitB, hpkB, hskB, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]⟩
                        rw [hcopy_eq]
                        dsimp only
                        let rA := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tA
                        let rB := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB
                        have hInvA0 := keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hn tA
                        have hInvB0 := keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hn tB
                        dsimp only at hInvA0 hInvB0
                        rw [← hdirA_eq] at hInvA0
                        rw [← hdirB_eq] at hInvB0
                        have hdirA_all : ∀ f ∈ dirA_raw, f.1 ∈ cliKeygenAllPaths S.N_opk := fun f hf => by
                          rw [hdirA_eq] at hf
                          rcases List.mem_filterMap.mp hf with ⟨p, hp, hmap⟩
                          rcases Option.map_eq_some_iff.mp hmap with ⟨_, _, rfl⟩
                          exact hp
                        have hInvA := keygenDirInv_dirA_init hInvA0 rfl rfl hdirA_all (u8Vec 32 respPrinEntry.ikAPk)
                        have hInvB := keygenDirInv_initPeer .B hInvB0 rfl rfl (fun h => by cases h)
                          (u8Vec 32 initPrinEntry.ikAPk)
                        let stA_pre : PqParty :=
                          { rA.1 with
                            party := .A
                            peerId := some ⟨⟨u8Vec 32 respPrinEntry.ikAPk⟩⟩ }
                        let stA_min : PqParty :=
                          { party := .A
                            me := ⟨u8Vec 32 initPrinEntry.secIKA0, regIdA⟩
                            peerId := some ⟨⟨u8Vec 32 respPrinEntry.ikAPk⟩⟩
                            session := none
                            signed := []
                            oneTime := []
                            kyberOneTime := []
                            kyberLastResort := [] }
                        have hmeA : stA_pre.me = stA_min.me := by
                          dsimp only [stA_pre, stA_min, rA]
                          rcases h : (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tA).1.me with ⟨sk0, rg0⟩
                          rw [h] at hidA hregA_m
                          dsimp only at hidA hregA_m
                          rw [hidA, hsplitA, hskA, u8Vec_vecU8, hregA_m, hsplitA]
                        have hinit_eq := cliKeygenInitM_eq_kgModInit (X := X) (hdr := hdr) hn hSpec hDir hInvA rfl
                          (by
                            change 0 ≤ 1
                            omega)
                          (by
                            change rA.1.kyberLastResort.length ≤ 1
                            unfold rA pqKeygenModel
                            simp)
                          rfl hmeA
                          rfl b_copy (appendInitiateTape t_init t_dr)
                        let stB_pre : PqParty := { rB.1 with peerId := some ⟨⟨u8Vec 32 initPrinEntry.ikAPk⟩⟩ }
                        let stB_min : PqParty :=
                          { party := .B
                            me := ⟨u8Vec 32 respPrinEntry.secIKA0, regIdB⟩
                            peerId := some ⟨⟨u8Vec 32 initPrinEntry.ikAPk⟩⟩
                            session := none
                            signed := [(1#32, ⟨u8Vec 32 respSpkEntry.spkSk, u8Vec 64 respSpkEntry.spkSig, 0#64⟩)]
                            oneTime := match opkOpt with
                              | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))]
                              | none => []
                            kyberOneTime := []
                            kyberLastResort := [(1#32, ⟨u8Vec 1568 respSpkEntry.pqspkPk,
                              u8Vec 3168 respSpkEntry.pqspkSk, u8Vec 64 respSpkEntry.pqspkSig, 0#64⟩, [])] }
                        have hRelB : KgPartyRel S.N_opk hdr .B
                            { bin := ⟨.B, [], ⟨0, []⟩⟩
                              paths := cliKeygenPartyPaths .B S.N_opk
                              dir := dirB_raw ++
                                [(identityFile (partyAddressName .A), djbKey (u8Vec 32 initPrinEntry.ikAPk))] }
                            ⟨⟨.B, [], ⟨0, []⟩⟩, stB_min⟩ := by
                          refine ⟨rfl, rfl, rfl, stB_pre, hInvB, by
                              change 0 ≤ 1
                              omega,
                            by
                              change rB.1.kyberLastResort.length ≤ 1
                              rw [hklrB_m]
                              simp,
                            ⟨rfl, by
                                dsimp only [stB_pre, stB_min, rB]
                                rcases h : (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB).1.me with
                                  ⟨sk0, rg0⟩
                                rw [h] at hidB hregB_m
                                dsimp only at hidB hregB_m
                                rw [hidB, hsplitB, hskB, u8Vec_vecU8, hregB_m, hsplitB],
                              rfl, rfl, fun _ _ => ⟨?_, ?_, ?_, rfl, fun id hid => by
                                cases opkOpt
                                all_goals exact hopk_lookup id hid⟩⟩,
                            ⟨rfl, rfl, rfl, rfl⟩⟩
                          · dsimp only [stB_pre, stB_min, rB]
                            rw [hspkB_m, hsplitB, hspkSigB_vec,
                              show clampScalar partsB.spkSkRaw = u8Vec 32 respSpkEntry.spkSk by
                                rw [hspkSkB, u8Vec_vecU8]]
                          · dsimp only [stB_pre, stB_min, rB]
                            rw [hklrB_m, hsplitB, hklrSigB_vec,
                              show toByteVec 1568 (kyber1024KeyPair partsB.lrSeed.toList).1 =
                                u8Vec 1568 respSpkEntry.pqspkPk by rw [← hkpB1, u8Vec_vecU8],
                              show toByteVec 3168 (kyber1024KeyPair partsB.lrSeed.toList).2 =
                                u8Vec 3168 respSpkEntry.pqspkSk by rw [← hkpB2, u8Vec_vecU8]]
                          · rw [List.lookup_eq_none_iff]
                            unfold stB_pre rB pqKeygenModel
                            simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range]
                            rintro ⟨k0, _⟩ ⟨a, ha, hpair⟩
                            rcases Prod.mk.inj hpair with ⟨rfl, _⟩
                            refine bne_iff_ne.mpr fun heq => ?_
                            have hto := congrArg BitVec.toNat heq
                            simp only [BitVec.toNat_ofNat] at hto
                            omega
                        rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
                        dsimp only [cliKeygenInitM, cliKeygenRunCoinLogged]
                        rw [kgWriterT_run_map_liftM_pure_bind]
                        rcases hinit_eq with ⟨hno1, hno2⟩ | ⟨stA1, stA2, hso1, hso2, hRelA⟩
                        · erw [hno1]
                          dsimp only [stA_min, b_copy] at hno2
                          rw [hno2]
                          exact hnone
                        · erw [hso1]
                          dsimp only [stA_min, b_copy] at hso2
                          rw [hso2]
                          dsimp only
                          rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_set_bind, st2_run_set_bind]
                          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind,
                            List.Forall₂.length_eq hRel_st.dsRel.instsRel]
                          have hfa :
                              ∀ {l₁ : List (KeygenCliInst S l)} {l₂ : List (KgModInst S l)} {x y},
                                List.Forall₂ (KgInstRel S.N_opk) l₁ l₂ →
                                KgInstRel S.N_opk x y →
                                List.Forall₂ (KgInstRel S.N_opk) (l₁ ++ [x]) (l₂ ++ [y]) := by
                            intro l₁ l₂ x y h hxy
                            induction h with
                            | nil => exact .cons hxy .nil
                            | cons h1 _ ih => exact .cons h1 ih
                          refine hcont (some ds₂.insts.length) _ st_next _ st_next []
                            ⟨rfl,
                              ⟨hRel_next.dsRel.baseEq, rfl, by simp [hRel_next.dsRel.instMetaEq], rfl,
                                hRel_next.dsRel.corrPrinsEq, hRel_next.dsRel.revealedSpksEq,
                                hRel_next.dsRel.consumedOpksEq, hfa hRel_next.dsRel.instsRel ?_,
                                hRel_next.dsRel.dirsRel⟩,
                              ⟨hRel_next.kstRel.prinTapeOk, hRel_next.kstRel.prinHasTape, hRel_next.kstRel.spkOk,
                                hRel_next.kstRel.opkOk, hRel_next.kstRel.bundlesInKst, hRel_next.kstRel.opksInKst,
                                hRel_next.kstRel.initTapesInKst, hRel_next.kstRel.sendsOpkEq⟩⟩
                          refine ⟨rfl, rfl, hkpk1, rfl, rfl, rfl, rfl, ?_⟩
                          cases mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
                          | none => trivial
                          | some b =>
                              refine ⟨?_, fun P => by
                                cases P with
                                | A => exact hRelA
                                | B => exact hRelB⟩
                              simp only [cliKeygenMapGameState, SMSchemeRM.initState, cliKeygenSchemeM,
                                smSchemeCoinLogged, kgModScheme, GameState.mk.injEq, and_true]
                              funext P
                              cases P with
                              | A => exact hRelA.1
                              | B => rfl

private theorem hopA1_sm_step {S : SignalPqxdh.Setup} {ℓ qep : Nat} {Pt : Type}
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {run₀ : CliRun} {X : UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ds₁ : KeygenCliDriverState S ℓ} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S ℓ} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S ℓ ds₁ kst₁ ds₂ kst₂) (q : (cliGameDrSpec ℓ (BitVec 512)).Domain) :
    HopA1Step ds₁ kst₁ ds₂ kst₂
      (keygenDrvSMCoinLogged S ℓ run₀ qep decT encT
        (liftQueryImplStateT2 (n := CoinLogM) (bhNoExtWithSpqr (M := KeygenCliDrvM S ℓ))) q)
      (kgModDrvSM S ℓ X realPEParams qep decT encT q) := by
  intro β cont₁ cont₂ hcont
  have hKstEq : kst₁ = kst₂ := hRel.kstEq
  subst hKstEq
  have hpure := fun r => hopA1Step_pure hRel r cont₁ cont₂ hcont
  have hupd_inst : ∀ {insts₁ insts₂ meta₁ meta₂},
      meta₁ = meta₂ → List.Forall₂ (KgInstRel S.N_opk) insts₁ insts₂ →
      KgHopA1Rel S ℓ
        { ds₁ with
          insts := insts₁
          instMeta := meta₁ } kst₁
        { ds₂ with
          insts := insts₂
          instMeta := meta₂ } kst₁ := fun hm hi =>
    ⟨rfl,
      ⟨hRel.dsRel.baseEq, hRel.dsRel.regIdsEq, hm, hRel.dsRel.initTapesEq, hRel.dsRel.corrPrinsEq,
        hRel.dsRel.revealedSpksEq, hRel.dsRel.consumedOpksEq, hi, hRel.dsRel.dirsRel⟩,
      ⟨hRel.kstRel.prinTapeOk, hRel.kstRel.prinHasTape, hRel.kstRel.spkOk, hRel.kstRel.opkOk,
        hRel.kstRel.bundlesInKst, hRel.kstRel.opksInKst, hRel.kstRel.initTapesInKst, hRel.kstRel.sendsOpkEq⟩⟩
  have hcorr : ∀ {bi₁ bi₂}, KgInstRel S.N_opk bi₁ bi₂ →
      keygenInstIkACorrupted ds₁ bi₁ = kgModInstIkACorrupted ds₂ bi₂ := fun {_ _} hbi => by
    unfold keygenInstIkACorrupted kgModInstIkACorrupted
    have hpr : ds₁.prins = ds₂.prins := congrArg ModelDriverBase.prins hRel.dsRel.baseEq
    rw [hbi.1, hbi.2.1, hRel.dsRel.corrPrinsEq, hpr]
    rfl
  rcases q with ⟨i, sq⟩
  have hclean : keygenDrvInstClean ds₁ i = kgModDrvInstClean ds₂ i := by
    unfold keygenDrvInstClean kgModDrvInstClean
    rw [hRel.dsRel.instMetaEq, hRel.dsRel.revealedSpksEq]
    rcases list_forall₂_getElem? hRel.dsRel.instsRel i with ⟨h1, h2⟩ | ⟨bi₁, bi₂, h1, h2, hbi⟩
    · rw [h1, h2]
    · rw [h1, h2]
      cases ds₂.instMeta[i]? with
      | none => rfl
      | some _ =>
          dsimp only
          rw [hbi.1, hbi.2.2.2.2.1]
  dsimp only [keygenDrvSMCoinLogged, kgModDrvSM]
  rw [st2_run_get_bind, st2_run_get_bind, hclean]
  split_ifs
  · exact hpure _
  · rw [hRel.dsRel.instMetaEq]
    rcases list_forall₂_getElem? hRel.dsRel.instsRel i with ⟨h1, h2⟩ | ⟨bi₁, bi₂, h1, h2, hbi⟩
    · rw [h1, h2]
      exact hpure _
    · rw [h1, h2]
      cases ds₂.instMeta[i]? with
      | none => exact hpure _
      | some im =>
          dsimp only
          rw [hcorr hbi]
          split_ifs
          · rw [st2_run_set_bind, st2_run_set_bind]
            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont _ _ kst₁ _ kst₁ [] (hupd_inst rfl hRel.dsRel.instsRel)
          · have hgs := hbi.2.2.2.2.2.2.2
            cases hg1 : bi₁.gs with
            | none =>
                cases hg2 : bi₂.gs with
                | none =>
                    dsimp only
                    rw [st2_run_liftQueryImplStateT2_bhNoExt_bind, st2_run_set_bind, st2_run_set_bind]
                    simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                    have hma : keygenMetaAfterSM ds₁ bi₁ im sq (bhSmDefaultWithSpqr sq) =
                        kgModMetaAfterSM ds₂ bi₂ im sq (bhSmDefaultWithSpqr sq) := by
                      unfold keygenMetaAfterSM kgModMetaAfterSM
                      rw [hcorr hbi]
                    rw [hma]
                    exact hcont _ _ kst₁ _ kst₁ [] (hupd_inst rfl hRel.dsRel.instsRel)
                | some _ =>
                    rw [hg1, hg2] at hgs
                    cases hgs
            | some gs₁ =>
                cases hg2 : bi₂.gs with
                | none =>
                    rw [hg1, hg2] at hgs
                    cases hgs
                | some gs₂ =>
                    rw [hg1, hg2] at hgs
                    dsimp only
                    have halign_st : ∀ {St : Type} (gs : GameState St (Plain ℓ) Bytes) c P,
                        (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs).st P = gs.st P := fun gs c P => by
                      unfold bhAlignTransForBob
                      split_ifs
                      · rfl
                      cases bhPartneredInnerBytes true bi₂.regIdA bi₂.hdr c
                      all_goals rfl
                    have hset_rel : ∀ {α' β' : Type} {R : α' → β' → Prop} {l₁ : List α'} {l₂ : List β'},
                        List.Forall₂ R l₁ l₂ → ∀ idx {x y}, R x y → List.Forall₂ R (l₁.set idx x) (l₂.set idx y) := by
                      intro _ _ _ _ _ h idx _ _ hxy
                      induction h generalizing idx with
                      | nil => exact .nil
                      | cons hab htl ih =>
                          cases idx with
                          | zero => exact .cons hxy htl
                          | succ j => exact .cons hab (ih j)
                    have hrun_std : ∀ (sq' : (cliGameSmSpec ℓ (BitVec 512)).Domain)
                        (c₁ : (((cliGameSmSpec ℓ (BitVec 512)).Range sq' × KeygenCliDriverState S ℓ) ×
                          SignalPqxdh.KeyIndState S) × List (BitVec 512) → ProbComp β)
                        (c₂ : (((cliGameSmSpec ℓ (BitVec 512)).Range sq' × KgModDriverState S ℓ) ×
                          SignalPqxdh.KeyIndState S) × List (BitVec 512) → ProbComp β),
                        (∀ r ds₁' ds₂' w, KgHopA1Rel S ℓ ds₁' kst₁ ds₂' kst₁ →
                          c₁ (((r, ds₁'), kst₁), w) =ᵈ c₂ (((r, ds₂'), kst₁), w)) →
                        ((((keygenRunStdSMCoinLogged S ℓ run₀ qep decT encT ds₁ i bi₁ im gs₁ sq').run ds₁).run
                          kst₁).run >>= c₁) =ᵈ
                          ((((kgModRunStdSM S ℓ X realPEParams qep decT encT ds₂ i bi₂ im gs₂ sq').run ds₂).run
                            kst₁).run >>= c₂) := by
                      intro sq' c₁ c₂ hc
                      unfold keygenRunStdSMCoinLogged kgModRunStdSM
                      rw [hbi.2.2.2.2.2.1, hbi.2.1]
                      let gsIn₁ := match sq' with
                        | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₁
                        | _ => gs₁
                      let gsIn₂ := match sq' with
                        | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₂
                        | _ => gs₂
                      have hst_in : ∀ {St : Type} (gs : GameState St (Plain ℓ) Bytes) P,
                          (match sq' with
                            | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs
                            | _ => gs).st P = gs.st P := fun gs P => by
                        rcases sq' with (((_ | _) | ⟨P', _⟩) | _) | _
                        all_goals try rfl
                        cases P' with
                        | A => rfl
                        | B => exact halign_st gs _ P
                      have hgsIn : KgGameStateRel S.N_opk bi₂.hdr gsIn₁ gsIn₂ := by
                        rcases sq' with (((_ | _) | ⟨P, c⟩) | _) | _
                        all_goals try exact hbi.2.1 ▸ hgs
                        cases P with
                        | A => exact hbi.2.1 ▸ hgs
                        | B => exact kgGameStateRel_bhAlignTransForBob (hbi.2.1 ▸ hgs) im.bobAccepted bi₂.regIdA c
                      rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg, stateT_run_lift_bind_kg,
                        stateT_run_lift_bind_kg, kgWriterT_run_bind, kgWriterT_run_bind, bind_assoc, bind_assoc,
                        ← hst_in gs₁ .A, ← hst_in gs₁ .B, ← hst_in gs₂ .A, ← hst_in gs₂ .B]
                      refine cliOracleImplRM_hopA1_step (X := X) hSetup.2.2 hℓ hSpec hDir decT encT
                        (hbi.2.1 ▸ hbi.2.2.1) hgsIn sq' _ _ fun r gs₁Out gs₂Out w hOut => ?_
                      dsimp only
                      rw [st2_run_set_bind, st2_run_set_bind]
                      simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
                      have hma : keygenMetaAfterSM ds₁ bi₁ im sq' r = kgModMetaAfterSM ds₂ bi₂ im sq' r := by
                        unfold keygenMetaAfterSM kgModMetaAfterSM
                        rw [hcorr hbi]
                      rw [hma]
                      refine hc r _ _ w (hupd_inst (by simp [hRel.dsRel.instMetaEq])
                        (hset_rel hRel.dsRel.instsRel i ⟨hbi.1, rfl, hbi.2.1 ▸ hbi.2.2.1, hbi.2.2.2.1,
                          hbi.2.2.2.2.1, rfl, hbi.2.2.2.2.2.2.1, ?_⟩))
                      dsimp only
                      have htr_orig : gs₁.trans = gs₂.trans := congrArg GameState.trans hgs.1
                      have hset_tr : ∀ tr, KgGameStateRel S.N_opk bi₂.hdr
                          { gs₁Out with trans := tr } { gs₂Out with trans := tr } := fun tr =>
                        ⟨kgGameStateRel_map hOut (fun g => { g with trans := tr }) fun _ _ => rfl, hOut.2⟩
                      rcases sq' with (((_ | _) | ⟨P, c⟩) | _) | _
                      all_goals try exact hOut
                      cases P with
                      | A => exact hOut
                      | B =>
                          cases r with
                          | none =>
                              rw [htr_orig]
                              exact hset_tr gs₂.trans
                          | some rr =>
                              cases rr with
                              | rejected =>
                                  rw [htr_orig]
                                  exact hset_tr gs₂.trans
                              | accepted _ _ _ =>
                                  dsimp only
                                  have hin_al :
                                      (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₁).inTransit .A c =
                                      (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₂).inTransit .A c :=
                                    kgGameStateRel_obs (kgGameStateRel_bhAlignTransForBob (hbi.2.1 ▸ hgs)
                                      im.bobAccepted bi₂.regIdA c) (fun g => g.inTransit .A c) fun _ _ => rfl
                                  rw [hin_al, htr_orig]
                                  cases (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₂).inTransit .A c with
                                  | none => exact hset_tr gs₂.trans
                                  | some rec => exact hset_tr (gs₂.trans.filter fun r => r.pos != rec.pos)
                    rcases sq with (((_ | _) | ⟨P, c⟩) | ⟨P, c⟩) | _
                    all_goals try exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                    · cases P
                      all_goals
                        dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                        try rw [hbi.2.2.2.2.2.1, hbi.2.1]
                        split_ifs
                        · exact hpure none
                        · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                    · cases P with
                      | A =>
                          dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                          split_ifs
                          · exact hpure none
                          · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                      | B =>
                          dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                          have hpit : bhPartneredInTransitA true bi₁.regIdA bi₁.hdr c gs₁ =
                              bhPartneredInTransitA true bi₂.regIdA bi₂.hdr c gs₂ := by
                            have htr : gs₁.trans = gs₂.trans := congrArg GameState.trans hgs.1
                            unfold bhPartneredInTransitA
                            rw [hbi.2.2.2.2.2.1, hbi.2.1, htr]
                          rw [hpit, hbi.2.2.2.2.2.1, hbi.2.1]
                          split_ifs
                          · simp only [StateT.run_bind, StateT.run_pure, kgWriterT_run_bind,
                              kgWriterT_run_pure, map_pure, bind_assoc, pure_bind, List.append_nil]
                            exact hrun_std (.inl (.inr (.B, c)))
                              (fun x => cont₁ (((match x.1.1.1 with
                                | some .rejected => none
                                | _ => x.1.1.1, x.1.1.2), x.1.2), x.2))
                              (fun x => cont₂ (((match x.1.1.1 with
                                | some .rejected => none
                                | _ => x.1.1.1, x.1.1.2), x.1.2), x.2))
                              (fun r _ _ w h' => hcont _ _ kst₁ _ kst₁ w h')
                          · exact hpure none
                          · exact hpure none
                          · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')

private theorem hopA1_step {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (t : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (ds₁ : KeygenCliDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
    (ds₂ : KgModDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
    (hRel : KgHopA1Rel S ℓ ds₁ kst₁ ds₂ kst₂) :
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    HopA1Step ds₁ kst₁ ds₂ kst₂
      (keygenDrvImplCoinLogged S ℓ P run₀ qep decT encT bhNoExtWithSpqr mode t)
      (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode t) := by
  intro X P _ cont₁ cont₂ hcont
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · change ((((StateT.lift (liftM
      (QueryImpl.ofLift unifSpec ProbComp t_unif)) : KeygenCliDrvMT S ℓ CoinLogM _).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp t_unif)) : KgModDrvM S ℓ _).run ds₂).run kst₂).run >>=
        cont₂)
    rw [st2_run_lift_prob, st2_run_lift_prob, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    exact EvalDistEq.bind_right _ fun r => hcont r ds₁ kst₁ ds₂ kst₂ [] hRel
  · exact hopA1_ki_step hSetup hP hKg hRel t_ki cont₁ cont₂ hcont
  · cases t_ctl with
    | startDR sid => exact hopA1_start_step hSetup hP hSpec hDir mode hRel sid cont₁ cont₂ hcont
  · exact hopA1_sm_step hSetup hℓ hSpec hDir decT encT hRel t_sm cont₁ cont₂ hcont

private theorem hopA1_exp_core (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (fresh : SignalPqxdh.KeyIndState S → Bool)
    (impl₁ : Bool → QueryImpl (cliGameSpec S ℓ (BitVec 512)) (KeygenCliDrvMT S ℓ CoinLogM))
    (impl₂ : Bool → QueryImpl (cliGameSpec S ℓ (BitVec 512)) (KgModDrvM S ℓ))
    (hstep : ∀ b t ds₁ kst₁ ds₂ kst₂, KgHopA1Rel S ℓ ds₁ kst₁ ds₂ kst₂ →
      HopA1Step ds₁ kst₁ ds₂ kst₂ (impl₁ b t) (impl₂ b t))
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (WriterT.run do
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ← (((simulateQ (impl₁ b) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
        if !fresh st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || keygenDriverSomeInstanceWon ds b)) =ᵈ
      (WriterT.run do
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ← (((simulateQ (impl₂ b) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
        if !fresh st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || kgModDriverSomeInstanceWon ds b)) := by
  simp only [kgWriterT_run_bind, kgWriterT_run_liftM, bind_map_left, List.nil_append, Prod.mk.eta,
    show (fun x : Bool × List (BitVec 512) => x) = id from rfl, id_map]
  refine EvalDistEq.bind_right _ fun b => ?_
  have hempty : KgHopA1Rel S ℓ {} (SignalPqxdh.KeyIndState.empty S true) {} (SignalPqxdh.KeyIndState.empty S true) := by
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .nil, .nil⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [SignalPqxdh.KeyIndState.empty]
  refine simulateQ_twoState_coinLogged_cps (β := Bool × List (BitVec 512))
    (impl₁ b) (impl₂ b) (KgHopA1Rel S ℓ) (fun t ds₁ kst₁ ds₂ kst₂ hRel => hstep b t ds₁ kst₁ ds₂ kst₂ hRel)
    A.run {} (SignalPqxdh.KeyIndState.empty S true) {} (SignalPqxdh.KeyIndState.empty S true)
    hempty _ _ (fun b' ds₁ kst₁ ds₂ kst₂ w hRel => ?_)
  have hKstEq := hRel.kstEq
  subst hKstEq
  have hwon : keygenDriverSomeInstanceWon ds₁ b = kgModDriverSomeInstanceWon ds₂ b := by
    unfold keygenDriverSomeInstanceWon kgModDriverSomeInstanceWon
    refine list_forall₂_any (fun bi₁ bi₂ hbi => ?_) hRel.dsRel.instsRel
    have hgs := hbi.2.2.2.2.2.2.2
    cases hg1 : bi₁.gs with
    | none =>
        cases hg2 : bi₂.gs with
        | none => rfl
        | some _ =>
            rw [hg1, hg2] at hgs
            cases hgs
    | some _ =>
        cases hg2 : bi₂.gs with
        | none =>
            rw [hg1, hg2] at hgs
            cases hgs
        | some _ =>
            rw [hg1, hg2] at hgs
            dsimp only
            rw [kgGameStateRel_obs hgs GameState.b fun _ _ => rfl,
              kgGameStateRel_obs hgs GameState.win fun _ _ => rfl]
  rw [hwon]

theorem hopA1_cliCoinLogged_eq_modelCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    keygenCliExpCoinLogged S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A =ᵈ
      keygenModelExpCoinLogged S ℓ qep decT encT A :=
  hopA1_exp_core S ℓ (allTestedSessionsFresh (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (fun b => keygenDrvImplCoinLogged S ℓ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
      run₀ qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
    (fun b => kgModDrvImpl S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b))
    (fun b t ds₁ kst₁ ds₂ kst₂ hRel =>
      hopA1_step S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir decT encT (fun _ _ _ _ _ => some b)
        t ds₁ kst₁ ds₂ kst₂ hRel) A

/-! ## 3. Hop A2: Eager-to-Lazy Keygen Tape Commutation (`keygenModelExpCoinLogged =ᵈ keygenLazyModelExpCoinLogged`) -/

theorem probComp_bind_bind_swap {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let _ : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

private theorem evalDistEq_splitKeygenTape_uniform (n : Nat) :
    (splitKeygenTape n <$> ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen n) : ProbComp (List.Vector (BitVec 8)
      (cliKeygenTapeLen n)))) =ᵈ
      sampleKeygenTapeParts n := by
  have _ : DiscreteMeasurableSpace (KeygenTapeParts n) := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (evalDist_splitKeygenTape_uniform n)

theorem clampScalar_get_a2 (sk : List.Vector (BitVec 8) 32) (i : Fin 32) :
    (CryptoGames.Ratchet.clampScalar sk).get i =
      if i = 0 then sk.get 0 &&& 248#8 else if i = 31 then (sk.get 31 &&& 127#8) ||| 64#8 else sk.get i := by
  have hset : ∀ (v : List.Vector (BitVec 8) 32) (j k : Fin 32) (a : BitVec 8), (v.set j a).get k = if k =
    j then a else v.get k := by
    intro ⟨l, hl⟩ j k a
    simp only [List.Vector.set, List.Vector.get, List.get_eq_getElem]
    by_cases h : k = j
    · subst h
      simp only [↓reduceIte]
      exact List.getElem_set_self (by simp [hl])
    · simp only [h, ↓reduceIte]
      exact List.getElem_set_ne (fun heq => h (Fin.ext heq.symm)) (by simp [hl])
  unfold CryptoGames.Ratchet.clampScalar
  rw [hset]
  split_ifs with h31 h0 h0'
  · subst h31
    cases h0
  · subst h31
    rfl
  · rw [hset]
    simp [h0']
  · rw [hset]
    simp [h0']

theorem clampScalar25519_vecU8_eq_a2 (v : List.Vector (BitVec 8) 32) :
    SignalPqxdh.clampScalar25519 (CryptoVerification.E2E.vecU8 v) =
      CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v) := by
  have hlen : (vecU8 v).length = 32 := by simp [vecU8, toU8]
  unfold SignalPqxdh.clampScalar25519
  rw [show SignalPqxdh.fitBytesRef 32 (vecU8 v) = vecU8 v by simp [SignalPqxdh.fitBytesRef, hlen]]
  dsimp only
  apply List.ext_getElem
  · simp [vecU8, toU8]
  intro i h1 h2
  have hi : i < 32 := by simpa [vecU8, toU8] using h2
  have hget : ∀ (j : ℕ) (hj : j < 32), (vecU8 v)[j]'(by omega) = UInt8.ofBitVec (v.get ⟨j, hj⟩) := fun _ _ => by
    simp only [vecU8, toU8, List.getElem_map]
    rfl
  rw [show (vecU8 (clampScalar v))[i]'h2 = UInt8.ofBitVec ((clampScalar v).get ⟨i, hi⟩) by
        simp only [vecU8, toU8, List.getElem_map]
        rfl,
      clampScalar_get_a2]
  by_cases h0 : i = 0
  · subst h0
    simp only [show (⟨0, hi⟩ : Fin 32) = 0 from rfl, ↓reduceIte]
    rw [List.getElem_append_left (by simp [hlen]), List.getElem_append_left (by simp [hlen])]
    simp only [List.getElem_map, List.getElem_take, vecU8, toU8]
    rfl
  · by_cases h31 : i = 31
    · subst h31
      simp only [show (⟨31, hi⟩ : Fin 32) = 31 from rfl, show ¬((31 : Fin 32) = 0) by decide, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hlen])]
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      refine congrArg (fun b : UInt8 => b &&& 127 ||| 64) ?_
      trans (vecU8 v)[31]'(by omega)
      · congr 1
        simp [hlen]
      · exact hget 31 hi
    · have hf0 : (⟨i, hi⟩ : Fin 32) ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have hf31 : (⟨i, hi⟩ : Fin 32) ≠ 31 := fun h => h31 (congrArg Fin.val h)
      simp only [hf0, hf31, ↓reduceIte]
      rw [List.getElem_append_left (by
          simp [hlen]
          omega),
        List.getElem_append_right (by
          simp [hlen]
          omega)]
      simp only [List.getElem_take, List.getElem_drop]
      trans (vecU8 v)[i]'(by omega)
      · congr 1
        simp [hlen]
        omega
      · exact hget i hi

theorem clampScalar25519_32_vecU8 (v : List.Vector (BitVec 8) 32) :
    clampScalar25519_32 (CryptoVerification.E2E.vecU8 v) =
      CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v) := by
  unfold clampScalar25519_32
  simp only [show (CryptoVerification.E2E.vecU8 v).length =
    32 by simp [CryptoVerification.E2E.vecU8, toU8], beq_self_eq_true, ↓reduceIte]
  exact clampScalar25519_vecU8_eq_a2 v

private def word256ToVec32 (w : BitVec 256) : List.Vector (BitVec 8) 32 :=
  ⟨keyToBytes32 w, length_keyToBytes32 w⟩

private theorem bijective_bytesToKey32_vec :
    Function.Bijective (fun v : List.Vector (BitVec 8) 32 => bytesToKey32 v.toList) :=
  Function.bijective_iff_has_inverse.mpr ⟨word256ToVec32,
    fun v => Subtype.ext (CryptoVerification.E2E.keyToBytes32_bytesToKey32 v.toList v.2),
    CryptoVerification.E2E.bytesToKey32_keyToBytes32⟩

theorem evalDistEq_vecU8_32_sampleScalar32 {β : Type} (f : SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>= fun v =>
      f (CryptoVerification.E2E.vecU8 v)) =ᵈ
      (SignalPqxdh.sampleScalar32 >>= f) := by
  rw [show (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>= fun v =>
    f (CryptoVerification.E2E.vecU8 v)) =
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>= fun v =>
        f (SignalPqxdh.word256ToBytes (bytesToKey32 v.toList))) from
    congrArg (Bind.bind _) (funext fun v => by
      rw [word256ToBytes_eq_toU8_keyToBytes32]
      unfold vecU8
      rw [keyToBytes32_bytesToKey32 v.toList v.2])]
  unfold SignalPqxdh.sampleScalar32 SignalPqxdh.sampleBytes32
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  exact evalDistEq_uniformSample_bind_of_bijective bijective_bytesToKey32_vec
    (fun w => f (SignalPqxdh.word256ToBytes w))

theorem evalDistEq_clampScalar_32_sampleScalar32 {β : Type} (f : SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v))) =ᵈ
      (SignalPqxdh.sampleScalar32 >>= fun sk => f (clampScalar25519_32 sk)) := by
  rw [show (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v))) =
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>= fun v =>
        f (clampScalar25519_32 (CryptoVerification.E2E.vecU8 v))) from
    congrArg (Bind.bind _) (funext fun v => by rw [clampScalar25519_32_vecU8])]
  exact evalDistEq_vecU8_32_sampleScalar32 (fun sk => f (clampScalar25519_32 sk))

theorem evalDistEq_vecU8_64_sampleRandom64 {β : Type} (f : SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>= fun v =>
      f (CryptoVerification.E2E.vecU8 v)) =ᵈ
      (SignalPqxdh.sampleRandom64 >>= f) := by
  let split64 : List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 32 :=
    fun v => (⟨v.toList.take 32, by simp⟩, ⟨v.toList.drop 32, by simp⟩)
  have hbij : Function.Bijective split64 := Function.bijective_iff_has_inverse.mpr
    ⟨fun p => ⟨p.1.toList ++ p.2.toList, by simp⟩,
     fun v => Subtype.ext (by simp [split64, List.Vector.toList]),
     fun ⟨_, _⟩ => Prod.ext (Subtype.ext (by simp [split64, List.Vector.toList]))
       (Subtype.ext (by simp [split64, List.Vector.toList]))⟩
  have h1 : (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>= fun v =>
      f (vecU8 v)) =
      (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>=
        fun v => f (vecU8 (split64 v).1 ++ vecU8 (split64 v).2)) :=
    congrArg (Bind.bind _) (funext fun v => by
      simp only [vecU8, toU8, split64, List.Vector.toList,
        ← List.map_append, List.take_append_drop])
  rw [h1]
  have h2 := evalDistEq_uniformSample_bind_of_bijective hbij (fun p =>
    f (CryptoVerification.E2E.vecU8 p.1 ++ CryptoVerification.E2E.vecU8 p.2))
  have h3 := (evalDistEq_uniformSample_prod (α := List.Vector (BitVec 8) 32)
    (β := List.Vector (BitVec 8) 32)).bind_left
    (fun p => f (CryptoVerification.E2E.vecU8 p.1 ++ CryptoVerification.E2E.vecU8 p.2))
  simp only [bind_assoc, pure_bind] at h3
  refine h2.trans (h3.trans ?_)
  unfold SignalPqxdh.sampleRandom64
  simp only [bind_assoc, pure_bind]
  refine (evalDistEq_vecU8_32_sampleScalar32 (fun b1 => ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun v2 =>
    f (b1 ++ CryptoVerification.E2E.vecU8 v2))).trans ?_
  exact EvalDistEq.bind_right (m := ProbComp) SignalPqxdh.sampleScalar32 fun b1 =>
    evalDistEq_vecU8_32_sampleScalar32 (fun b2 => f (b1 ++ b2))

theorem evalDistEq_vecU8_64_sampleKemKeyGen {β : Type} (P : SignalPqxdh.Primitives) (f : SignalPqxdh.Bytes ×
    SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>= fun v =>
      f (P.kemKeyGen (CryptoVerification.E2E.vecU8 v))) =ᵈ
      (SignalPqxdh.sampleKemKeyGen P >>= f) := by
  unfold SignalPqxdh.sampleKemKeyGen
  simp only [bind_assoc, pure_bind]
  exact evalDistEq_vecU8_64_sampleRandom64 (fun seed => f (P.kemKeyGen seed))

private def splitWord256_4_28 (w : BitVec 256) : List.Vector (BitVec 8) 4 × List.Vector (BitVec 8) 28 :=
  (⟨(keyToBytes32 w).take 4, by simp [CryptoVerification.E2E.length_keyToBytes32]⟩,
   ⟨(keyToBytes32 w).drop 4, by simp [CryptoVerification.E2E.length_keyToBytes32]⟩)

private theorem bv256LowU32_eq_le32Val (w : BitVec 256) :
    bv256LowU32 w = CryptoVerification.SignalSession.le32Val (splitWord256_4_28 w).1.toList := by
  have htb : ∀ a b i, a < 256 →
      Nat.testBit (a + 256 * b) i = if i < 8 then Nat.testBit a i else Nat.testBit b (i - 8) := fun a b i ha => by
    split_ifs with hi
    · have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (8 - i) * b := by
        rw [show (256 : ℕ) = 2 ^ i * 2 ^ (8 - i) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
          Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have heven : (2 ^ (8 - i) * b) % 2 = 0 := by
        rw [show 2 ^ (8 - i) = 2 * 2 ^ (7 - i) by rw [show 8 - i = 1 + (7 - i) by omega, Nat.pow_add, Nat.pow_one],
          Nat.mul_assoc, Nat.mul_mod_right]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.add_mod, heven]
    · have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
        rw [show 2 ^ i = 256 * 2 ^ (i - 8) by
            rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt ha, Nat.zero_add]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hge8 : ∀ (b : BitVec 8) (k : ℕ), 8 ≤ k → b.toNat.testBit k = false := fun b k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk))
  have hlen : (keyToBytes32 w).length = 32 := CryptoVerification.E2E.length_keyToBytes32 w
  have hget : ∀ k < 4, ((keyToBytes32 w).take 4).getD k 0#8 = (keyToBytes32 w).getD k 0#8 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by
        simp [hlen]
        omega),
      List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_take]
  unfold bv256LowU32 CryptoVerification.SignalSession.le32Val splitWord256_4_28
  simp only [List.Vector.toList]
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  rw [htb _ _ _ (BitVec.isLt _)]
  split_ifs with h8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD]
  · rw [htb _ _ _ (BitVec.isLt _)]
    split_ifs with h16
    · simp [hge8 _ i (by omega), h8, show i - 8 < 32 by omega, show i < 16 by omega, show i < 24 by omega,
        BitVec.getLsbD]
    · rw [htb _ _ _ (BitVec.isLt _)]
      split_ifs with h24
      · simp [hge8 _ i (by omega), h8, hge8 _ (i - 8) (by omega), show ¬i < 16 by omega,
          show i - 16 < 32 by omega, show i < 24 by omega, show i - 8 - 8 = i - 16 by omega, BitVec.getLsbD]
      · simp [hge8 _ i (by omega), h8, hge8 _ (i - 8) (by omega), show ¬i < 16 by omega,
          hge8 _ (i - 16) (by omega), show ¬i < 24 by omega, show i - 24 < 32 by omega,
          show i - 8 - 8 - 8 = i - 24 by omega, BitVec.getLsbD]

private theorem evalDistEq_vec4_to_word256_dep {β : Type} (f : List.Vector (BitVec 8) 4 → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 4 : ProbComp (List.Vector (BitVec 8) 4)) >>= f) =ᵈ
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w => f (splitWord256_4_28 w).1) := by
  have hbij : Function.Bijective splitWord256_4_28 := Function.bijective_iff_has_inverse.mpr
    ⟨fun p => bytesToKey32 (p.1.toList ++ p.2.toList),
     fun w => by simp [splitWord256_4_28, bytesToKey32_keyToBytes32],
     fun ⟨a, b⟩ => by
       have hkb := keyToBytes32_bytesToKey32 (a.toList ++ b.toList) (by simp)
       exact Prod.ext (Subtype.ext (by simp [splitWord256_4_28, hkb]))
         (Subtype.ext (by simp [splitWord256_4_28, hkb]))⟩
  symm
  have h3 := (evalDistEq_uniformSample_prod (α := List.Vector (BitVec 8) 4)
    (β := List.Vector (BitVec 8) 28)).bind_left (fun p => f p.1)
  simp only [bind_assoc, pure_bind] at h3
  exact (evalDistEq_uniformSample_bind_of_bijective hbij (fun p => f p.1)).trans
    (h3.trans (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _))

/-! ### Lazy keygen model driver and deferred-sampling `fillBagFn` helpers -/

@[expose] noncomputable def kgLazyDrvKeygenKiM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KgModDrvM S l) := QueryImpl.mk fun q =>
  match q with
  | .testSession _ | .revealDhSecrets => return .noneResp
  | .initPrin u => do
      let st ← StateT.lift get
      if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
      let rawSk ← StateT.lift (liftM SignalPqxdh.sampleScalar32)
      let ikSk := clampScalar25519_32 rawSk
      let ikPk := P.x25519Base ikSk
      let r256 ← StateT.lift (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
      let regId := bv256LowU32 r256
      let entry : SignalPqxdh.PrincipalEntry :=
        { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk,
          corrupted := false }
      StateT.lift (set { st with principals := (u.val, entry) :: st.principals })
      modify fun ds =>
        { kgModDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
          prinRegIds := (u, regId) :: ds.prinRegIds }
      return .initPrinResp ikPk ikPk
  | .genSPK u j => do
      let st ← StateT.lift get
      if st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return .noneResp
      let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
      let rawSpkSk ← StateT.lift (liftM SignalPqxdh.sampleScalar32)
      let spkSk := clampScalar25519_32 rawSpkSk
      let spkPk := P.x25519Base spkSk
      let rSpk ← StateT.lift (liftM SignalPqxdh.sampleRandom64)
      let spkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) rSpk
      let (pqspkPk, pqspkSk) ← StateT.lift (liftM (SignalPqxdh.sampleKemKeyGen P))
      let rLr ← StateT.lift (liftM SignalPqxdh.sampleRandom64)
      let pqspkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqspkPk) rLr
      let bEntry : SignalPqxdh.SpkBundleEntry :=
        { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
      StateT.lift (set { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
      let bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := 1, spkB := spkPk, spkSig := spkSig,
          opkB? := none, pqspkId := 1, pqspkB := pqspkPk, pqspkSig := pqspkSig }
      let r := SignalPqxdh.KeyIndResponse.bundleResp bnd
      modify (fun ds => kgModDrvMirror ds (.genSPK u j) r)
      return r
  | .genOPK u j o => do
      let st ← StateT.lift get
      if st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return .noneResp
      if !st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
      let rawOpkSk ← StateT.lift (liftM SignalPqxdh.sampleScalar32)
      let opkSk := clampScalar25519_32 rawOpkSk
      let opkPk := P.x25519Base opkSk
      let oEntry : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      StateT.lift (set { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
      let r := SignalPqxdh.KeyIndResponse.pkResp opkPk
      modify (fun ds => kgModDrvMirror ds (.genOPK u j o) r)
      return r
  | .initiateOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isNone || !CryptoVerification.E2E.bhDrvInitiateIkOk P ds.toModelDriverBase bnd then
        return .noneResp
      let r ← kgModInitiateM S P (.sendOPK u i) u bnd
      modify (fun ds => kgModDrvMirror ds (.initiateOPK u i bnd) r)
      return r
  | .initiateNoOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isSome || !CryptoVerification.E2E.bhDrvInitiateIkOk P ds.toModelDriverBase bnd then
        return .noneResp
      let r ← kgModInitiateM S P (.sendNoOPK u i) u bnd
      modify (fun ds => kgModDrvMirror ds (.initiateNoOPK u i bnd) r)
      return r
  | .acceptOPK k j o hdr => do
      let ds ← get
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds.toModelDriverBase hdr ||
          CryptoVerification.E2E.keygenOpkRespPromoted ds.instMeta k j o then
        return .noneResp
      let r ← kgModAcceptOpkM S P k j o hdr
      modify (fun ds => kgModDrvMirror ds (.acceptOPK k j o hdr) r)
      return r
  | .acceptNoOPK k j rIdx hdr => do
      let ds ← get
      if !CryptoVerification.E2E.bhDrvAcceptIkOk ds.toModelDriverBase hdr then return .noneResp
      let r ← kgModAcceptNoOpkM S P k j rIdx hdr
      modify (fun ds => kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) r)
      return r
  | .roQuery secrets => do
      let st ← StateT.lift get
      let (dk, roCache') ←
        StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
      StateT.lift (set { st with roCache := roCache' })
      return .drKeyResp dk
  | .corruptIK u => do
      let ds ← get
      if CryptoVerification.E2E.bhNoOpkRespPromoted ds.instMeta u then return .noneResp
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)))
      modify (fun ds => kgModDrvMirror ds (.corruptIK u) r)
      return r
  | q => do
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q))
      modify (fun ds => kgModDrvMirror ds q r)
      return r

@[expose] noncomputable def kgLazyDrvImpl (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KgModDrvM S l) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KgModDrvM S l) +
    kgLazyDrvKeygenKiM S l P +
    kgModDrvCtl S l X W P mode +
    kgModDrvSM S l X W qep decT encT

@[expose] noncomputable def keygenLazyModelExpCoinLogged {Pt : Type} (S : SignalPqxdh.Setup)
    (ℓ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT (fun _ _ _ _ _ => some b))
          A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
    if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || kgModDriverSomeInstanceWon ds b)


private abbrev KgSpkCoins : Type :=
  List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64

private def sampleKgSpkCoins : ProbComp KgSpkCoins := do
  let spkSkRaw ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
  let rSpk ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let lrSeed ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let rLr ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  return (spkSkRaw, rSpk, lrSeed, rLr)

private def defaultKgSpkCoins : KgSpkCoins :=
  (List.Vector.replicate 32 0#8, List.Vector.replicate 64 0#8, List.Vector.replicate 64 0#8,
    List.Vector.replicate 64 0#8)

private theorem evalDistEq_sampleKgSpkCoins_lazy {β : Type} (P : SignalPqxdh.Primitives)
    (f : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes × SignalPqxdh.Bytes →
      SignalPqxdh.Bytes → ProbComp β) :
    (sampleKgSpkCoins >>= fun c => f (vecU8 (clampScalar c.1))
      (vecU8 c.2.1) (P.kemKeyGen (vecU8 c.2.2.1))
      (vecU8 c.2.2.2)) =ᵈ
    (SignalPqxdh.sampleScalar32 >>= fun rawSpkSk =>
      SignalPqxdh.sampleRandom64 >>= fun rSpk =>
      SignalPqxdh.sampleKemKeyGen P >>= fun pqPair =>
      SignalPqxdh.sampleRandom64 >>= fun rLr =>
      f (clampScalar25519_32 rawSpkSk) rSpk pqPair rLr) := by
  unfold sampleKgSpkCoins
  simp only [bind_assoc, pure_bind]
  refine (evalDistEq_clampScalar_32_sampleScalar32 (fun spkSk =>
    ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun rSpk =>
    ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun lrSeed =>
    ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun rLr =>
    f spkSk (vecU8 rSpk) (P.kemKeyGen (vecU8 lrSeed)) (vecU8 rLr))).trans
      (EvalDistEq.bind_right _ fun rawSpkSk => ?_)
  refine (evalDistEq_vecU8_64_sampleRandom64 (fun rSpk =>
    ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun lrSeed =>
    ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun rLr =>
    f (clampScalar25519_32 rawSpkSk) rSpk (P.kemKeyGen (vecU8 lrSeed)) (vecU8 rLr))).trans
      (EvalDistEq.bind_right _ fun rSpk => ?_)
  refine (evalDistEq_vecU8_64_sampleKemKeyGen P (fun pqPair =>
    ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun rLr =>
    f (clampScalar25519_32 rawSpkSk) rSpk pqPair (vecU8 rLr))).trans
      (EvalDistEq.bind_right _ fun pqPair => ?_)
  exact evalDistEq_vecU8_64_sampleRandom64 _

private def fillBagFn {α β : Type} [DecidableEq α] (samp : ProbComp β) (dflt : α → β) : List α → ProbComp (α → β)
  | [] => pure dflt
  | a :: as => do
      let b ← samp
      let f ← fillBagFn samp dflt as
      return fun x => if x = a then b else f x

private theorem fillBagFn_extract {α β γ : Type} [DecidableEq α] (samp : ProbComp β) (dflt : α → β) :
    ∀ (l : List α) (a : α), a ∈ l → l.Nodup → ∀ (k : (α → β) → ProbComp γ),
      (fillBagFn samp dflt l >>= k) =ᵈ (samp >>= fun b => fillBagFn samp dflt (l.erase a) >>= fun f =>
        k (fun x => if x = a then b else f x))
  | [], _, ha, _, _ => nomatch ha
  | x :: tl, a, ha, hnd, k => by
      simp only [List.nodup_cons] at hnd
      by_cases hax : x = a
      · subst hax
        simp only [fillBagFn, List.erase_cons_head, bind_assoc, pure_bind]
        exact EvalDistEq.rfl
      · have hmem : a ∈ tl := (List.mem_cons.mp ha).resolve_left (Ne.symm hax)
        simp only [List.erase_cons, beq_false_of_ne hax, Bool.false_eq_true, ↓reduceIte, fillBagFn, bind_assoc,
          pure_bind]
        refine (EvalDistEq.bind_right samp fun bx =>
          fillBagFn_extract samp dflt tl a hmem hnd.2 (fun f => k (fun y => if y = x then bx else f y))).trans ?_
        refine (probComp_bind_bind_swap samp samp _).trans ?_
        refine EvalDistEq.bind_right samp fun ba => EvalDistEq.bind_right samp fun bx =>
          EvalDistEq.bind_right _ fun f => ?_
        rw [show (fun y => if y = x then bx else if y = a then ba else f y) =
          (fun y => if y = a then ba else if y = x then bx else f y) by
            funext y
            split_ifs with h1 h2
            · subst h1
              subst h2
              exact absurd rfl hax
            all_goals rfl]

private theorem fillBagFn_append {α β γ : Type} [DecidableEq α] (samp : ProbComp β) (dflt : α → β) :
    ∀ (l₁ l₂ : List α) (k : (α → β) → ProbComp γ),
      (fillBagFn samp dflt (l₁ ++ l₂) >>= k) =ᵈ
        (fillBagFn samp dflt l₁ >>= fun f₁ => fillBagFn samp dflt l₂ >>= fun f₂ => k (fun x =>
          if x ∈ l₁ then f₁ x else f₂ x))
  | [], _, _ => by
      simp only [List.nil_append, fillBagFn, pure_bind, List.not_mem_nil, ↓reduceIte]
      exact EvalDistEq.rfl
  | a :: tl, l₂, k => by
      simp only [List.cons_append, fillBagFn, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right samp fun b => (fillBagFn_append samp dflt tl l₂ _).trans ?_
      refine EvalDistEq.bind_right _ fun f₁ => EvalDistEq.bind_right _ fun f₂ => ?_
      rw [show (fun x => if x = a then b else if x ∈ tl then f₁ x else f₂ x) =
        (fun x => if x ∈ a :: tl then (if x = a then b else f₁ x) else f₂ x) by
          funext x
          by_cases hxa : x = a
          · subst hxa
            simp
          · simp [hxa]]

private theorem evalDistEq_listVector_fillBagFn_map {ι α β : Type} [DecidableEq ι] [SampleableType α] :
    ∀ (n : ℕ) (inj : Fin n → ι), Function.Injective inj → ∀ (dflt : ι → α) (k : (Fin n → α) → ProbComp β),
      (($ᵗ List.Vector α n : ProbComp (List.Vector α n)) >>= fun v => k (fun o => v.get o)) =ᵈ
        (fillBagFn ($ᵗ α : ProbComp α) dflt ((List.finRange n).map inj) >>= fun f => k (fun o => f (inj o)))
  | 0, inj, _, dflt, k => by
      simp only [List.finRange_zero, List.map_nil, fillBagFn, pure_bind]
      rw [show (($ᵗ List.Vector α 0 : ProbComp _) >>= fun v => k (fun o => v.get o)) =
        (($ᵗ List.Vector α 0 : ProbComp _) >>= fun _ => k (fun o => dflt (inj o))) from
        congrArg (Bind.bind _) (funext fun _ => congrArg k (funext fun o => Fin.elim0 o))]
      exact OracleComp.EvalDistEq.bind_const _ _
  | n + 1, inj, hinj, dflt, k => by
      let splitV : List.Vector α (n + 1) → α × List.Vector α n := fun v => (v.head, v.tail)
      let joinV : α × List.Vector α n → List.Vector α (n + 1) := fun p => List.Vector.cons p.1 p.2
      have hbij : Function.Bijective splitV := Function.bijective_iff_has_inverse.mpr
        ⟨joinV, List.Vector.cons_head_tail,
          fun ⟨a, v⟩ => Prod.ext (List.Vector.head_cons a v) (List.Vector.tail_cons a v)⟩
      have hsucc : (($ᵗ List.Vector α (n + 1) : ProbComp _) >>= fun v => k (fun o => v.get o)) =ᵈ
          (($ᵗ α : ProbComp α) >>= fun a => ($ᵗ List.Vector α n : ProbComp _) >>= fun v =>
            k (Fin.cases a (fun i => v.get i))) := by
        rw [show (($ᵗ List.Vector α (n + 1) : ProbComp _) >>= fun v => k (fun o => v.get o)) =
          (($ᵗ List.Vector α (n + 1) : ProbComp _) >>= fun v => k (fun o => (joinV (splitV v)).get o)) from
          congrArg (Bind.bind _) (funext fun v => by
            dsimp only [joinV, splitV]
            rw [List.Vector.cons_head_tail])]
        have h3 := (evalDistEq_uniformSample_prod (α := α) (β := List.Vector α n)).bind_left
          (fun p => k (fun o => (joinV p).get o))
        simp only [bind_assoc, pure_bind] at h3
        refine (evalDistEq_uniformSample_bind_of_bijective hbij _).trans (h3.trans ?_)
        refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun v => ?_
        rw [show (fun o => (joinV (a, v)).get o) = Fin.cases a (fun i => v.get i) by
          funext o
          refine Fin.cases rfl (fun i => by simp [joinV]) o]
      refine hsucc.trans ?_
      simp only [List.finRange_succ, List.map_cons, List.map_map, fillBagFn, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right ($ᵗ α) fun a => ?_
      refine (evalDistEq_listVector_fillBagFn_map n (inj ∘ Fin.succ) (hinj.comp (Fin.succ_injective n))
        dflt (fun f => k (Fin.cases a f))).trans (EvalDistEq.bind_right _ fun g => ?_)
      dsimp only [Function.comp_apply]
      rw [show (fun i => Fin.cases a (fun i => g (inj i.succ)) i) =
        (fun o => if inj o = inj 0 then a else g (inj o)) by
        funext o
        refine Fin.cases (by simp) (fun i => by simp [hinj.eq_iff, Fin.succ_ne_zero]) o]

private theorem sampleKeygenTapeParts_reorder (n : Nat) {β : Type}
    (f : KeygenTapeParts n → ProbComp β) :
    (sampleKeygenTapeParts n >>= f) =ᵈ
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun wSk =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r256 =>
        ($ᵗ List.Vector (BitVec 8) 192 : ProbComp (List.Vector (BitVec 8) 192)) >>= fun lrPad =>
        ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n : ProbComp (List.Vector (List.Vector (BitVec 8) 320) n)) >>=
          fun otKyberTails =>
        sampleKgSpkCoins >>= fun c =>
        ($ᵗ List.Vector (List.Vector (BitVec 8) 32) n : ProbComp (List.Vector (List.Vector (BitVec 8) 32) n)) >>=
          fun opkSkRaws =>
        f ⟨word256ToVec32 wSk, (splitWord256_4_28 r256).1, c.1, c.2.1, c.2.2.1, lrPad, c.2.2.2,
          opkSkRaws, otKyberTails⟩) := by
  unfold sampleKeygenTapeParts sampleKgSpkCoins
  simp only [bind_assoc, pure_bind]
  have hid : ∀ (F : List.Vector (BitVec 8) 32 → ProbComp β),
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= F) =ᵈ
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun wSk => F (word256ToVec32 wSk)) := fun F => by
    rw [show (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= F) =
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>=
        fun v => F (word256ToVec32 (bytesToKey32 v.toList))) from
      congrArg (Bind.bind _) (funext fun v =>
        congrArg F (Subtype.ext (keyToBytes32_bytesToKey32 v.toList v.2)).symm)]
    exact evalDistEq_uniformSample_bind_of_bijective bijective_bytesToKey32_vec (fun wSk => F (word256ToVec32 wSk))
  refine (hid _).trans (EvalDistEq.bind_right _ fun wSk =>
    (evalDistEq_vec4_to_word256_dep _).trans (EvalDistEq.bind_right _ fun r256 => ?_))
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) 192) _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ =>
    probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) 192) _).trans ?_
  refine (probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) 192) _).trans
    (EvalDistEq.bind_right _ fun lrPad => ?_)
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      probComp_bind_bind_swap _ ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n) _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ =>
      probComp_bind_bind_swap _ ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n) _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    probComp_bind_bind_swap _ ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n) _).trans ?_
  refine (EvalDistEq.bind_right _ fun _ =>
    probComp_bind_bind_swap _ ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n) _).trans ?_
  exact probComp_bind_bind_swap _ ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n) _

private def patchParts {S : SignalPqxdh.Setup} (u : Fin S.N_id) (pSpk : List (Fin S.N_id))
    (pOpk : List (Fin S.N_id × Fin S.N_opk)) (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32)
    (parts : KeygenTapeParts S.N_opk) : KeygenTapeParts S.N_opk :=
  let c := fSpk u
  { parts with
    spkSkRaw := if u ∈ pSpk then c.1 else parts.spkSkRaw
    rSpk := if u ∈ pSpk then c.2.1 else parts.rSpk
    lrSeed := if u ∈ pSpk then c.2.2.1 else parts.lrSeed
    rLr := if u ∈ pSpk then c.2.2.2 else parts.rLr
    opkSkRaws := List.Vector.ofFn fun o => if (u, o) ∈ pOpk then fOpk (u, o) else parts.opkSkRaws.get o }

private def patchDs {S : SignalPqxdh.Setup} {l : Nat} (ds : KgModDriverState S l)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk)) (pSpk : List (Fin S.N_id))
    (pOpk : List (Fin S.N_id × Fin S.N_opk)) (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) : KgModDriverState S l :=
  { ds with prinTapes := tapes.map fun (u, p) => (u, patchParts u pSpk pOpk fSpk fOpk p) }

private def withBags {S : SignalPqxdh.Setup} {β : Type}
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (k : (Fin S.N_id → KgSpkCoins) → (Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) → ProbComp β) :
    ProbComp β :=
  fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
    fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>=
      fun fOpk => k fSpk fOpk

private def setPartsSpk {n : Nat} (p : KeygenTapeParts n) (c : KgSpkCoins) : KeygenTapeParts n :=
  { p with
    spkSkRaw := c.1
    rSpk := c.2.1
    lrSeed := c.2.2.1
    rLr := c.2.2.2 }

private def setPartsOpk {n : Nat} (p : KeygenTapeParts n) (o : Fin n)
    (v : List.Vector (BitVec 8) 32) : KeygenTapeParts n :=
  { p with opkSkRaws := List.Vector.ofFn fun o' => if o' = o then v else p.opkSkRaws.get o' }

private theorem list_find?_map_fst_key {α β γ : Type} [BEq α] (l : List (α × β)) (g : α → β → γ) (k : α) :
    (l.map fun x => (x.1, g x.1 x.2)).find? (fun x => x.1 == k) =
      (l.find? (fun x => x.1 == k)).map fun x => (x.1, g x.1 x.2) := by
  induction l with
  | nil => rfl
  | cons hd _ ih =>
      simp only [List.map_cons, List.find?_cons]
      cases hd.1 == k
      · exact ih
      · rfl

private theorem patchDs_find?_prinTapes {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (fSpk : Fin S.N_id → KgSpkCoins) (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32)
    (u : Fin S.N_id) :
    (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes.find? (fun x => x.1 == u) =
      (tapes.find? (fun x => x.1 == u)).map fun (u', p) => (u', patchParts u' pSpk pOpk fSpk fOpk p) :=
  list_find?_map_fst_key tapes (fun u' p => patchParts u' pSpk pOpk fSpk fOpk p) u

private theorem patchParts_erase_spk {S : SignalPqxdh.Setup} (u' u : Fin S.N_id)
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)) (hu : u ∈ pSpk) (hnd : pSpk.Nodup)
    (c : KgSpkCoins) (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) (p : KeygenTapeParts S.N_opk) :
    patchParts u' (pSpk.erase u) pOpk fSpk fOpk (if u' == u then setPartsSpk p c else p) =
      patchParts u' pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk p := by
  by_cases h : u' = u
  · subst h
    simp [patchParts, setPartsSpk, hu, hnd.not_mem_erase]
  · simp [patchParts, h, beq_false_of_ne h, List.mem_erase_of_ne h]

private theorem patchParts_erase_opk {S : SignalPqxdh.Setup} (u' u : Fin S.N_id) (o : Fin S.N_opk)
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)) (huo : (u, o) ∈ pOpk) (hnd : pOpk.Nodup)
    (v : List.Vector (BitVec 8) 32) (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) (p : KeygenTapeParts S.N_opk) :
    patchParts u' pSpk (pOpk.erase (u, o)) fSpk fOpk (if u' == u then setPartsOpk p o v else p) =
      patchParts u' pSpk pOpk fSpk (fun x => if x = (u, o) then v else fOpk x) p := by
  by_cases h : u' = u
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte, patchParts, setPartsOpk]
    congr 1
    apply List.Vector.ext
    intro o'
    simp only [List.Vector.get_ofFn]
    by_cases ho : o' = o
    · subst ho
      simp [huo, hnd.not_mem_erase]
    · have hne : (u', o') ≠ (u', o) := fun heq => ho (Prod.mk.inj heq).2
      simp [ho, List.mem_erase_of_ne hne]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, patchParts]
    congr 1
    apply List.Vector.ext
    intro o'
    simp only [List.Vector.get_ofFn]
    have hne : (u', o') ≠ (u, o) := fun heq => h (Prod.mk.inj heq).1
    simp [hne, List.mem_erase_of_ne hne]

private structure KgHopA2Inv (S : SignalPqxdh.Setup) {l : Nat} (ds : KgModDriverState S l)
    (kst : SignalPqxdh.KeyIndState S) (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)) : Prop where
  ptEmpty : ds.prinTapes = []
  ndSpk : pSpk.Nodup
  ndOpk : pOpk.Nodup
  tapeIff : ∀ u : Fin S.N_id,
    (tapes.find? (fun x => x.1 == u)).isSome ↔ kst.principals.any (fun (idx, _) => idx == u.val) = true
  spkIff : ∀ u : Fin S.N_id, u ∈ pSpk ↔
    kst.principals.any (fun (idx, _) => idx == u.val) = true ∧
      ∀ j : Fin S.N_recv, kst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false
  opkIff : ∀ (u : Fin S.N_id) (o : Fin S.N_opk), (u, o) ∈ pOpk ↔
    kst.principals.any (fun (idx, _) => idx == u.val) = true ∧
      ∀ j : Fin S.N_recv, kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false
  spkPrin : ∀ (u : Fin S.N_id) (j : Fin S.N_recv),
    kst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true →
    kst.principals.any (fun (idx, _) => idx == u.val) = true
  opkPrin : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk),
    kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true →
    kst.principals.any (fun (idx, _) => idx == u.val) = true

private theorem kgHopA2Inv_of_same_keys {S : SignalPqxdh.Setup} {l : Nat}
    {ds ds' : KgModDriverState S l} {kst kst' : SignalPqxdh.KeyIndState S}
    {tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {pSpk : List (Fin S.N_id)} {pOpk : List (Fin S.N_id × Fin S.N_opk)}
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk) (hpt : ds'.prinTapes = [])
    (hp : kst'.principals.map Prod.fst = kst.principals.map Prod.fst)
    (hs : kst'.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst)
    (ho : kst'.opkEntries.map Prod.fst = kst.opkEntries.map Prod.fst) :
    KgHopA2Inv S ds' kst' tapes pSpk pOpk := by
  have hany : ∀ {α β : Type} [BEq α] (l₁ l₂ : List (α × β)) (k : α), l₁.map Prod.fst = l₂.map Prod.fst →
      l₁.any (fun (x, _) => x == k) = l₂.any (fun (x, _) => x == k) := by
    intro α β _ l₁ l₂ k hmap
    have hall : ∀ l : List (α × β), l.any (fun (x, _) => x == k) = (l.map Prod.fst).any (fun x => x == k) := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.any_cons, List.map_cons, ih]
    rw [hall l₁, hall l₂, hmap]
  refine ⟨hpt, hInv.ndSpk, hInv.ndOpk,
    fun u => by
      rw [hany _ _ u.val hp]
      exact hInv.tapeIff u,
    fun u => by
      rw [hany _ _ u.val hp]
      simp_rw [hany _ _ _ hs]
      exact hInv.spkIff u,
    fun u o => by
      rw [hany _ _ u.val hp]
      simp_rw [hany _ _ _ ho]
      exact hInv.opkIff u o,
    fun u j h => by
      rw [hany _ _ u.val hp]
      rw [hany _ _ _ hs] at h
      exact hInv.spkPrin u j h,
    fun u j o h => by
      rw [hany _ _ u.val hp]
      rw [hany _ _ _ ho] at h
      exact hInv.opkPrin u j o h⟩

private theorem kgModDrvMirror_with_prinTapes {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    kgModDrvMirror { ds with prinTapes := pt } q r = { kgModDrvMirror ds q r with prinTapes := pt } := by
  cases q
  all_goals cases r
  all_goals rfl

private theorem kgModDrvMirror_prinTapes {S : SignalPqxdh.Setup} {l : Nat} (ds : KgModDriverState S l)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    (kgModDrvMirror ds q r).prinTapes = ds.prinTapes := by
  cases q
  all_goals cases r
  all_goals rfl

private theorem list_map_fst_eq {α β : Type} (l : List (α × β)) (g : α × β → α × β) (hg : ∀ x, (g x).1 = x.1) :
    (l.map g).map Prod.fst = l.map Prod.fst := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => hg x

private theorem hopA2_commute_prob_step {S : SignalPqxdh.Setup} {α β : Type}
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)) (mx : ProbComp α)
    (lhs : (Fin S.N_id → KgSpkCoins) → (Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) → α → ProbComp β)
    (rhs : α → ProbComp β)
    (hstep : ∀ a, withBags pSpk pOpk (fun fSpk fOpk => lhs fSpk fOpk a) =ᵈ rhs a) :
    withBags pSpk pOpk (fun fSpk fOpk => mx >>= fun a => lhs fSpk fOpk a) =ᵈ (mx >>= rhs) :=
  (EvalDistEq.bind_right _ fun fSpk => probComp_bind_bind_swap _ mx (fun fOpk a => lhs fSpk fOpk a)).trans
    ((probComp_bind_bind_swap _ mx _).trans (EvalDistEq.bind_right mx hstep))

private def PtRel {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (m₁ m₂ : KgModDrvM S ℓ α) : Prop :=
  ((m₁.run { ds with prinTapes := pt }).run kst).run =
    (fun y => (((y.1.1.1, { y.1.1.2 with prinTapes := pt }), y.1.2), y.2)) <$> ((m₂.run ds).run kst).run ∧
  ∀ y ∈ support ((m₂.run ds).run kst).run,
    y.1.1.2.prinTapes = ds.prinTapes ∧
    y.1.2.principals.map Prod.fst = kst.principals.map Prod.fst ∧
    y.1.2.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst ∧
    y.1.2.opkEntries.map Prod.fst = kst.opkEntries.map Prod.fst

private theorem ptRel_ite {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {c : Prop} [Decidable c] {a₁ b₁ a₂ b₂ : KgModDrvM S ℓ α}
    (ht : PtRel ds kst pt a₁ a₂) (he : PtRel ds kst pt b₁ b₂) :
    PtRel ds kst pt (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact ht
  · simp only [hc, ↓reduceIte]
    exact he

private theorem ptRel_pure {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)} (a : α) :
    PtRel ds kst pt (pure a) (pure a) :=
  ⟨by simp [StateT.run_pure],
   fun y hy => by
     simp only [StateT.run_pure] at hy
     have := eq_of_mem_support_pure hy
     subst this
     exact ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem ptRel_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α γ : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {m₁ m₂ : KgModDrvM S ℓ α} {f₁ f₂ : α → KgModDrvM S ℓ γ}
    (hm : PtRel ds kst pt m₁ m₂)
    (hf : ∀ y ∈ support ((m₂.run ds).run kst).run, PtRel y.1.1.2 y.1.2 pt (f₁ y.1.1.1) (f₂ y.1.1.1)) :
    PtRel ds kst pt (m₁ >>= f₁) (m₂ >>= f₂) := by
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [st2_run_bind, hm.1, bind_map_left, map_bind]
    refine OracleComp.bind_congr_of_forall_mem_support ((m₂.run ds).run kst).run fun y hy => ?_
    simp only [(hf y hy).1, Functor.map_map]
  · simp only [st2_run_bind] at hz
    obtain ⟨y, hy, hz'⟩ := support_bind_exists hz
    rw [support_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    obtain ⟨h1, h2, h3, h4⟩ := hm.2 y hy
    obtain ⟨k1, k2, k3, k4⟩ := (hf y hy).2 w hw
    exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4⟩

private theorem ptRel_get_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {f₁ f₂ : KgModDriverState S ℓ → KgModDrvM S ℓ α}
    (hf : PtRel ds kst pt (f₁ { ds with prinTapes := pt }) (f₂ ds)) :
    PtRel ds kst pt (get >>= f₁) (get >>= f₂) :=
  ⟨by
      simp only [st2_run_get_bind]
      exact hf.1,
   fun y hy => by
     simp only [st2_run_get_bind] at hy
     exact hf.2 y hy⟩

private theorem ptRel_lift_get_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {f₁ f₂ : SignalPqxdh.KeyIndState S → KgModDrvM S ℓ α}
    (hf : PtRel ds kst pt (f₁ kst) (f₂ kst)) :
    PtRel ds kst pt (StateT.lift get >>= f₁) (StateT.lift get >>= f₂) :=
  ⟨by
      simp only [st2_run_lift_get_bind]
      exact hf.1,
   fun y hy => by
     simp only [st2_run_lift_get_bind] at hy
     exact hf.2 y hy⟩

private theorem ptRel_lift_prob_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α γ : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    (p : ProbComp α) {f₁ f₂ : α → KgModDrvM S ℓ γ}
    (hf : ∀ a, PtRel ds kst pt (f₁ a) (f₂ a)) :
    PtRel ds kst pt (StateT.lift (liftM p) >>= f₁) (StateT.lift (liftM p) >>= f₂) :=
  ⟨by
      simp only [st2_run_lift_prob_bind, map_bind]
      exact congrArg (p >>= ·) (funext fun a => (hf a).1),
   fun y hy => by
     simp only [st2_run_lift_prob_bind] at hy
     obtain ⟨a, _, ha⟩ := support_bind_exists hy
     exact (hf a).2 y ha⟩

private theorem ptRel_lift_pure_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α γ : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)} (a : α) {f₁ f₂ : α → KgModDrvM S ℓ γ}
    (hf : PtRel ds kst pt (f₁ a) (f₂ a)) :
    PtRel ds kst pt (StateT.lift (liftM (pure a : ProbComp α)) >>= f₁)
      (StateT.lift (liftM (pure a : ProbComp α)) >>= f₂) :=
  ⟨by
      simp only [st2_run_lift_prob_bind, pure_bind]
      exact hf.1,
   fun y hy => by
     simp only [st2_run_lift_prob_bind, pure_bind] at hy
     exact hf.2 y hy⟩

private theorem ptRel_lift_set_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst kst' : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    (hp : kst'.principals.map Prod.fst = kst.principals.map Prod.fst)
    (hs : kst'.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst)
    (ho : kst'.opkEntries.map Prod.fst = kst.opkEntries.map Prod.fst)
    {m₁ m₂ : KgModDrvM S ℓ α} (hm : PtRel ds kst' pt m₁ m₂) :
    PtRel ds kst pt (StateT.lift (set kst') >>= fun _ => m₁) (StateT.lift (set kst') >>= fun _ => m₂) :=
  ⟨by
      simp only [st2_run_lift_set_bind]
      exact hm.1,
   fun y hy => by
     simp only [st2_run_lift_set_bind] at hy
     obtain ⟨h1, h2, h3, h4⟩ := hm.2 y hy
     exact ⟨h1, h2.trans hp, h3.trans hs, h4.trans ho⟩⟩

private theorem ptRel_set_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds ds₁' ds₂' : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    (h1 : ds₁' = { ds₂' with prinTapes := pt }) (h2 : ds₂'.prinTapes = ds.prinTapes)
    {m₁ m₂ : KgModDrvM S ℓ α} (hm : PtRel ds₂' kst pt m₁ m₂) :
    PtRel ds kst pt (set ds₁' >>= fun _ => m₁) (set ds₂' >>= fun _ => m₂) :=
  ⟨by
      simp only [st2_run_set_bind, h1]
      exact hm.1,
   fun y hy => by
     simp only [st2_run_set_bind] at hy
     obtain ⟨k1, k2, k3, k4⟩ := hm.2 y hy
     exact ⟨k1.trans h2, k2, k3, k4⟩⟩

private theorem ptRel_modify_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    (u : KgModDriverState S ℓ → KgModDriverState S ℓ)
    (hu_comm : u { ds with prinTapes := pt } = { u ds with prinTapes := pt })
    (hu_pt : (u ds).prinTapes = ds.prinTapes)
    {m₁ m₂ : KgModDrvM S ℓ α} (hm : PtRel (u ds) kst pt m₁ m₂) :
    PtRel ds kst pt (modify u >>= fun _ => m₁) (modify u >>= fun _ => m₂) :=
  ⟨by
      simp only [st2_run_modify_bind, hu_comm]
      exact hm.1,
   fun y hy => by
     simp only [st2_run_modify_bind] at hy
     obtain ⟨k1, k2, k3, k4⟩ := hm.2 y hy
     exact ⟨k1.trans hu_pt, k2, k3, k4⟩⟩

private theorem ptRel_lift_ki {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    (m : StateT (SignalPqxdh.KeyIndState S) ProbComp α)
    (hm : ∀ z ∈ support (m.run kst),
      z.2.principals.map Prod.fst = kst.principals.map Prod.fst ∧
      z.2.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst ∧
      z.2.opkEntries.map Prod.fst = kst.opkEntries.map Prod.fst) :
    PtRel ds kst pt (StateT.lift (liftStateT m)) (StateT.lift (liftStateT m)) := by
  have hrun : ∀ s : KgModDriverState S ℓ,
      (((StateT.lift (liftStateT m) : KgModDrvM S ℓ α).run s).run kst).run =
        (fun z => (((z.1, s), z.2), [])) <$> m.run kst := fun s => by
    have h := st2_run_lift_liftStateT_bind (σ := KgModDriverState S ℓ) m pure s kst
    simpa only [bind_pure, StateT.run_pure, kgWriterT_run_pure, map_eq_bind_pure_comp, Function.comp_def] using h
  refine ⟨by rw [hrun, hrun, Functor.map_map], fun y hy => by
    rw [hrun, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨rfl, hm z hz⟩⟩

private theorem ptRel_recordKeyIndResp {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (entry : SignalPqxdh.KeyIndRespEntry S)
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)} :
    PtRel ds kst pt (StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P entry)))
      (StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P entry))) :=
  ptRel_lift_ki _ fun z hz => by
    unfold SignalPqxdh.recordKeyIndResp at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hf : kst.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s entry) with
    | some _ =>
        rw [hf] at hz
        dsimp only at hz
        rw [StateT.run_set] at hz
        have := eq_of_mem_support_pure hz
        subst this
        exact ⟨rfl, rfl, rfl⟩
    | none =>
        rw [hf] at hz
        dsimp only at hz
        change z ∈ support ((StateT.lift SignalPqxdh.sampleDRKey96 >>= _).run kst) at hz
        rw [stateT_run_lift_bind_kg] at hz
        obtain ⟨_, _, hz'⟩ := support_bind_exists hz
        rw [StateT.run_set] at hz'
        have := eq_of_mem_support_pure hz'
        subst this
        exact ⟨rfl, rfl, rfl⟩

private theorem ptRel_det_ki_mirror {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds : KgModDriverState S ℓ} {kst st' : SignalPqxdh.KeyIndState S}
    {pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    (P : SignalPqxdh.Primitives) (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse)
    (hki : ((SignalPqxdh.pqxdhKeyIndImpl false S P q).run kst) = pure (r, st'))
    (hp' : st'.principals.map Prod.fst = kst.principals.map Prod.fst)
    (hs' : st'.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst)
    (ho' : st'.opkEntries.map Prod.fst = kst.opkEntries.map Prod.fst) :
    PtRel ds kst pt
      (StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q)) >>= fun r0 =>
        modify (fun ds => kgModDrvMirror ds q r0) >>= fun _ => pure r0)
      (StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q)) >>= fun r0 =>
        modify (fun ds => kgModDrvMirror ds q r0) >>= fun _ => pure r0) :=
  ptRel_bind (ptRel_lift_ki _ fun z hz => by
      rw [hki] at hz
      have := eq_of_mem_support_pure hz
      subst this
      exact ⟨hp', hs', ho'⟩)
    fun y _ => ptRel_modify_bind (fun d => kgModDrvMirror d q y.1.1.1)
      (kgModDrvMirror_with_prinTapes _ _ _ _) (kgModDrvMirror_prinTapes _ _ _) (ptRel_pure _)

private theorem hopA2Step_of_ptRel {S : SignalPqxdh.Setup} {ℓ : ℕ} {α β : Type}
    {tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {pSpk : List (Fin S.N_id)} {pOpk : List (Fin S.N_id × Fin S.N_opk)}
    {ds : KgModDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S}
    {m : KgModDrvM S ℓ α} (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (hpt : ∀ pt, PtRel ds kst pt m m)
    (cont₁ cont₂ : (((α × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ a ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
      withBags pSpk pOpk (fun fSpk fOpk => cont₁ (((a, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
      cont₂ (((a, ds'), kst'), w)) :
    withBags pSpk pOpk (fun fSpk fOpk =>
      ((m.run (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
    (((m.run ds).run kst).run >>= cont₂) := by
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => by
      dsimp only [patchDs]
      rw [(hpt _).1, bind_map_left]) ?_
  refine (hopA2_commute_prob_step pSpk pOpk ((m.run ds).run kst).run _ _ fun _ => EvalDistEq.refl _).trans ?_
  exact OracleComp.EvalDistEq.bind_congr_of_support ((m.run ds).run kst).run fun y hy =>
    let ⟨h1, h2, h3, h4⟩ := (hpt []).2 y hy
    hcont y.1.1.1 y.1.1.2 y.1.2 y.2 (kgHopA2Inv_of_same_keys hInv (h1.trans hInv.ptEmpty) h2 h3 h4)

private theorem ptRel_initiate {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bnd : SignalPqxdh.PreKeyBundleInput) (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)) :
    PtRel ds kst pt (kgModInitiateM S P sid u bnd) (kgModInitiateM S P sid u bnd) := by
  unfold kgModInitiateM
  refine ptRel_lift_get_bind (ptRel_ite (ptRel_pure _) ?_)
  cases kst.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact ptRel_pure _
  | some pe =>
      rcases pe with ⟨_, _⟩
      refine ptRel_ite (ptRel_pure _) (ptRel_ite (ptRel_pure _) (ptRel_lift_prob_bind _ fun t_init =>
        ptRel_ite (ptRel_pure _) ?_))
      cases P.kemEncaps bnd.pqspkB (tapeKemCoins t_init) with
      | none => exact ptRel_pure _
      | some kp =>
          rcases kp with ⟨_, _⟩
          dsimp only
          refine ptRel_lift_prob_bind _ fun x => ?_
          rcases x with ⟨_, _⟩
          dsimp only
          cases SignalPqxdh.checkBundleProvenance P kst.principals kst.spkBundles kst.opkEntries bnd
          dsimp only
          cases SignalPqxdh.keyIndPartnerRandKey? P kst.respSessions _ with
          | some _ =>
              simp only [pure_bind]
              exact ptRel_lift_set_bind rfl rfl rfl (ptRel_modify_bind _ rfl rfl (by
                cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
                all_goals exact ptRel_pure _))
          | none =>
              exact ptRel_lift_prob_bind _ fun _ => ptRel_lift_set_bind rfl rfl rfl (ptRel_modify_bind _ rfl rfl (by
                cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
                all_goals exact ptRel_pure _))

private theorem ptRel_acceptOpk {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr) (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)) :
    PtRel ds kst pt (kgModAcceptOpkM S P k j o hdr) (kgModAcceptOpkM S P k j o hdr) := by
  unfold kgModAcceptOpkM
  refine ptRel_lift_get_bind (ptRel_ite (ptRel_pure _) (ptRel_ite (ptRel_pure _) (ptRel_ite (ptRel_pure _) ?_)))
  cases kst.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact ptRel_pure _
  | some pe =>
      rcases pe with ⟨_, _⟩
      cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact ptRel_pure _
      | some sb =>
          rcases sb with ⟨_, _⟩
          cases kst.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => exact ptRel_pure _
          | some oe =>
              rcases oe with ⟨_, _⟩
              refine ptRel_ite (ptRel_pure _) ?_
              dsimp only
              cases SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
                hdr.ekAPk
              dsimp only
              cases SignalPqxdh.Model.acceptKeys P _
              · exact ptRel_pure _
              dsimp only
              cases P.kemDecaps _ hdr.kemCt
              · exact ptRel_pure _
              dsimp only
              refine ptRel_lift_prob_bind _ fun x => ?_
              rcases x with ⟨_, _⟩
              dsimp only
              refine ptRel_lift_set_bind (by rfl) (by rfl) ?_ (ptRel_bind (ptRel_recordKeyIndResp P _) fun _ _ => ?_)
              · exact list_map_fst_eq _ _ fun ⟨_, _⟩ => by
                  dsimp only
                  split_ifs
                  all_goals rfl
              · cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk
                all_goals exact ptRel_pure _

private theorem ptRel_acceptNoOpk {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr) (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)) :
    PtRel ds kst pt (kgModAcceptNoOpkM S P k j rIdx hdr) (kgModAcceptNoOpkM S P k j rIdx hdr) := by
  unfold kgModAcceptNoOpkM
  refine ptRel_lift_get_bind (ptRel_ite (ptRel_pure _) (ptRel_ite (ptRel_pure _) (ptRel_ite (ptRel_pure _) ?_)))
  cases kst.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact ptRel_pure _
  | some pe =>
      rcases pe with ⟨_, _⟩
      cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact ptRel_pure _
      | some sb =>
          rcases sb with ⟨_, _⟩
          dsimp only
          cases SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
            hdr.ekAPk
          dsimp only
          cases SignalPqxdh.Model.acceptKeys P _
          · exact ptRel_pure _
          dsimp only
          cases P.kemDecaps _ hdr.kemCt
          · exact ptRel_pure _
          dsimp only
          refine ptRel_lift_prob_bind _ fun x => ?_
          rcases x with ⟨_, _⟩
          dsimp only
          refine ptRel_lift_set_bind rfl rfl rfl (ptRel_bind (ptRel_recordKeyIndResp P _) fun _ _ => ?_)
          cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk
          all_goals exact ptRel_pure _

private theorem ptRel_start {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (P : SignalPqxdh.Primitives)
    (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S) (ds : KgModDriverState S ℓ)
    (kst : SignalPqxdh.KeyIndState S) (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)) :
    PtRel ds kst pt (kgModDrvKeygenStartM S ℓ X W P mode sid) (kgModDrvKeygenStartM S ℓ X W P mode sid) := by
  unfold kgModDrvKeygenStartM
  refine ptRel_get_bind ?_
  have hg : kgModDrvGuard { ds with prinTapes := pt } sid = kgModDrvGuard ds sid := rfl
  dsimp only
  rw [hg]
  cases kgModDrvGuard ds sid with
  | none => exact ptRel_pure none
  | some g =>
      rcases g with ⟨hdr, _, u_resp, j_resp⟩
      refine ptRel_lift_get_bind ?_
      obtain ⟨r₁, st1, hts_eq, hts_p, hts_s, hts_o⟩ :=
        pqxdhKeyIndImpl_nonKey_det S P (.testSession sid) (Or.inl ⟨sid, rfl⟩) kst
      rw [hts_eq]
      refine ptRel_lift_pure_bind _ ?_
      cases r₁
      all_goals try exact ptRel_pure none
      dsimp only
      obtain ⟨r₂, st2, hr_eq, hr_p, hr_o, hr_s⟩ := pqxdhKeyIndImpl_revealSpkSk_det S P u_resp j_resp st1
      rw [hr_eq]
      refine ptRel_lift_pure_bind _ ?_
      cases r₂
      all_goals try exact ptRel_pure none
      dsimp only
      have hst2_s1 : st2.spkBundles.map Prod.fst = st1.spkBundles.map Prod.fst :=
        hr_s.elim (fun h => by rw [h]) fun h => by
          rw [h]
          exact list_map_fst_eq _ _ fun ⟨_, _⟩ => by
            dsimp only
            split_ifs
            all_goals rfl
      have hst2_s : st2.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst := hst2_s1.trans (by rw [hts_s])
      refine ptRel_lift_prob_bind _ fun _ => ?_
      cases ds.initTapes.find? (fun (s, _, _, _) => s == sid) with
      | none => exact ptRel_pure none
      | some it =>
        rcases it with ⟨_, u_init, _, _⟩
        dsimp only
        cases st2.principals.find? (fun (idx, _) => idx == u_init.val) with
        | none => exact ptRel_pure none
        | some peA =>
          rcases peA with ⟨_, _⟩
          dsimp only
          cases st2.principals.find? (fun (idx, _) => idx == u_resp.val) with
          | none => exact ptRel_pure none
          | some peB =>
            rcases peB with ⟨_, _⟩
            dsimp only
            cases st2.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
            | none => exact ptRel_pure none
            | some sbB =>
              rcases sbB with ⟨_, _⟩
              dsimp only
              cases ds.prinRegIds.find? (fun (u', _) => u' == u_init) with
              | none => exact ptRel_pure none
              | some rgA =>
                rcases rgA with ⟨_, _⟩
                dsimp only
                cases ds.prinRegIds.find? (fun (u', _) => u' == u_resp) with
                | none => exact ptRel_pure none
                | some rgB =>
                  rcases rgB with ⟨_, _⟩
                  dsimp only
                  cases hdr.opkId? with
                  | none =>
                      simp only [pure_bind]
                      cases kgModInit X W _ _ _ with
                      | none => exact ptRel_pure none
                      | some _ =>
                          dsimp only
                          refine ptRel_lift_set_bind (by rw [hr_p, hts_p]) hst2_s (by rw [hr_o, hts_o]) ?_
                          exact ptRel_set_bind (by rfl) (by rfl) (ptRel_pure _)
                  | some opkId =>
                      dsimp only
                      by_cases hz : (opkId.toNat == 0) = true
                      · simp only [hz, ↓reduceIte, pure_bind]
                        exact ptRel_pure none
                      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                        cases st2.opkEntries.find? (fun (idx, _) =>
                            idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
                        | none =>
                            simp only [pure_bind]
                            exact ptRel_pure none
                        | some op =>
                            rcases op with ⟨_, oe⟩
                            dsimp only
                            cases oe.consumed with
                            | true =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
                                exact ptRel_pure none
                            | false =>
                                simp only [Bool.not_false, ↓reduceIte, pure_bind]
                                cases kgModInit X W _ _ _ with
                                | none => exact ptRel_pure none
                                | some _ =>
                                    dsimp only
                                    refine ptRel_lift_set_bind ?_ ?_ ?_ ?_
                                    · dsimp only
                                      rw [hr_p, hts_p]
                                    · exact hst2_s
                                    · exact (list_map_fst_eq _ _ fun ⟨_, _⟩ => by
                                        dsimp only
                                        split_ifs
                                        all_goals rfl).trans (by rw [hr_o, hts_o])
                                    · exact ptRel_set_bind (by rfl) (by rfl) (ptRel_pure _)

private theorem ptRel_sm {S : SignalPqxdh.Setup} {ℓ qep : ℕ} {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t_sm : (cliGameDrSpec ℓ (BitVec 512)).Domain) (ds : KgModDriverState S ℓ)
    (kst : SignalPqxdh.KeyIndState S) (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk)) :
    PtRel ds kst pt (kgModDrvSM S ℓ X W qep decT encT t_sm) (kgModDrvSM S ℓ X W qep decT encT t_sm) := by
  rcases t_sm with ⟨i, q⟩
  have hstd : ∀ bi im gs (q' : (cliGameSmSpec ℓ (BitVec 512)).Domain),
      PtRel ds kst pt
        (kgModRunStdSM S ℓ X W qep decT encT { ds with prinTapes := pt } i bi im gs q')
        (kgModRunStdSM S ℓ X W qep decT encT ds i bi im gs q') := fun bi im gs q' => by
    let gsIn := match q' with
      | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
      | _ => gs
    let sc := smSchemeCoinLogged (kgModScheme X W ℓ bi.regIdA bi.hdr (gsIn.st .A) (gsIn.st .B))
    let cfg := kgModConfigSpkS (Msg := Plain ℓ) decT encT
    let step := (((cliOracleImplRM KgModPartyState.bin sc (2 + 1) qep cfg q').run gsIn).run)
    let gsOutOf : ∀ (q0 : (cliGameSmSpec ℓ (BitVec 512)).Domain),
        (cliGameSmSpec ℓ (BitVec 512)).Range q0 → GameState KgModPartyState (Plain ℓ) Bytes →
        GameState KgModPartyState (Plain ℓ) Bytes
      | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _), gsO =>
          match (bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs).inTransit .A c with
          | some rec => { gsO with trans := gs.trans.filter fun r0 => r0.pos != rec.pos }
          | none => { gsO with trans := gs.trans }
      | .inl (.inl (.inr (.B, _))), _, gsO => { gsO with trans := gs.trans }
      | _, _, gsO => gsO
    have hEq : ∀ s : KgModDriverState S ℓ,
        (((kgModRunStdSM S ℓ X W qep decT encT s i bi im gs q').run s).run kst).run =
          (fun x => (((x.1.1,
            { s with
              insts := s.insts.set i { bi with gs := some (gsOutOf q' x.1.1 x.1.2) }
              instMeta := s.instMeta.set i (kgModMetaAfterSM s bi im q' x.1.1) }), kst), x.2)) <$> step := by
      intro s
      unfold kgModRunStdSM
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, kgWriterT_run_bind,
        kgWriterT_run_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, List.append_nil]
      refine congrArg (step >>= ·) (funext fun x => ?_)
      cases q' with
      | inl q1 =>
          cases q1 with
          | inl q2 =>
              cases q2 with
              | inl _ => rfl
              | inr pb =>
                  rcases pb with ⟨P, c⟩
                  cases P with
                  | A => rfl
                  | B =>
                      rcases x with ⟨⟨r, gsO⟩, w⟩
                      cases r with
                      | none => rfl
                      | some rr =>
                          cases rr
                          all_goals rfl
          | inr _ => rfl
      | inr _ => rfl
    refine ⟨by
        rw [hEq { ds with prinTapes := pt }, hEq ds, Functor.map_map]
        rfl,
      fun y hy => by
        rw [hEq ds, support_map] at hy
        obtain ⟨_, _, rfl⟩ := hy
        exact ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold kgModDrvSM
  refine ptRel_get_bind ?_
  have hcl : kgModDrvInstClean { ds with prinTapes := pt } i = kgModDrvInstClean ds i := rfl
  dsimp only
  rw [hcl]
  refine ptRel_ite (ptRel_pure _) ?_
  cases ds.insts[i]? with
  | none => exact ptRel_pure _
  | some bi =>
      cases ds.instMeta[i]? with
      | none => exact ptRel_pure _
      | some im =>
          have hco : kgModInstIkACorrupted { ds with prinTapes := pt } bi = kgModInstIkACorrupted ds bi := rfl
          have hma : ∀ r, kgModMetaAfterSM { ds with prinTapes := pt } bi im q r = kgModMetaAfterSM ds bi im q r :=
            fun _ => by
              unfold kgModMetaAfterSM
              rw [hco]
          dsimp only
          rw [hco]
          refine ptRel_ite ?_ ?_
          · exact ptRel_set_bind (by rfl) (by rfl) (ptRel_pure _)
          cases bi.gs with
          | none =>
              dsimp only
              refine ptRel_set_bind ?_ (by rfl) (ptRel_pure _)
              dsimp only
              rw [hma]
          | some gs =>
              dsimp only
              rcases q with (((_ | _) | ⟨p_del, _⟩) | ⟨p_inj, c_inj⟩) | _
              all_goals try exact hstd bi im gs _
              · cases p_del
                all_goals
                  unfold kgModStepLocalSM
                  dsimp only
                  exact ptRel_ite (ptRel_pure _) (hstd bi im gs _)
              · cases p_inj with
                | A =>
                    unfold kgModStepLocalSM
                    dsimp only
                    exact ptRel_ite (ptRel_pure _) (hstd bi im gs _)
                | B =>
                    unfold kgModStepLocalSM
                    dsimp only
                    refine ptRel_ite ?_ (ptRel_ite (ptRel_pure _) (ptRel_ite (ptRel_pure _) (hstd bi im gs _)))
                    exact ptRel_bind (hstd bi im gs (.inl (.inr (.B, c_inj)))) fun x _ => by
                      cases x.1.1.1 with
                      | none => exact ptRel_pure _
                      | some rr =>
                          cases rr
                          all_goals exact ptRel_pure _

private noncomputable def kgModDrvKeygenKiMFlag (hndl : Bool) (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KgModDrvM S l) := QueryImpl.mk fun q =>
  match q with
  | .revealDhSecrets =>
      if hndl then
        StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P .revealDhSecrets))
      else return .noneResp
  | q => kgModDrvKeygenKiM S l P q

private noncomputable def kgModDrvImplFlag (hndl : Bool) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KgModDrvM S l) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KgModDrvM S l) +
    kgModDrvKeygenKiMFlag hndl S l P +
    kgModDrvCtl S l X W P mode +
    kgModDrvSM S l X W qep decT encT

@[expose] noncomputable def kgLazyDrvKeygenKiMFlag (hndl : Bool) (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KgModDrvM S l) := QueryImpl.mk fun q =>
  match q with
  | .revealDhSecrets =>
      if hndl then
        StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P .revealDhSecrets))
      else return .noneResp
  | q => kgLazyDrvKeygenKiM S l P q

@[expose] noncomputable def kgLazyDrvImplFlag (hndl : Bool) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KgModDrvM S l) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KgModDrvM S l) +
    kgLazyDrvKeygenKiMFlag hndl S l P +
    kgModDrvCtl S l X W P mode +
    kgModDrvSM S l X W qep decT encT

private theorem cliGameImpl_eq_of_ki_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {m : Type → Type}
    {u : QueryImpl unifSpec m} {ki₁ ki₂ : QueryImpl (SignalPqxdh.keyIndSpec S) m}
    {ctl : QueryImpl (bhDrCtlSpec S) m} {sm : QueryImpl (cliGameDrSpec ℓ (BitVec 512)) m}
    (t : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (hki : ∀ kq, t = .inl (.inl (.inr kq)) → ki₁ kq = ki₂ kq) :
    (u + ki₁ + ctl + sm) t = (u + ki₂ + ctl + sm) t := by
  rcases t with ((_ | kq) | _) | _
  · rfl
  · exact hki kq rfl
  · rfl
  · rfl

private theorem hopA2_cps {Pt : Type} (hndl : Bool) (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) {α β : Type} (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α) :
    ∀ (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
      (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
      (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)),
      KgHopA2Inv S ds kst tapes pSpk pOpk →
      ∀ (cont₁ cont₂ : (((α × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β),
      (∀ a ds' kst' w pt, ds'.prinTapes = [] →
        cont₁ (((a, { ds' with prinTapes := pt }), kst'), w) =ᵈ cont₂ (((a, ds'), kst'), w)) →
      let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
      let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
      withBags pSpk pOpk (fun fSpk fOpk =>
        (((simulateQ (kgModDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode) oa).run
          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
        ((((simulateQ (kgLazyDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode) oa).run ds).run kst).run >>=
          cont₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro ds kst tapes pSpk pOpk hInv cont₁ cont₂ hcont X P
      simp only [simulateQ_pure, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
        hcont a ds kst [] _ hInv.ptEmpty).trans
        ((EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
          (OracleComp.EvalDistEq.bind_const _ _))
  | query_bind t k ih =>
      intro ds kst tapes pSpk pOpk hInv cont₁ cont₂ hcont X P
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        StateT.run_bind, kgWriterT_run_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
      have hNrecv : S.N_recv = 1 := hSetup.2.1
      have hfin_recv_eq : ∀ j₁ j₂ : Fin S.N_recv, j₁.val = j₂.val := fun j₁ j₂ => by omega
      let runMod (r : (cliGameSpec S ℓ (BitVec 512)).Range t) ds' kst' w :=
        (((simulateQ (kgModDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode) (k r)).run ds').run kst').run >>=
          fun y => cont₁ (y.1, w ++ y.2)
      let runLazy (r : (cliGameSpec S ℓ (BitVec 512)).Range t) ds' kst' w :=
        (((simulateQ (kgLazyDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode) (k r)).run ds').run kst').run >>=
          fun y => cont₂ (y.1, w ++ y.2)
      have hcont_k : ∀ r ds' kst' w tapes' pSpk' pOpk', KgHopA2Inv S ds' kst' tapes' pSpk' pOpk' →
          withBags pSpk' pOpk' (fun fSpk fOpk => runMod r (patchDs ds' tapes' pSpk' pOpk' fSpk fOpk) kst' w) =ᵈ
          runLazy r ds' kst' w :=
        fun r ds' kst' w tapes' pSpk' pOpk' hInv' => ih r ds' kst' tapes' pSpk' pOpk' hInv'
          (fun y => cont₁ (y.1, w ++ y.2)) (fun y => cont₂ (y.1, w ++ y.2))
          (fun a ds'' kst'' w' pt hpt => hcont a ds'' kst'' (w ++ w') pt hpt)
      have hstep_same : ∀ {m : KgModDrvM S ℓ ((cliGameSpec S ℓ (BitVec 512)).Range t)},
          kgModDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode t = m →
          kgLazyDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode t = m →
          (∀ pt, PtRel ds kst pt m m) →
          withBags pSpk pOpk (fun fSpk fOpk =>
            (((liftM (kgModDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode t) : KgModDrvM S ℓ _).run
              (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= fun y => runMod y.1.1.1 y.1.1.2 y.1.2 y.2) =ᵈ
          ((((liftM (kgLazyDrvImplFlag hndl S ℓ X realPEParams P qep decT encT mode t) : KgModDrvM S ℓ _).run
            ds).run kst).run >>= fun y => runLazy y.1.1.1 y.1.1.2 y.1.2 y.2) := fun hL hR hm => by
        rw [hL, hR]
        exact hopA2Step_of_ptRel hInv hm _ _ fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv'
      rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
      · exact hstep_same (m := StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp t_unif))) rfl rfl fun _ =>
          ⟨by simp [Functor.map_map], fun y hy => by
            rw [st2_run_lift_prob, support_map] at hy
            obtain ⟨_, _, rfl⟩ := hy
            exact ⟨rfl, rfl, rfl, rfl⟩⟩
      · have hguard_mir : ∀ (q : SignalPqxdh.KeyIndQuery S) (g : KgModDriverState S ℓ → Bool)
            (m : KgModDrvM S ℓ SignalPqxdh.KeyIndResponse),
            (∀ pt, g { ds with prinTapes := pt } = g ds) → (∀ pt, PtRel ds kst pt m m) →
            ∀ pt, PtRel ds kst pt
              (get >>= fun ds0 => if g ds0 then pure SignalPqxdh.KeyIndResponse.noneResp
                else m >>= fun r => modify (fun ds1 => kgModDrvMirror ds1 q r) >>= fun _ => pure r)
              (get >>= fun ds0 => if g ds0 then pure SignalPqxdh.KeyIndResponse.noneResp
                else m >>= fun r => modify (fun ds1 => kgModDrvMirror ds1 q r) >>= fun _ => pure r) :=
          fun q g m hg hm pt => by
            refine ptRel_get_bind ?_
            rw [hg pt]
            split_ifs
            · exact ptRel_pure _
            · exact ptRel_bind (hm pt) fun y _ =>
                ptRel_modify_bind (fun ds1 => kgModDrvMirror ds1 q y.1.1.1)
                  (kgModDrvMirror_with_prinTapes _ _ _ _) (kgModDrvMirror_prinTapes _ _ _) (ptRel_pure _)
        have hfind_tape : ∀ u, kst.principals.any (fun (idx, _) => idx == u.val) = true →
            ∃ pT, tapes.find? (fun x => x.1 == u) = some (u, pT) := fun u hu_any => by
          have ht := (hInv.tapeIff u).mpr hu_any
          cases hft : tapes.find? (fun x => x.1 == u) with
          | none =>
              rw [hft] at ht
              cases ht
          | some tPair =>
              rcases tPair with ⟨uT, pT⟩
              have huT : uT = u := by simpa using List.find?_some hft
              subst uT
              exact ⟨pT, rfl⟩
        cases t_ki with
        | initPrin u =>
            change withBags pSpk pOpk (fun fSpk fOpk =>
              (((kgModDrvKeygenKiM S ℓ P (.initPrin u)).run (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>=
                _) =ᵈ ((((kgLazyDrvKeygenKiM S ℓ P (.initPrin u)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_lift_get_bind]
            by_cases hdup : kst.principals.any (fun (idx, _) => idx == u.val) = true
            · simp only [hdup, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte, bind_assoc, st2_run_lift_prob_bind,
                st2_run_lift_set_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              refine (EvalDistEq.bind_right (m := ProbComp) _ fun _ =>
                probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)) _).trans ?_
              refine (probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)) _).trans ?_
              let stepOfParts : KeygenTapeParts S.N_opk → ProbComp β := fun parts =>
                let ikSk := vecU8 (clampScalar parts.idSkRaw)
                let ikPk := P.x25519Base ikSk
                withBags pSpk pOpk fun fSpk fOpk =>
                  runMod (.initPrinResp ikPk ikPk)
                    { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u)
                        (.initPrinResp ikPk ikPk) with
                      prinTapes := (u, parts) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes
                      prinRegIds := (u, le32Val parts.regIdBytes.toList) ::
                        (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds }
                    { kst with
                      principals := (u.val,
                        { secIKA0 := ikSk
                          ikAPk := ikPk
                          secIKAsign := ikSk
                          ikSignPk := ikPk
                          corrupted := false }) :: kst.principals } []
              have hsplit_eq : (($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk) : ProbComp _) >>=
                  fun tape => stepOfParts (splitKeygenTape S.N_opk tape)) =ᵈ
                  (sampleKeygenTapeParts S.N_opk >>= stepOfParts) := by
                simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] using
                  (evalDistEq_splitKeygenTape_uniform S.N_opk).bind_left stepOfParts
              refine hsplit_eq.trans ((sampleKeygenTapeParts_reorder S.N_opk stepOfParts).trans ?_)
              unfold SignalPqxdh.sampleScalar32 SignalPqxdh.sampleBytes32
              simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
              refine EvalDistEq.bind_right _ fun wSk => EvalDistEq.bind_right _ fun r256 => ?_
              refine (EvalDistEq.bind_right _ fun lrPad =>
                (EvalDistEq.bind_right _ fun otKyberTails => ?_).trans
                  (OracleComp.EvalDistEq.bind_const _ _)).trans (OracleComp.EvalDistEq.bind_const _ _)
              have hik_eq : vecU8 (clampScalar (word256ToVec32 wSk)) =
                  clampScalar25519_32 (SignalPqxdh.word256ToBytes wSk) := by
                rw [← clampScalar25519_32_vecU8]
                congr 1
                rw [CryptoVerification.E2E.word256ToBytes_eq_toU8_keyToBytes32]
                rfl
              have hreg_eq : le32Val (splitWord256_4_28 r256).1.toList = bv256LowU32 r256 :=
                (bv256LowU32_eq_le32Val r256).symm
              let parts0 : KeygenTapeParts S.N_opk :=
                { idSkRaw := word256ToVec32 wSk
                  regIdBytes := (splitWord256_4_28 r256).1
                  spkSkRaw := defaultKgSpkCoins.1
                  rSpk := defaultKgSpkCoins.2.1
                  lrSeed := defaultKgSpkCoins.2.2.1
                  lrPad := lrPad
                  rLr := defaultKgSpkCoins.2.2.2
                  opkSkRaws := List.Vector.replicate S.N_opk (List.Vector.replicate 32 0#8)
                  otKyberTails := otKyberTails }
              let ikSk := clampScalar25519_32 (SignalPqxdh.word256ToBytes wSk)
              let ikPk := P.x25519Base ikSk
              let ds' : KgModDriverState S ℓ :=
                { kgModDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
                  prinRegIds := (u, bv256LowU32 r256) :: ds.prinRegIds }
              let kst' : SignalPqxdh.KeyIndState S :=
                { kst with
                  principals := (u.val,
                    { secIKA0 := ikSk
                      ikAPk := ikPk
                      secIKAsign := ikSk
                      ikSignPk := ikPk
                      corrupted := false }) :: kst.principals }
              have hu_not_spk : u ∉ pSpk := fun hm => hdup (hInv.spkIff u |>.mp hm).1
              have hu_not_opk : ∀ o : Fin S.N_opk, (u, o) ∉ pOpk := fun o hm => hdup (hInv.opkIff u o |>.mp hm).1
              have hInv' : KgHopA2Inv S ds' kst' ((u, parts0) :: tapes) (u :: pSpk)
                  ((List.finRange S.N_opk).map (u, ·) ++ pOpk) := by
                refine ⟨by simp [ds', kgModDrvMirror_prinTapes, hInv.ptEmpty],
                  List.nodup_cons.mpr ⟨hu_not_spk, hInv.ndSpk⟩,
                  List.nodup_append.mpr ⟨(List.nodup_finRange S.N_opk).map (fun _ _ h => (Prod.mk.inj h).2),
                    hInv.ndOpk, fun _ hx _ hy hxy => by
                      rcases List.mem_map.mp hx with ⟨o, _, rfl⟩
                      subst hxy
                      exact hu_not_opk o hy⟩, ?_, ?_, ?_, ?_, ?_⟩
                · intro u'
                  by_cases hu' : u' = u
                  · subst hu'
                    simp [kst']
                  · simp only [List.find?_cons, beq_false_of_ne (Ne.symm hu'), kst', List.any_cons,
                      beq_false_of_ne (fun heq => hu' (Fin.ext heq.symm)), Bool.false_or]
                    exact hInv.tapeIff u'
                · intro u'
                  by_cases hu' : u' = u
                  · subst hu'
                    simp [kst', fun j => Bool.eq_false_iff.mpr fun h => hdup (hInv.spkPrin u' j h)]
                  · simp only [List.mem_cons, hu', false_or, kst', List.any_cons,
                      beq_false_of_ne (fun heq => hu' (Fin.ext heq.symm)), Bool.false_or]
                    exact hInv.spkIff u'
                · intro u' o'
                  by_cases hu' : u' = u
                  · subst hu'
                    simp [List.mem_append_left _ (List.mem_map.mpr ⟨o', List.mem_finRange o', rfl⟩), kst',
                      fun j => Bool.eq_false_iff.mpr fun h => hdup (hInv.opkPrin u' j o' h)]
                  · have hnot : (u', o') ∉ (List.finRange S.N_opk).map (u, ·) := fun hm => by
                      rcases List.mem_map.mp hm with ⟨_, _, h⟩
                      exact hu' (Prod.mk.inj h).1.symm
                    simp only [List.mem_append, hnot, false_or, kst', List.any_cons,
                      beq_false_of_ne (fun heq => hu' (Fin.ext heq.symm)), Bool.false_or]
                    exact hInv.opkIff u' o'
                · intro u' j h
                  simp only [kst', List.any_cons, hInv.spkPrin u' j h, Bool.or_true]
                · intro u' j o' h
                  simp only [kst', List.any_cons, hInv.opkPrin u' j o' h, Bool.or_true]
              refine EvalDistEq.trans ?_ (hcont_k (.initPrinResp ikPk ikPk) ds' kst' [] ((u, parts0) :: tapes)
                (u :: pSpk) ((List.finRange S.N_opk).map (u, ·) ++ pOpk) hInv')
              simp only [withBags, fillBagFn, bind_assoc, pure_bind]
              refine EvalDistEq.bind_right sampleKgSpkCoins fun c => ?_
              dsimp only [stepOfParts]
              simp only [withBags, hik_eq, hreg_eq]
              refine (probComp_bind_bind_swap ($ᵗ List.Vector (List.Vector (BitVec 8) 32) S.N_opk)
                (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk) _).trans ?_
              refine EvalDistEq.bind_right _ fun fSpk => ?_
              refine EvalDistEq.trans ?_ (fillBagFn_append ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                (fun _ => List.Vector.replicate 32 0#8) ((List.finRange S.N_opk).map (u, ·)) pOpk _).symm
              let mkDs (g : Fin S.N_opk → List.Vector (BitVec 8) 32) fOpk : KgModDriverState S ℓ :=
                { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u) (.initPrinResp ikPk ikPk) with
                  prinTapes := (u, KeygenTapeParts.mk (word256ToVec32 wSk) (splitWord256_4_28 r256).1
                    c.1 c.2.1 c.2.2.1 lrPad c.2.2.2 (List.Vector.ofFn g) otKyberTails) ::
                    (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes
                  prinRegIds := (u, bv256LowU32 r256) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds }
              have hvec_eta : ∀ v : List.Vector (List.Vector (BitVec 8) 32) S.N_opk,
                  v = List.Vector.ofFn (fun o => v.get o) := fun _ => List.Vector.ext fun _ => by simp
              refine EvalDistEq.trans (evalDistEq_listVector_fillBagFn_map S.N_opk (u, ·)
                (fun _ _ h => (Prod.mk.inj h).2) (fun _ => List.Vector.replicate 32 0#8)
                (fun g => fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                  (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                  runMod (.initPrinResp ikPk ikPk) (mkDs g fOpk) kst' []) |> fun h => by
                  simpa only [mkDs, ← hvec_eta] using h) ?_
              refine EvalDistEq.bind_right _ fun f₁ => EvalDistEq.bind_right _ fun fOpk => ?_
              have hmk_eq : mkDs (fun o => f₁ (u, o)) fOpk =
                  patchDs ds' ((u, parts0) :: tapes) (u :: pSpk) ((List.finRange S.N_opk).map (u, ·) ++ pOpk)
                    (fun x => if x = u then c else fSpk x)
                    (fun x => if x ∈ (List.finRange S.N_opk).map (u, ·) then f₁ x else fOpk x) := by
                symm
                simp only [mkDs, patchDs, ds', List.map_cons]
                congr 1
                congr 1
                · congr 1
                  simp only [patchParts, parts0, List.mem_cons, true_or, ↓reduceIte]
                  congr 1
                  apply List.Vector.ext
                  intro o
                  simp [List.Vector.get_ofFn]
                · refine List.map_congr_left fun ⟨u', p'⟩ hp' => ?_
                  have hu'_ne : u' ≠ u := fun heq => by
                    subst heq
                    apply hdup
                    apply (hInv.tapeIff u').mp
                    cases hf : tapes.find? (fun x => x.1 == u') with
                    | some _ => rfl
                    | none => simpa using List.find?_eq_none.mp hf (u', p') hp'
                  have hnot_map : ∀ o : Fin S.N_opk, (u', o) ∉ (List.finRange S.N_opk).map (u, ·) := fun o hm => by
                    rcases List.mem_map.mp hm with ⟨_, _, h⟩
                    exact hu'_ne (Prod.mk.inj h).1.symm
                  congr 1
                  simp only [patchParts, List.mem_cons, hu'_ne, false_or, ↓reduceIte]
                  congr 1
                  apply List.Vector.ext
                  intro o
                  simp only [List.Vector.get_ofFn, List.mem_append, hnot_map o, false_or, ↓reduceIte]
              change runMod _ (mkDs (fun o => f₁ (u, o)) fOpk) _ _ =ᵈ _
              rw [hmk_eq]
        | genSPK u j =>
            change withBags pSpk pOpk (fun fSpk fOpk =>
              (((kgModDrvKeygenKiM S ℓ P (.genSPK u j)).run (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>=
                _) =ᵈ ((((kgLazyDrvKeygenKiM S ℓ P (.genSPK u j)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_lift_get_bind]
            by_cases hdup : kst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true
            · simp only [hdup, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
              cases hfp : kst.principals.find? (fun (idx, _) => idx == u.val) with
              | none =>
                  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                  exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
              | some uPair =>
                  rcases uPair with ⟨idxU, uEntry⟩
                  have hu_any : kst.principals.any (fun (idx, _) => idx == u.val) = true :=
                    List.any_eq_true.mpr ⟨(idxU, uEntry),
                      List.mem_of_find?_eq_some hfp, by simpa using List.find?_some hfp⟩
                  obtain ⟨pT, hft⟩ := hfind_tape u hu_any
                  have hu_spk : u ∈ pSpk := (hInv.spkIff u).mpr ⟨hu_any, fun j' => by
                    rw [hfin_recv_eq j' j]
                    cases h : kst.spkBundles.any (fun (k, _) => k == (u.val, j.val))
                    · rfl
                    · exact absurd h hdup⟩
                  refine (fillBagFn_extract sampleKgSpkCoins (fun _ => defaultKgSpkCoins)
                    pSpk u hu_spk hInv.ndSpk _).trans ?_
                  let mkSpk (spkSk rSpk : SignalPqxdh.Bytes)
                      (pqPair : SignalPqxdh.Bytes × SignalPqxdh.Bytes) (rLr : SignalPqxdh.Bytes) :
                      SignalPqxdh.SpkBundleEntry × SignalPqxdh.KeyIndResponse :=
                    let spkPk := P.x25519Base spkSk
                    let spkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) rSpk
                    let pqspkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqPair.1) rLr
                    ({ spkSk := spkSk
                       spkPk := spkPk
                       spkSig := spkSig
                       pqspkSk := pqPair.2
                       pqspkPk := pqPair.1
                       pqspkSig := pqspkSig },
                     .bundleResp
                      { ikB := uEntry.ikAPk
                        spkId := 1
                        spkB := spkPk
                        spkSig := spkSig
                        opkB? := none
                        pqspkId := 1
                        pqspkB := pqPair.1
                        pqspkSig := pqspkSig })
                  refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) sampleKgSpkCoins fun c => ?_)
                    (by
                      simp only [bind_assoc, st2_run_lift_prob_bind, st2_run_lift_set_bind, st2_run_modify_bind,
                        StateT.run_pure, kgWriterT_run_pure, pure_bind]
                      exact evalDistEq_sampleKgSpkCoins_lazy P fun spkSk rSpk pqPair rLr =>
                        let res := mkSpk spkSk rSpk pqPair rLr
                        runLazy res.2 (kgModDrvMirror ds (.genSPK u j) res.2)
                          { kst with spkBundles := ((u.val, j.val), res.1) :: kst.spkBundles } [])
                  · have hparts_spk : ∀ (fSpk : Fin S.N_id → KgSpkCoins)
                        (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32),
                        (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).spkSkRaw = c.1 ∧
                        (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).rSpk = c.2.1 ∧
                        (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).lrSeed = c.2.2.1 ∧
                        (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).rLr = c.2.2.2 :=
                      fun _ _ => by simp [patchParts, hu_spk]
                    simp only [st2_run_get_bind, patchDs_find?_prinTapes, hft, Option.map_some,
                      (hparts_spk _ _).1, (hparts_spk _ _).2.1, (hparts_spk _ _).2.2.1, (hparts_spk _ _).2.2.2,
                      st2_run_lift_set_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                    let res := mkSpk (vecU8 (clampScalar c.1)) (vecU8 c.2.1) (P.kemKeyGen (vecU8 c.2.2.1))
                      (vecU8 c.2.2.2)
                    let kst' : SignalPqxdh.KeyIndState S :=
                      { kst with spkBundles := ((u.val, j.val), res.1) :: kst.spkBundles }
                    let ds' := kgModDrvMirror ds (.genSPK u j) res.2
                    let tapes' := tapes.map fun x => (x.1, if x.1 == u then setPartsSpk x.2 c else x.2)
                    have hInv' : KgHopA2Inv S ds' kst' tapes' (pSpk.erase u) pOpk := by
                      refine ⟨by rw [kgModDrvMirror_prinTapes, hInv.ptEmpty], hInv.ndSpk.erase u, hInv.ndOpk,
                        fun u' => by
                          dsimp only [tapes']
                          rw [list_find?_map_fst_key (g := fun k p => if k == u then setPartsSpk p c else p),
                            Option.isSome_map]
                          exact hInv.tapeIff u',
                        ?_, hInv.opkIff, ?_, hInv.opkPrin⟩
                      · intro u'
                        by_cases h : u' = u
                        · subst h
                          simp only [hInv.ndSpk.not_mem_erase, false_iff, not_and]
                          intro _ hall
                          have hj := hall j
                          simp [kst'] at hj
                        · have hne : ∀ j' : Fin S.N_recv, ((u.val, j.val) == (u'.val, j'.val)) = false :=
                            fun j' => beq_false_of_ne fun heq => h (Fin.ext (Prod.mk.inj heq).1.symm)
                          rw [List.mem_erase_of_ne h]
                          simp only [kst', List.any_cons, hne, Bool.false_or]
                          exact hInv.spkIff u'
                      · intro u' j' hmem
                        simp only [kst', List.any_cons, Bool.or_eq_true, beq_iff_eq] at hmem
                        rcases hmem with heq | hprev
                        · rcases Fin.ext (Prod.mk.inj heq).1.symm with rfl
                          exact hu_any
                        · exact hInv.spkPrin u' j' hprev
                    refine EvalDistEq.trans ?_ (hcont_k res.2 ds' kst' [] tapes' (pSpk.erase u) pOpk hInv')
                    refine EvalDistEq.bind_right _ fun fSpk => EvalDistEq.bind_right _ fun fOpk => ?_
                    dsimp only
                    rw [show kgModDrvMirror (patchDs ds tapes pSpk pOpk
                        (fun x => if x = u then c else fSpk x) fOpk) (.genSPK u j) res.2 =
                        patchDs ds' tapes' (pSpk.erase u) pOpk fSpk fOpk by
                      simp only [patchDs, ds', tapes', kgModDrvMirror_with_prinTapes, List.map_map]
                      congr 1
                      exact List.map_congr_left fun ⟨u', p'⟩ _ =>
                        congrArg (u', ·)
                          (patchParts_erase_spk u' u pSpk pOpk hu_spk hInv.ndSpk c fSpk fOpk p').symm]

        | genOPK u j o =>
            change withBags pSpk pOpk (fun fSpk fOpk =>
              (((kgModDrvKeygenKiM S ℓ P (.genOPK u j o)).run (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>=
                _) =ᵈ ((((kgLazyDrvKeygenKiM S ℓ P (.genOPK u j o)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_lift_get_bind]
            by_cases hdup : kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true
            · simp only [hdup, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
              by_cases hu_any : kst.principals.any (fun (idx, _) => idx == u.val) = true
              · obtain ⟨pT, hft⟩ := hfind_tape u hu_any
                have huo_mem : (u, o) ∈ pOpk := (hInv.opkIff u o).mpr ⟨hu_any, fun j' => by
                  rw [hfin_recv_eq j' j]
                  cases h : kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
                  · rfl
                  · exact absurd h hdup⟩
                refine (EvalDistEq.bind_right _ fun _ =>
                  fillBagFn_extract ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                    (fun _ => List.Vector.replicate 32 0#8) pOpk (u, o) huo_mem hInv.ndOpk _).trans ?_
                refine (probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _).trans ?_
                refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun v => ?_)
                  (by
                    simp only [hu_any, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc,
                      st2_run_lift_prob_bind, st2_run_lift_set_bind, st2_run_modify_bind, StateT.run_pure,
                      kgWriterT_run_pure, pure_bind]
                    exact evalDistEq_clampScalar_32_sampleScalar32 fun opkSk =>
                      let opkPk := P.x25519Base opkSk
                      runLazy (.pkResp opkPk) (kgModDrvMirror ds (.genOPK u j o) (.pkResp opkPk))
                        { kst with
                          opkEntries := ((u.val, j.val, o.val),
                            { opkSk := opkSk
                              opkPk := opkPk
                              consumed := false }) :: kst.opkEntries } [])
                · have hopk_val : ∀ (fSpk : Fin S.N_id → KgSpkCoins)
                      (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32),
                      (patchParts u pSpk pOpk fSpk (fun x => if x = (u, o) then v else fOpk x) pT).opkSkRaws.get o =
                        v := fun _ _ => by simp [patchParts, huo_mem]
                  simp only [st2_run_get_bind, patchDs_find?_prinTapes, hft, Option.map_some, hopk_val,
                    st2_run_lift_set_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                  let opkSk := vecU8 (clampScalar v)
                  let opkPk := P.x25519Base opkSk
                  let kst' : SignalPqxdh.KeyIndState S :=
                    { kst with
                      opkEntries := ((u.val, j.val, o.val),
                        { opkSk := opkSk
                          opkPk := opkPk
                          consumed := false }) :: kst.opkEntries }
                  let ds' := kgModDrvMirror ds (.genOPK u j o) (.pkResp opkPk)
                  let tapes' := tapes.map fun x => (x.1, if x.1 == u then setPartsOpk x.2 o v else x.2)
                  have hInv' : KgHopA2Inv S ds' kst' tapes' pSpk (pOpk.erase (u, o)) := by
                    refine ⟨by rw [kgModDrvMirror_prinTapes, hInv.ptEmpty], hInv.ndSpk, hInv.ndOpk.erase (u, o),
                      fun u' => by
                        dsimp only [tapes']
                        rw [list_find?_map_fst_key (g := fun k p => if k == u then setPartsOpk p o v else p),
                          Option.isSome_map]
                        exact hInv.tapeIff u',
                      hInv.spkIff, ?_, hInv.spkPrin, ?_⟩
                    · intro u' o'
                      by_cases h : (u', o') = (u, o)
                      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                        simp only [hInv.ndOpk.not_mem_erase, false_iff, not_and]
                        intro _ hall
                        have hj := hall j
                        simp [kst'] at hj
                      · have hne : ∀ j' : Fin S.N_recv,
                            ((u.val, j.val, o.val) == (u'.val, j'.val, o'.val)) = false := fun j' =>
                          beq_false_of_ne fun heq => by
                            rcases Prod.mk.inj heq with ⟨hu_eq, hjo⟩
                            exact h (Prod.ext (Fin.ext hu_eq.symm) (Fin.ext (Prod.mk.inj hjo).2.symm))
                        rw [List.mem_erase_of_ne h]
                        simp only [kst', List.any_cons, hne, Bool.false_or]
                        exact hInv.opkIff u' o'
                    · intro u' j' o' hmem
                      simp only [kst', List.any_cons, Bool.or_eq_true, beq_iff_eq] at hmem
                      rcases hmem with heq | hprev
                      · rcases Fin.ext (Prod.mk.inj heq).1.symm with rfl
                        exact hu_any
                      · exact hInv.opkPrin u' j' o' hprev
                  refine EvalDistEq.trans ?_
                    (hcont_k (.pkResp opkPk) ds' kst' [] tapes' pSpk (pOpk.erase (u, o)) hInv')
                  refine EvalDistEq.bind_right _ fun (fSpk : Fin S.N_id → KgSpkCoins) =>
                    EvalDistEq.bind_right _ fun (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) => ?_
                  dsimp only
                  rw [show kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk
                      (fun x => if x = (u, o) then v else fOpk x)) (.genOPK u j o) (.pkResp opkPk) =
                      patchDs ds' tapes' pSpk (pOpk.erase (u, o)) fSpk fOpk by
                    simp only [patchDs, ds', tapes', kgModDrvMirror_with_prinTapes, List.map_map]
                    congr 1
                    exact List.map_congr_left fun ⟨u', p'⟩ _ =>
                      congrArg (u', ·)
                        (patchParts_erase_opk u' u o pSpk pOpk huo_mem hInv.ndOpk v fSpk fOpk p').symm]
              · have hnone : tapes.find? (fun x => x.1 == u) = none := by
                  cases hf : tapes.find? (fun x => x.1 == u)
                  · rfl
                  · exact absurd ((hInv.tapeIff u).mp (by simp [hf])) hu_any
                simp only [st2_run_get_bind, patchDs_find?_prinTapes, hnone, Option.map_none,
                  hu_any, Bool.not_false, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
        | initiateOPK u i bnd =>
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.initiateOPK u i bnd)) rfl rfl
              (hguard_mir (.initiateOPK u i bnd) _ _ (fun _ => rfl) (ptRel_initiate P (.sendOPK u i) u bnd ds kst))
        | initiateNoOPK u i bnd =>
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.initiateNoOPK u i bnd)) rfl rfl
              (hguard_mir (.initiateNoOPK u i bnd) _ _ (fun _ => rfl) (ptRel_initiate P (.sendNoOPK u i) u bnd ds kst))
        | acceptOPK k' j o hdr =>
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.acceptOPK k' j o hdr)) rfl rfl
              (hguard_mir (.acceptOPK k' j o hdr) _ _ (fun _ => rfl) (ptRel_acceptOpk P k' j o hdr ds kst))
        | acceptNoOPK k' j rIdx hdr =>
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.acceptNoOPK k' j rIdx hdr)) rfl rfl
              (hguard_mir (.acceptNoOPK k' j rIdx hdr) _ _ (fun _ => rfl) (ptRel_acceptNoOpk P k' j rIdx hdr ds kst))
        | roQuery secrets =>
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.roQuery secrets)) rfl rfl fun _ =>
              ptRel_lift_get_bind (ptRel_lift_prob_bind _ fun x => by
                rcases x with ⟨_, _⟩
                dsimp only
                exact ptRel_lift_set_bind rfl rfl rfl (ptRel_pure _))
        | corruptIK u =>
            refine hstep_same (m := kgModDrvKeygenKiM S ℓ P (.corruptIK u)) rfl rfl fun _ =>
              ptRel_get_bind ?_
            split_ifs
            · exact ptRel_pure _
            · obtain ⟨r, st', hki, hs', ho', hp'⟩ := pqxdhKeyIndImpl_corruptIK_det S P u kst
              exact ptRel_det_ki_mirror P (.corruptIK u) r hki
                (hp'.elim (fun h => by rw [h]) fun h => by
                  rw [h]
                  exact list_map_fst_eq _ _ fun ⟨_, _⟩ => by
                    dsimp only
                    split_ifs
                    all_goals rfl) (by rw [hs']) (by rw [ho'])
        | revealSessionKey sid =>
            obtain ⟨r, st', hki, hp', hs', ho'⟩ :=
              pqxdhKeyIndImpl_nonKey_det S P (.revealSessionKey sid) (Or.inr (Or.inl ⟨sid, rfl⟩)) kst
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.revealSessionKey sid)) rfl rfl fun _ =>
              ptRel_det_ki_mirror P (.revealSessionKey sid) r hki (by rw [hp']) (by rw [hs']) (by rw [ho'])
        | revealSpkSk u j =>
            obtain ⟨r, st', hki, hp', ho', hs'⟩ := pqxdhKeyIndImpl_revealSpkSk_det S P u j kst
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.revealSpkSk u j)) rfl rfl fun _ =>
              ptRel_det_ki_mirror P (.revealSpkSk u j) r hki (by rw [hp'])
                (hs'.elim (fun h => by rw [h]) fun h => by
                  rw [h]
                  exact list_map_fst_eq _ _ fun ⟨_, _⟩ => by
                    dsimp only
                    split_ifs
                    all_goals rfl) (by rw [ho'])
        | registerKey sk =>
            obtain ⟨r, st', hki, hp', hs', ho'⟩ :=
              pqxdhKeyIndImpl_nonKey_det S P (.registerKey sk) (Or.inr (Or.inr ⟨sk, rfl⟩)) kst
            exact hstep_same (m := kgModDrvKeygenKiM S ℓ P (.registerKey sk)) rfl rfl fun _ =>
              ptRel_det_ki_mirror P (.registerKey sk) r hki (by rw [hp']) (by rw [hs']) (by rw [ho'])
        | testSession sid =>
            exact hstep_same (m := pure SignalPqxdh.KeyIndResponse.noneResp) rfl rfl fun _ => ptRel_pure _
        | revealDhSecrets =>
            cases hndl with
            | false =>
                exact hstep_same (m := pure SignalPqxdh.KeyIndResponse.noneResp) rfl rfl fun _ => ptRel_pure _
            | true =>
                simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, kgModDrvImplFlag, kgLazyDrvImplFlag,
                  kgModDrvKeygenKiMFlag, kgLazyDrvKeygenKiMFlag, QueryImpl.mk_apply, ↓reduceIte, SignalPqxdh.pqxdhKeyIndImpl]
                exact hcont_k _ ds kst [] tapes pSpk pOpk hInv
      · cases t_ctl with
        | startDR sid =>
            exact hstep_same (m := kgModDrvKeygenStartM S ℓ X realPEParams P mode sid) rfl rfl
              (ptRel_start X realPEParams P mode sid ds kst)
      · exact hstep_same (m := kgModDrvSM S ℓ X realPEParams qep decT encT t_sm) rfl rfl
          (ptRel_sm X realPEParams decT encT t_sm ds kst)

private theorem hopA2_exp_core {Pt : Type} (hndl : Bool) (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S) (fresh : SignalPqxdh.KeyIndState S → Bool)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (WriterT.run do
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ←
          (((simulateQ (kgModDrvImplFlag hndl S ℓ X realPEParams P qep decT encT (fun _ _ _ _ _ => some b))
              A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
        if !fresh st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || kgModDriverSomeInstanceWon ds b)) =ᵈ
      (WriterT.run do
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ←
          (((simulateQ (kgLazyDrvImplFlag hndl S ℓ X realPEParams P qep decT encT (fun _ _ _ _ _ => some b))
              A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
        if !fresh st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || kgModDriverSomeInstanceWon ds b)) := by
  intro X P
  simp only [kgWriterT_run_bind, kgWriterT_run_liftM, bind_map_left, List.nil_append, Prod.mk.eta,
    show (fun x : Bool × List (BitVec 512) => x) = id from rfl, id_map]
  refine EvalDistEq.bind_right _ fun b => ?_
  have hempty : KgHopA2Inv S ({} : KgModDriverState S ℓ) (SignalPqxdh.KeyIndState.empty S true) [] [] [] := by
    refine ⟨rfl, List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [SignalPqxdh.KeyIndState.empty]
  have hcps := hopA2_cps hndl S ℓ qep hSetup decT encT (fun _ _ _ _ _ => some b)
    A.run {} (SignalPqxdh.KeyIndState.empty S true) [] [] [] hempty
    (fun (((b', ds), st), w) =>
      (if !fresh st then (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool)
       else pure (b' == b || kgModDriverSomeInstanceWon ds b)).run >>=
        pure ∘ fun x => (x.1, w ++ x.2))
    (fun (((b', ds), st), w) =>
      (if !fresh st then (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool)
       else pure (b' == b || kgModDriverSomeInstanceWon ds b)).run >>=
        pure ∘ fun x => (x.1, w ++ x.2))
    (fun _ ds' _ _ pt _ => by
      dsimp only
      rw [show kgModDriverSomeInstanceWon { ds' with prinTapes := pt } b =
        kgModDriverSomeInstanceWon ds' b from rfl])
  simp only [withBags, fillBagFn, pure_bind, patchDs, List.map_nil] at hcps
  simpa only [kgWriterT_run_bind, map_eq_bind_pure_comp] using hcps

theorem hopA2_modelCoinLogged_eq_lazyModelCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    keygenModelExpCoinLogged S ℓ qep decT encT A =ᵈ keygenLazyModelExpCoinLogged S ℓ qep decT encT A := by
  have h1 : ∀ b, kgModDrvImplFlag false S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b) =
      kgModDrvImpl S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
        (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b) :=
    fun _ => QueryImpl.ext fun t => cliGameImpl_eq_of_ki_eq t fun kq _ => by
      cases kq
      all_goals rfl
  have h2 : ∀ b, kgLazyDrvImplFlag false S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b) =
      kgLazyDrvImpl S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
        (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b) :=
    fun _ => QueryImpl.ext fun t => cliGameImpl_eq_of_ki_eq t fun kq _ => by
      cases kq
      all_goals rfl
  have h := hopA2_exp_core false S ℓ qep hSetup
    (allTestedSessionsFresh (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)) decT encT A
  simpa only [keygenModelExpCoinLogged, keygenLazyModelExpCoinLogged, h1, h2] using h

theorem hopA012_flagged_sendTapes_eq_lazyModelCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    (Prod.map id sendTapesOfInputs <$> cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen
      ℓ qep decT encT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$> keygenLazyModelExpCoinLogged S ℓ qep decT encT A) := by
  rw [hopA0_flagged_sendTapes_eq_cliCoinLogged]
  have h12 : keygenCliExpCoinLogged S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A =ᵈ
    keygenLazyModelExpCoinLogged S ℓ qep decT encT A :=
    (hopA1_cliCoinLogged_eq_modelCoinLogged S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir decT encT A).trans
      (hopA2_modelCoinLogged_eq_lazyModelCoinLogged S ℓ qep hSetup decT encT A)
  simpa only [map_eq_bind_pure_comp] using h12.bind_left (pure ∘ Prod.map id (List.map coinBytes))

/-! ## 4. HNDL extensions of Hop A0–A2 (`hndl = true`) -/

private def keygenDrvImplCoinLoggedHndl (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l CoinLogM) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l CoinLogM) +
    CryptoVerification.E2E.cliDrvKeygenHndlKiM S l P (cliKeygenRunCoinLogged run) +
    cliDrvCtlKeygenM S l P (cliKeygenRunCoinLogged run) mode +
    keygenDrvSMCoinLogged S l run qep decT encT (liftQueryImplStateT2 (n := CoinLogM) ext)

def keygenCliExpCoinLoggedHndl (S : SignalPqxdh.Setup) (run : CliRun)
    (M : CryptoVerification.E2E.MathPqxdhOracles)
    (W : CryptoVerification.E2E.PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (keygenDrvImplCoinLoggedHndl S l P run qep decT encT bhNoExtWithSpqr
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
    if !CryptoVerification.E2E.allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)

noncomputable def keygenModelExpCoinLoggedHndl {Pt : Type} (S : SignalPqxdh.Setup)
    (ℓ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (kgModDrvImplFlag true S ℓ X realPEParams P qep decT encT
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
    if !CryptoVerification.E2E.allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || kgModDriverSomeInstanceWon ds b)

@[expose] noncomputable def keygenLazyModelExpCoinLoggedHndl {Pt : Type} (S : SignalPqxdh.Setup)
    (ℓ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (kgLazyDrvImplFlag true S ℓ X realPEParams P qep decT encT
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
    if !CryptoVerification.E2E.allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || kgModDriverSomeInstanceWon ds b)

theorem hopA0_hndl_flagged_sendTapes_eq_cliCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (M : CryptoVerification.E2E.MathPqxdhOracles)
    (W : CryptoVerification.E2E.PEParamsWithKeygen) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    Prod.map id sendTapesOfInputs <$>
        Computational.Proofs.Hndl.CompCli.KeygenHndlOom.cliPqxdhHndlStdSmExpFlaggedWithKeygen
          S run M W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$>
        keygenCliExpCoinLoggedHndl S run M W ℓ qep decT encT A :=
  hopA0_flagged_core S (allTestedSessionsFreshHndl (modelPrimsWithKeygen M W))
    (fun b => cliDrvImplKeygenHndlStdSmM S ℓ
      (modelPrimsWithKeygen M W) (cliKeygenRunLogged run) qep decT encT
      (liftQueryImplStateT2 (n := KgLogM) bhNoExtWithSpqr) (fun _ _ _ _ _ => some b))
    (fun b => keygenDrvImplCoinLoggedHndl S ℓ (modelPrimsWithKeygen M W) run qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b))
    (fun b t => by
      by_cases hRev : t = .inl (.inl (.inr .revealDhSecrets))
      · subst hRev
        exact logEq2_lift_stateT (SignalPqxdh.pqxdhKeyIndImpl false S (modelPrimsWithKeygen M W) .revealDhSecrets)
      · have hL : cliDrvImplKeygenHndlStdSmM S ℓ
            (modelPrimsWithKeygen M W) (cliKeygenRunLogged run) qep decT encT
            (liftQueryImplStateT2 (n := KgLogM) (bhNoExtWithSpqr (M := KeygenCliDrvM S ℓ)))
            (fun _ _ _ _ _ => some b) t =
            cliDrvImplKeygenM S ℓ (modelPrimsWithKeygen M W) (cliKeygenRunLogged run) qep decT encT
            (liftQueryImplStateT2 (n := KgLogM) (bhNoExtWithSpqr (M := KeygenCliDrvM S ℓ)))
            (fun _ _ _ _ _ => some b) t :=
          cliGameImpl_eq_of_ki_eq t fun kq hkq => by
            cases kq with
            | revealDhSecrets => exact False.elim (hRev hkq)
            | _ => rfl
        have hR : keygenDrvImplCoinLoggedHndl S ℓ (modelPrimsWithKeygen M W) run qep decT encT
            bhNoExtWithSpqr (fun _ _ _ _ _ => some b) t =
            keygenDrvImplCoinLogged S ℓ (modelPrimsWithKeygen M W) run qep decT encT
            bhNoExtWithSpqr (fun _ _ _ _ _ => some b) t :=
          cliGameImpl_eq_of_ki_eq t fun kq hkq => by
            cases kq with
            | revealDhSecrets => exact False.elim (hRev hkq)
            | _ => rfl
        rw [hL, hR]
        exact kgMapLogS2_cliDrvImplKeygenM_eq S ℓ (modelPrimsWithKeygen M W) run qep decT encT
          bhNoExtWithSpqr (fun _ _ _ _ _ => some b) t) A

theorem hopA1_hndl_cliCoinLogged_eq_modelCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    keygenCliExpCoinLoggedHndl S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A =ᵈ
      keygenModelExpCoinLoggedHndl S ℓ qep decT encT A :=
  hopA1_exp_core S ℓ
    (allTestedSessionsFreshHndl (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (fun b => keygenDrvImplCoinLoggedHndl S ℓ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
      run₀ qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
    (fun b => kgModDrvImplFlag true S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b))
    (fun b t ds₁ kst₁ ds₂ kst₂ hRel _ cont₁ cont₂ hcont => by
      by_cases hRev : t = .inl (.inl (.inr .revealDhSecrets))
      · subst hRev
        have hKstEq : kst₁ = kst₂ := hRel.kstEq
        subst hKstEq
        simp only [keygenDrvImplCoinLoggedHndl, kgModDrvImplFlag, QueryImpl.add_apply_inl,
          QueryImpl.add_apply_inr, cliDrvKeygenHndlKiM,
          kgModDrvKeygenKiMFlag, QueryImpl.mk_apply, ↓reduceIte, SignalPqxdh.pqxdhKeyIndImpl]
        exact hcont _ ds₁ kst₁ ds₂ kst₁ [] hRel
      · have hL : keygenDrvImplCoinLoggedHndl S ℓ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
            run₀ qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b) t =
            keygenDrvImplCoinLogged S ℓ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
            run₀ qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b) t :=
          cliGameImpl_eq_of_ki_eq t fun kq hkq => by
            cases kq with
            | revealDhSecrets => exact False.elim (hRev hkq)
            | _ => rfl
        have hR : kgModDrvImplFlag true S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
            (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b) t =
            kgModDrvImpl S ℓ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams
            (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) qep decT encT (fun _ _ _ _ _ => some b) t :=
          cliGameImpl_eq_of_ki_eq t fun kq hkq => by
            cases kq with
            | revealDhSecrets => exact False.elim (hRev hkq)
            | _ => rfl
        rw [hL, hR]
        exact hopA1_step S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir decT encT (fun _ _ _ _ _ => some b)
          t ds₁ kst₁ ds₂ kst₂ hRel cont₁ cont₂ hcont) A

theorem hopA2_hndl_modelCoinLogged_eq_lazyModelCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    keygenModelExpCoinLoggedHndl S ℓ qep decT encT A =ᵈ
      keygenLazyModelExpCoinLoggedHndl S ℓ qep decT encT A :=
  hopA2_exp_core true S ℓ qep hSetup
    (allTestedSessionsFreshHndl
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)) decT encT A

theorem hopA012_hndl_flagged_sendTapes_eq_lazyModelCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6) (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) :
    (Prod.map id sendTapesOfInputs <$>
        Computational.Proofs.Hndl.CompCli.KeygenHndlOom.cliPqxdhHndlStdSmExpFlaggedWithKeygen
          S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        keygenLazyModelExpCoinLoggedHndl S ℓ qep decT encT A) := by
  rw [hopA0_hndl_flagged_sendTapes_eq_cliCoinLogged]
  have h12 : keygenCliExpCoinLoggedHndl S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A =ᵈ
      keygenLazyModelExpCoinLoggedHndl S ℓ qep decT encT A :=
    (hopA1_hndl_cliCoinLogged_eq_modelCoinLogged S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir decT encT A).trans
      (hopA2_hndl_modelCoinLogged_eq_lazyModelCoinLogged S ℓ qep hSetup decT encT A)
  simpa only [map_eq_bind_pure_comp] using h12.bind_left (pure ∘ Prod.map id (List.map coinBytes))

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
