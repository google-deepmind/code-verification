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
public import VCVio.EvalDist.EvalDistEq
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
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

open OracleComp OracleSpec
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey SignalMessage)
open _root_.CryptoGames.Ratchet (padOrTruncatePlain)
open _root_.CryptoGames.RFC7748 (x25519DecT x25519EncT)
open _root_.CryptoGames.SM (ConfigR GameState)
open _root_.CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1 (coinBytes coinBytes_length)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Fixed64Field encodeProto3Uint32Field
)
open CryptoVerification.E2E (
  BHDrvMode BinState Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  KeygenCliDriverState KeygenCliDrvM KeygenCliDrvMT KeygenCliInst KeygenCliPartyState
  ModelDriverInstanceMeta PEParams PreKeyBundleFields SMSchemeRM SetupMatchesKeygen
  allTestedSessionsFresh appendInitiateTape bhAlignTransForBob bhDecodePreKeyMsgE
  bhExpectedPreKeyMsg bhHdrOfPreKeyMsg bhIsBobRecvSMQuery bhNoExtWithSpqr
  bhPartneredInTransitA bhPartneredInnerBytes bhSmDefaultWithSpqr challRM cliCoinsTape?
  cliDrvCtlKeygenM cliDrvImplKeygenM cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenM
  cliGameDrSpec cliGameSmSpec cliGameSpec cliKeygenAfter cliKeygenAllPaths cliKeygenConfigSpkS
  cliKeygenDirInputs cliKeygenInitInp cliKeygenInitM cliKeygenInputs cliKeygenLenOk
  cliKeygenMapGameState cliKeygenPartyPaths cliKeygenReadBack cliKeygenReceiveM cliKeygenRecvInp
  cliKeygenRecvM cliKeygenRunLogged cliKeygenRunPure cliKeygenSchemeM cliKeygenSendInp
  cliKeygenSendM cliKeygenTapeLen cliOracleImplRM cliPqxdhExpFlaggedWithKeygen copyPublicBundle
  deliverRM djbKey encodeRecordUnderExtras injectRM keyPairOf keygenDirLookup
  keygenDriverSomeInstanceWon keygenDrvGuard keygenDrvInstClean keygenInstIkACorrupted
  keygenLe32ToBitVec32 keygenLe32ToUInt32 keygenMetaAfterSM keygenPartyAddress
  keygenPrivIdentitySk? keygenPrivLastResortKyberSk? keygenPrivOneTimePreKeySk?
  keygenPrivSignedPreKeySk? keygenPubIdentityKey? keygenPubLastResortKyber?
  keygenPubOneTimePreKey? keygenPubRegId? keygenPubSignedPreKey? kyberKey liftQueryImplStateT2
  liftStateT modelPrimsWithKeygen partyAddressName
  runCliKeygenDriverLogged smSchemeCoinLogged toU8 transmitRM u8Vec
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.SignalSession (
  Address CliRun CliSpecPqxdh CliSpecPqxdhKeygen DirReadEquiv FsReadEquiv Inputs InputsFsValid
  KeygenPublicDir NoFiles Outcome OutcomeDirReadEquiv PqKyberKey PqParty PqSignedKey PqStep
  PqxdhPartyInSpecDomain PublicBundle SameFiles addressFile baseKeysBytes baseKeysFile bundleDir
  cliProcessInputs coinsFile dirsFold encodeDir encodeDirForNoEmptyBaseKeys encodeKeygenOut
  encodeKeygenOutFor encodePublicDir fileCapBytes fileOfEntry filesFold filesOf fsView identityFile
  identityKeyPairFile initFsState_entries isBaseKeysPath isPublicPath keygenTapeLen
  kyberRecordBytes lastResortKyberPreKeyFile le32 msgTypePreKey msgTypeWhisper
  oneTimeKyberPreKeyFile oneTimePreKeyFile
  partyAddress partyDirs pqInitInputs pqInitModel pqKeygenExpectedOutcome pqKeygenInputs
  pqKeygenModel pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel
  pqxdhExpectedOutcome publicBundleOf publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile realPEParams realPEParamsWithKeygen registrationIdFile sessionFile
  signedPreKeyFile signedRecordBytes oneTimeRecordBytes stdioPaths textBytes
)
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open Computational.Proofs.LibsignalCli.CliCapsCompleteness (
  honest_send_ciphertext_le_stdinCap publicBundleOf_files_le_fileCap
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  CoinLogM cliPqExpProjCoinLogged sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil
)
open Computational.Proofs.LibsignalCli.Oom.Faithful (instLawfulMonadWriterTList)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  CliSpecDirReadEquivTotal WkgInstMeta WkgState bv256LowU32 clampScalar25519_32
  guardPromoteWkg keygenExtrasA keygenExtrasB rewrapSessionRecord
  rewrapSessionRecord_encodeRecordUnderExtras shiftBundleDown shiftBundleUp shiftHdrDown
  shiftHdrUp stepWkgMirrorNonInit translateKeyIndQDown translateKeyIndRUp wkgAdv wkgHandle
  wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.TapeCoupling (
  KeygenTapeParts clamping_invariance_realCrypto_xeddsa
  evalDist_splitKeygenTape_uniform sampleKeygenTapeParts splitKeygenTape
)
open Computational.Proofs.GameHop.Rnd (
  evalDistEq_uniformSample_bind_of_bijective evalDistEq_uniformSample_prod
)
open LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv (
  keygen_public_bundle_eq_publicBundleOf pqKeygenModel_inSpecDomain
)

/-! ## 1. Pure `filesOf`, `cliKeygenReadBack`, and the 9 `keygen` byte-reader lemmas -/

private theorem keygenLe32ToBitVec32_le32 (v : BitVec 32) :
    keygenLe32ToBitVec32 (le32 v) = some v := by
  unfold keygenLe32ToBitVec32 le32
  dsimp only
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem keygenLe32ToUInt32_le32 (v : BitVec 32) :
    keygenLe32ToUInt32 (le32 v) = some (UInt32.ofBitVec v) := by
  simp [keygenLe32ToUInt32, keygenLe32ToBitVec32_le32]

private theorem keygenDirLookup_eq_some_of_mem_nodup
    {dir : List (String × List (BitVec 8))} (hnd : (dir.map Prod.fst).Nodup)
    {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ dir) :
    keygenDirLookup dir p = some bs := by
  unfold keygenDirLookup
  have hrev : (dir.reverse.map Prod.fst).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
  have hmem' : (p, bs) ∈ dir.reverse := List.mem_reverse.mpr hmem
  generalize dir.reverse = l at hrev hmem'
  induction l with
  | nil => cases hmem'
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hrev
      rcases List.mem_cons.mp hmem' with rfl | htl
      · simp
      · have hne : (hd.1 == p) = false := by
          refine beq_eq_false_iff_ne.mpr fun h => ?_
          exact hrev.1 (List.mem_map.mpr ⟨(p, bs), htl, h.symm⟩)
        simp only [List.find?_cons, hne]
        exact ih hrev.2 htl

private theorem keygenDirLookup_cliKeygenReadBack_of_mem
    {paths : List String} (hnd : paths.Nodup)
    (fs : String → Option (List (BitVec 8))) {p : String} (hp : p ∈ paths) :
    keygenDirLookup (cliKeygenReadBack paths fs) p = fs p := by
  unfold cliKeygenReadBack keygenDirLookup
  have hrev_nd : paths.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hp_rev : p ∈ paths.reverse := List.mem_reverse.mpr hp
  rw [← List.filterMap_reverse]
  generalize paths.reverse = l at hrev_nd hp_rev
  induction l with
  | nil => cases hp_rev
  | cons q qs ih =>
      rw [List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hp_rev with rfl | hmem
      · cases hfq : fs p with
        | none =>
            simp only [List.filterMap_cons, hfq, Option.map_none]
            have hnot : ∀ e ∈ qs.filterMap (fun r => (fs r).map fun bs => (r, bs)), (e.1 == p) = false := by
              intro e he
              rw [List.mem_filterMap] at he
              rcases he with ⟨r, hr, hmap⟩
              cases hfr : fs r with
              | none => simp [hfr] at hmap
              | some bs =>
                  simp only [hfr, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  exact beq_eq_false_iff_ne.mpr fun h => hrev_nd.1 (h ▸ hr)
            have hfind : (qs.filterMap (fun r => (fs r).map fun bs => (r, bs))).find? (·.1 == p) = none := by
              rw [List.find?_eq_none]
              intro e he
              simp [hnot e he]
            simp [hfind]
        | some bs =>
            simp [hfq]
      · have hne : (q == p) = false := beq_eq_false_iff_ne.mpr fun h => hrev_nd.1 (h ▸ hmem)
        cases hfq : fs q with
        | none =>
            simp only [List.filterMap_cons, hfq, Option.map_none]
            exact ih hrev_nd.2 hmem
        | some bs =>
            simp only [List.filterMap_cons, hfq, Option.map_some, List.find?_cons, hne]
            exact ih hrev_nd.2 hmem

private theorem list_drop_append_eq_len {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).drop n = b := by
  subst h; simp

private theorem list_take_append_eq_len {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).take n = a := by
  subst h; simp

private theorem identityKeyPair_encode_form (pk : List.Vector (BitVec 8) 32)
    (sk : List.Vector (BitVec 8) 32) :
    IdentityKeyPairStructure.encode ⟨djbKey pk, sk.toList⟩ =
      [0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8] ++ sk.toList := by
  have hdjb : djbKey pk = 0x05#8 :: pk.toList := rfl
  have hdjb_ne : djbKey pk ≠ [] := by rw [hdjb]; simp
  have hdjb_len : (djbKey pk).length = 33 := by rw [hdjb]; simp
  have hsk_len : sk.toList.length = 32 := sk.2
  have hsk_ne : sk.toList ≠ [] := by intro h; rw [h] at hsk_len; cases hsk_len
  unfold IdentityKeyPairStructure.encode encodeProto3BytesField
  simp only [hdjb_ne, hsk_ne, ↓reduceIte, encodeBytesField, hdjb_len, hsk_len]
  have hk1 : encodeKey 1 .lengthDelimited = [0x0a#8] := by decide
  have hv33 : encodeVarint (BitVec.ofNat 64 33) = [0x21#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv32 : encodeVarint (BitVec.ofNat 64 32) = [0x20#8] := by decide
  rw [hdjb, hk1, hv33, hk2, hv32]
  simp [List.append_assoc]

private theorem signedPreKeyRecord_encode_form (C : Crypto) (priv : List.Vector (BitVec 8) 32)
    (sig : List.Vector (BitVec 8) 64) :
    signedRecordBytes C 1#32 ⟨priv, sig, 0#64⟩ =
      [0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ (keyPairOf C priv).publicKey.bytes.toList ++
        [0x1a#8, 0x20#8] ++ priv.toList ++ [0x22#8, 0x40#8] ++ sig.toList := by
  have h1ne : (1#32 : BitVec 32) ≠ 0 := by decide
  have hdjb_len : (0x05#8 :: (keyPairOf C priv).publicKey.bytes.toList).length = 33 := by simp
  have hsk_len : priv.toList.length = 32 := priv.2
  have hsig_len : sig.toList.length = 64 := sig.2
  have hsk_ne : priv.toList ≠ [] := by intro h; rw [h] at hsk_len; cases hsk_len
  have hsig_ne : sig.toList ≠ [] := by intro h; rw [h] at hsig_len; cases hsig_len
  unfold signedRecordBytes SignedPreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
  dsimp only [djbKey]
  simp only [h1ne, hsk_ne, hsig_ne, reduceCtorEq, ↓reduceIte,
    encodeUint32Field, encodeBytesField, hdjb_len, hsk_len, hsig_len]
  have hk1 : encodeKey 1 .varint = [0x08#8] := by decide
  have hv1 : encodeVarint ((1#32 : BitVec 32).setWidth 64) = [0x01#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv33 : encodeVarint (BitVec.ofNat 64 33) = [0x21#8] := by decide
  have hk3 : encodeKey 3 .lengthDelimited = [0x1a#8] := by decide
  have hv32 : encodeVarint (BitVec.ofNat 64 32) = [0x20#8] := by decide
  have hk4 : encodeKey 4 .lengthDelimited = [0x22#8] := by decide
  have hv64 : encodeVarint (BitVec.ofNat 64 64) = [0x40#8] := by decide
  rw [hk1, hv1, hk2, hv33, hk3, hv32, hk4, hv64]
  simp [List.append_assoc]

private theorem oneTimeRecord_encode_form (C : Crypto) (id : Nat) (h1 : 1 ≤ id) (hle : id ≤ 100)
    (sk : List.Vector (BitVec 8) 32) :
    oneTimeRecordBytes C (BitVec.ofNat 32 id) sk =
      [0x08#8, BitVec.ofNat 8 id, 0x12#8, 0x21#8, 0x05#8] ++
        (keyPairOf C sk).publicKey.bytes.toList ++ [0x1a#8, 0x20#8] ++ sk.toList := by
  have hne0 : BitVec.ofNat 32 id ≠ 0 := by
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega)] at hto
    change id = 0 at hto
    omega
  have hdjb_len : (0x05#8 :: (keyPairOf C sk).publicKey.bytes.toList).length = 33 := by simp
  have hsk_len : sk.toList.length = 32 := sk.2
  have hsk_ne : sk.toList ≠ [] := by intro h; rw [h] at hsk_len; cases hsk_len
  have hvar : encodeVarint ((BitVec.ofNat 32 id).setWidth 64) = [BitVec.ofNat 8 id] := by
    have hlt128 : ((BitVec.ofNat 32 id).setWidth 64).toNat < 128 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    unfold encodeVarint
    simp only [CryptoVerification.LibsignalProtoCodec.encodeVarintAux, hlt128, ↓reduceIte,
      List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold oneTimeRecordBytes PreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField
  dsimp only [djbKey]
  simp only [hne0, hsk_ne, reduceCtorEq, ↓reduceIte,
    encodeUint32Field, encodeBytesField, hdjb_len, hsk_len]
  have hk1 : encodeKey 1 .varint = [0x08#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv33 : encodeVarint (BitVec.ofNat 64 33) = [0x21#8] := by decide
  have hk3 : encodeKey 3 .lengthDelimited = [0x1a#8] := by decide
  have hv32 : encodeVarint (BitVec.ofNat 64 32) = [0x20#8] := by decide
  rw [hk1, hvar, hk2, hv33, hk3, hv32]
  simp [List.append_assoc]

private theorem kyberRecord_encode_form (pub : List.Vector (BitVec 8) 1568)
    (sec : List.Vector (BitVec 8) 3168) (sig : List.Vector (BitVec 8) 64) :
    kyberRecordBytes 1#32 ⟨pub, sec, sig, 0#64⟩ =
      [0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pub.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ sec.toList ++ [0x22#8, 0x40#8] ++ sig.toList := by
  have h1ne : (1#32 : BitVec 32) ≠ 0 := by decide
  have hkpub_len : (0x08#8 :: pub.toList).length = 1569 := by simp
  have hsec_len : (0x08#8 :: sec.toList).length = 3169 := by simp
  have hsig_len : sig.toList.length = 64 := sig.2
  have hsig_ne : sig.toList ≠ [] := by intro h; rw [h] at hsig_len; cases hsig_len
  unfold kyberRecordBytes SignedPreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
  dsimp only [kyberKey]
  simp only [h1ne, reduceCtorEq, hsig_ne, ↓reduceIte,
    encodeUint32Field, encodeBytesField, hkpub_len, hsec_len, hsig_len]
  have hk1 : encodeKey 1 .varint = [0x08#8] := by decide
  have hv1 : encodeVarint ((1#32 : BitVec 32).setWidth 64) = [0x01#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv1569 : encodeVarint (BitVec.ofNat 64 1569) = [0xa1#8, 0x0c#8] := by decide
  have hk3 : encodeKey 3 .lengthDelimited = [0x1a#8] := by decide
  have hv3169 : encodeVarint (BitVec.ofNat 64 3169) = [0xe1#8, 0x18#8] := by decide
  have hk4 : encodeKey 4 .lengthDelimited = [0x22#8] := by decide
  have hv64 : encodeVarint (BitVec.ofNat 64 64) = [0x40#8] := by decide
  rw [hk1, hv1, hk2, hv1569, hk3, hv3169, hk4, hv64]
  simp [List.append_assoc]

/-! ### 1b. Flat-leaf `filesOf`, path normalization, 9 byte readers, and `DirReadEquiv` bridges -/

private def kgRootNames : List String :=
  ["address", "identity-key-pair", "registration-id", "coins"]

private def kgSubDirs : List String :=
  ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "bundle"]

private def kgPubRootNames : List String :=
  ["identity-key", "registration-id"]

private def kgPubSubDirs : List String :=
  ["signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

private def IsKeygenFsKey (k : Arm64.FsPath) : Prop :=
  (∃ r, k = [r] ∧ r ∈ kgRootNames) ∨
  (∃ d a, k = [d, a] ∧ d ∈ kgSubDirs) ∨
  (∃ r, k = ["public", r] ∧ r ∈ kgPubRootNames) ∨
  (∃ d a, k = ["public", d, a] ∧ d ∈ kgPubSubDirs)

private theorem isKeygenFsKey_nonEmpty {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    k.isEmpty = false := by
  rcases hk with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl

private theorem isKeygenFsKey_not_stdio {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    k ∉ stdioPaths.map Arm64.normalizePath := by
  have hexp : stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by
    decide
  rw [hexp]
  rcases hk with ⟨r, rfl, hr⟩ | ⟨d, a, rfl, _⟩ | ⟨r, rfl, _⟩ | ⟨d, a, rfl, _⟩
  · revert r hr; decide
  · simp
  · simp
  · simp

private theorem kgRoot_not_sub {r : String} (hr : r ∈ kgRootNames) :
    r ∉ kgSubDirs ∧ r ≠ "public" := by
  revert r hr; decide

private theorem kgPubRoot_not_pubSub {r : String} (hr : r ∈ kgPubRootNames) :
    r ∉ kgPubSubDirs := by
  revert r hr; decide

private theorem isKeygenFsKey_not_dropLast_prefix {k₁ k₂ : Arm64.FsPath}
    (hk₁ : IsKeygenFsKey k₁) (hk₂ : IsKeygenFsKey k₂) :
    k₁ ∉ (Arm64.FsPath.nonEmptyPrefixes k₂).dropLast := by
  rcases hk₂ with ⟨r₂, rfl, _⟩ | ⟨d₂, a₂, rfl, hd₂⟩ | ⟨r₂, rfl, _⟩ | ⟨d₂, a₂, rfl, hd₂⟩
  · intro hm; cases hm
  · show k₁ ∉ [[d₂]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hk₁ with ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · intro h; injection h with h1; subst h1; exact (kgRoot_not_sub hr₁).1 hd₂
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  · show k₁ ∉ [["public"]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hk₁ with ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · intro h; injection h with h1; exact (kgRoot_not_sub hr₁).2 h1
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  · show k₁ ∉ [["public"], ["public", d₂]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hk₁ with ⟨r₁, rfl, hr₁⟩ | ⟨d₁, a₁, rfl, hd₁⟩ | ⟨r₁, rfl, hr₁⟩ | ⟨_, _, rfl, _⟩
    · rintro (h | h)
      · injection h with h1; exact (kgRoot_not_sub hr₁).2 h1
      · cases h
    · rintro (h | h)
      · cases h
      · injection h with h1 _; subst h1; exact absurd hd₁ (by decide)
    · rintro (h | h)
      · cases h
      · injection h with _ h2; injection h2 with h2; subst h2; exact kgPubRoot_not_pubSub hr₁ hd₂
    · rintro (h | h) <;> cases h

private theorem foldl_dir_entries_ne (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (hnin : k ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = fs.entries k := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons p ps ih =>
      have hne : k ≠ p := fun he => hnin (by rw [he]; exact List.Mem.head _)
      rw [List.foldl_cons, ih _ (fun hm => hnin (List.Mem.tail _ hm))]
      simp only [Arm64.FsState.setEntry, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

private theorem filesFold_entries_miss_kg (suf : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) (k : Arm64.FsPath) (hk : IsKeygenFsKey k)
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, k ≠ Arm64.normalizePath f.1) :
    (filesFold suf fs).entries k = fs.entries k := by
  induction suf generalizing fs with
  | nil => rfl
  | cons f rest ih =>
      rcases f with ⟨p, bs⟩
      have hp := hsuf (p, bs) (List.Mem.head _)
      have hne := hnin (p, bs) (List.Mem.head _)
      unfold filesFold at ih ⊢
      rw [List.foldl_cons,
        ih _ (fun x hx => hsuf x (List.Mem.tail _ hx)) (fun x hx => hnin x (List.Mem.tail _ hx))]
      simp only [Arm64.FsState.setFile, Arm64.FsState.setEntry, beq_false_of_ne hne,
        Bool.false_eq_true, ↓reduceIte]
      exact foldl_dir_entries_ne _ fs k (isKeygenFsKey_not_dropLast_prefix hk hp)

private theorem filesFold_entries_hit_kg (pre suf : List (String × List (BitVec 8)))
    (p : String) (bs : List (BitVec 8)) (fs : Arm64.FsState)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    (filesFold (pre ++ (p, bs) :: suf) fs).entries (Arm64.normalizePath p) = some (.file bs) := by
  unfold filesFold
  rw [List.foldl_append, List.foldl_cons]
  change (filesFold suf _).entries (Arm64.normalizePath p) = some (.file bs)
  rw [filesFold_entries_miss_kg suf _ (Arm64.normalizePath p) hp hsuf hnin]
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]

private theorem filesOf_eq_fileOfEntry_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p)) :
    filesOf files p = fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) := by
  unfold filesOf fsView
  simp only [isKeygenFsKey_not_stdio hp, ↓reduceIte]
  show fileOfEntry ((Arm64.Process.initFsState { files := files }).files p) = _
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, isKeygenFsKey_nonEmpty hp,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem filesOf_hit_kg (pre suf : List (String × List (BitVec 8)))
    (p : String) (bs : List (BitVec 8)) (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hsuf : ∀ f ∈ suf, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ suf, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (pre ++ (p, bs) :: suf) p = some bs := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesFold_entries_hit_kg pre suf p bs {} hp hsuf hnin]
  rfl

private theorem filesOf_miss_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf files p = none := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesFold_entries_miss_kg files {} _ hp hfiles hnin]
  exact NoFiles.base (Arm64.normalizePath p)

private theorem filesOf_append_kg_right (l₁ l₂ : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hl₂ : ∀ f ∈ l₂, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnin : ∀ f ∈ l₂, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf (l₁ ++ l₂) p = filesOf l₁ p := by
  rw [filesOf_eq_fileOfEntry_kg _ p hp, filesOf_eq_fileOfEntry_kg l₁ p hp]
  unfold filesFold
  rw [List.foldl_append]
  change fileOfEntry ((filesFold l₂ (filesFold l₁ {})).entries (Arm64.normalizePath p)) = _
  rw [filesFold_entries_miss_kg l₂ _ _ hp hl₂ hnin]
  rfl

private theorem filesOf_of_not_isKeygenFsKey (files : List (String × List (BitVec 8))) (p : String)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnot : ¬ IsKeygenFsKey (Arm64.normalizePath p)) :
    filesOf files p = none := by
  unfold filesOf fsView
  split
  · rfl
  · show fileOfEntry ((Arm64.Process.initFsState { files := files }).files p) = none
    simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
    split
    · rfl
    · change fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) = none
      suffices ∀ (fs : Arm64.FsState), fileOfEntry (fs.entries (Arm64.normalizePath p)) = none →
          fileOfEntry ((filesFold files fs).entries (Arm64.normalizePath p)) = none by
        exact this {} (NoFiles.base _)
      induction files with
      | nil => intro fs hfs; exact hfs
      | cons hd tl ih =>
          intro fs hfs
          unfold filesFold at ih ⊢
          rw [List.foldl_cons]
          apply ih (fun x hx => hfiles x (List.Mem.tail _ hx))
          have hne : Arm64.normalizePath p ≠ Arm64.normalizePath hd.1 :=
            fun h => hnot (h ▸ hfiles hd (List.Mem.head _))
          simp only [Arm64.FsState.setFile, Arm64.FsState.setEntry, beq_false_of_ne hne,
            Bool.false_eq_true, ↓reduceIte]
          suffices ∀ (prefs : List Arm64.FsPath) (acc : Arm64.FsState),
              fileOfEntry (acc.entries (Arm64.normalizePath p)) = none →
              fileOfEntry ((prefs.foldl (fun a pref => a.setEntry pref (some .dir)) acc).entries
                (Arm64.normalizePath p)) = none by
            exact this _ fs hfs
          intro prefs
          induction prefs with
          | nil => intro acc hacc; exact hacc
          | cons q qs ihp =>
              intro acc hacc
              rw [List.foldl_cons]
              apply ihp
              simp only [Arm64.FsState.setEntry]
              split
              · rfl
              · exact hacc

private theorem filesOf_eq_last_kg (files : List (String × List (BitVec 8))) (p : String)
    (hp : IsKeygenFsKey (Arm64.normalizePath p))
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1)) :
    filesOf files p = (files.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd := by
  induction files using List.reverseRecOn with
  | nil =>
      rw [filesOf_miss_kg [] p hp hfiles (by simp)]
      simp
  | append_singleton init e ih =>
      have hinit : ∀ f ∈ init, IsKeygenFsKey (Arm64.normalizePath f.1) :=
        fun f hf => hfiles f (List.mem_append_left _ hf)
      have he : IsKeygenFsKey (Arm64.normalizePath e.1) :=
        hfiles e (List.mem_append_right _ (List.Mem.head _))
      by_cases heq : Arm64.normalizePath e.1 = Arm64.normalizePath p
      · have h1 : filesOf (init ++ [e]) p = some e.2 := by
          rw [filesOf_eq_fileOfEntry_kg _ p hp]
          unfold filesFold
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [Arm64.FsState.setFile, Arm64.FsState.setEntry, heq, fileOfEntry]
        rw [h1]
        simp [List.reverse_append, heq]
      · have h1 : filesOf (init ++ [e]) p = filesOf init p :=
          filesOf_append_kg_right init [e] p hp (by intro f hf; cases List.mem_singleton.mp hf; exact he)
            (by intro f hf; cases List.mem_singleton.mp hf; exact Ne.symm heq)
        rw [h1, ih hinit]
        simp [List.reverse_append, beq_false_of_ne heq]

/-! ### Path normalization helpers for `keygen` paths -/

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using
    congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    Arm64.splitSlash.go cur (c :: cs) = Arm64.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold Arm64.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq; injection heq with hc' _; exact absurd hc' hc
  · rename_i c' cs' _ heq; injection heq with h1 h2; subst h1 h2; rfl

private theorem splitSlash_go_slash (cur cs : List Char) :
    Arm64.splitSlash.go cur ('/' :: cs) = String.ofList cur.reverse :: Arm64.splitSlash.go [] cs := by
  conv_lhs => unfold Arm64.splitSlash.go
  rfl

private theorem splitSlash_go_prefix (cur pref rest : List Char) (h : ∀ c ∈ pref, c ≠ '/') :
    Arm64.splitSlash.go cur (pref ++ rest) = Arm64.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c tl ih =>
      rw [List.cons_append, splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
        ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    Arm64.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [Arm64.splitSlash.go]
  | cons c tl ih =>
      rw [splitSlash_go_cons_ne cur tl (h c List.mem_cons_self),
        ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
      simp [List.reverse_cons, List.append_assoc]

private theorem toString_nat_chars_ne_slash_dot (a : Nat) :
    (∀ c ∈ (toString a).toList, c ≠ '/') ∧ (toString a).isEmpty = false ∧ toString a ≠ "." := by
  have hl : (toString a).toList = Nat.toDigits 10 a := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hc)
  have hne_nil : (toString a).toList ≠ [] := hl ▸ Nat.toDigits_ne_nil
  refine ⟨?_, ?_, ?_⟩
  · intro c hc heq; have hd := hdig c hc; subst heq; exact absurd hd (by decide)
  · cases h : (toString a).isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h; exact absurd (congrArg String.toList h) hne_nil
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    exact absurd (hdig '.' hdot) (by decide)

private theorem norm_twoSeg_nat (dir : String)
    (hd_slash : ∀ c ∈ dir.toList, c ≠ '/') (hd_keep : (!dir.isEmpty && dir != ".") = true)
    (a : Nat) :
    Arm64.normalizePath (dir ++ "/" ++ toString a) = [dir, toString a] := by
  obtain ⟨hslash, hempty, hdot⟩ := toString_nat_chars_ne_slash_dot a
  have hgo : Arm64.splitSlash (dir ++ "/" ++ toString a) = [dir, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hsl : "/".toList = ['/'] := by decide
    rw [hsl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  have hndot : (toString a != ".") = true := by rw [bne_iff_ne]; exact hdot
  simp only [List.filter_cons, List.filter_nil, hd_keep, hempty, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem norm_pubSub_nat (sub : String)
    (hs_slash : ∀ c ∈ sub.toList, c ≠ '/') (hs_keep : (!sub.isEmpty && sub != ".") = true)
    (a : Nat) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
  obtain ⟨hslash, hempty, hdot⟩ := toString_nat_chars_ne_slash_dot a
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl : "/".toList = ['/'] := by decide
    rw [hpub, hsl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (by decide), splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hs_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  have hpub_keep : (!"public".isEmpty && "public" != ".") = true := by decide
  have hndot : (toString a != ".") = true := by rw [bne_iff_ne]; exact hdot
  simp only [List.filter_cons, List.filter_nil, hpub_keep, hs_keep, hempty, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem norm_baseKeys_nat (a : Nat) :
    Arm64.normalizePath ("last-resort-kyber-pre-keys/" ++ toString a ++ ".base-keys") =
      ["last-resort-kyber-pre-keys", toString a ++ ".base-keys"] := by
  obtain ⟨hslash, _, _⟩ := toString_nat_chars_ne_slash_dot a
  have hsuf_slash : ∀ c ∈ (toString a ++ ".base-keys").toList, c ≠ '/' := by
    intro c hc
    rw [String.toList_append] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hslash c h1
    · clear hslash hc; revert c h2; decide
  have hgo : Arm64.splitSlash ("last-resort-kyber-pre-keys/" ++ toString a ++ ".base-keys") =
      ["last-resort-kyber-pre-keys", toString a ++ ".base-keys"] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hpre : "last-resort-kyber-pre-keys/".toList =
        "last-resort-kyber-pre-keys".toList ++ ['/'] := by decide
    rw [hpre]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "last-resort-kyber-pre-keys".toList _ (by decide),
      splitSlash_go_slash]
    have heq : (toString a).toList ++ ".base-keys".toList = (toString a ++ ".base-keys").toList :=
      String.toList_append.symm
    rw [heq, splitSlash_go_no_slash [] _ hsuf_slash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  have hd_keep : (!"last-resort-kyber-pre-keys".isEmpty &&
      "last-resort-kyber-pre-keys" != ".") = true := by decide
  have hne_emp : (toString a ++ ".base-keys").isEmpty = false := by
    cases h : (toString a ++ ".base-keys").isEmpty
    · rfl
    · rw [String.isEmpty_iff] at h
      have hlen := congrArg (fun s => s.toList.length) h
      simp [String.toList_append] at hlen
  have hne_dot : (toString a ++ ".base-keys" != ".") = true := by
    rw [bne_iff_ne]
    intro h
    have hlen := congrArg (fun s => s.toList.length) h
    have h1 : ".".toList.length = 1 := by decide
    have h2 : ".base-keys".toList.length = 10 := by decide
    rw [String.toList_append, List.length_append, h1, h2] at hlen
    omega
  simp only [List.filter_cons, List.filter_nil, hd_keep, hne_emp, hne_dot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

theorem norm_addressFile : Arm64.normalizePath addressFile = ["address"] := by decide
private theorem norm_identityKeyPairFile : Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by decide
private theorem norm_registrationIdFile : Arm64.normalizePath registrationIdFile = ["registration-id"] := by decide
private theorem norm_coinsFile : Arm64.normalizePath coinsFile = ["coins"] := by decide
private theorem norm_publicIdentityKeyFile : Arm64.normalizePath publicIdentityKeyFile = ["public", "identity-key"] := by decide
private theorem norm_publicRegistrationIdFile : Arm64.normalizePath publicRegistrationIdFile = ["public", "registration-id"] := by decide
private theorem norm_identityFile_party (P : Party) :
    Arm64.normalizePath (identityFile (partyAddressName P)) = ["identities", partyAddressName P] := by
  cases P <;> decide
private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  have h1 : "1".toList = ['1'] := by decide
  have hd1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl
  simp [h1, hd1]

private theorem partyAddress_text (P : Party) :
    (partyAddress P).text = match P with
      | .A => "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
      | .B => "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
  have hrepr1 : Nat.repr 1 = "1" := toString_one
  cases P <;> simp [partyAddress, Address.text, partyAddressName, hrepr1]

private theorem norm_sessionFile_party (P : Party) :
    Arm64.normalizePath (sessionFile (partyAddress P)) = ["sessions", (partyAddress P).text] := by
  unfold sessionFile
  rw [partyAddress_text]
  cases P <;> decide
private theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
  have h : signedPreKeyFile i = "signed-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "signed-pre-keys" (by decide) (by decide) i.toNat
private theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
  have h : oneTimePreKeyFile i = "one-time-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "one-time-pre-keys" (by decide) (by decide) i.toNat
private theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) = ["one-time-kyber-pre-keys", toString i.toNat] := by
  have h : oneTimeKyberPreKeyFile i = "one-time-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "one-time-kyber-pre-keys" (by decide) (by decide) i.toNat
private theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) = ["last-resort-kyber-pre-keys", toString i.toNat] := by
  have h : lastResortKyberPreKeyFile i = "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_twoSeg_nat "last-resort-kyber-pre-keys" (by decide) (by decide) i.toNat
theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) = ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  have h : baseKeysFile i = "last-resort-kyber-pre-keys/" ++ toString i.toNat ++ ".base-keys" := by
    unfold baseKeysFile; simp [String.append_assoc]
  rw [h]; exact norm_baseKeys_nat i.toNat
private theorem norm_publicSignedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicSignedPreKeyFile i) = ["public", "signed-pre-keys", toString i.toNat] := by
  have h : publicSignedPreKeyFile i = "public/" ++ "signed-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "signed-pre-keys" (by decide) (by decide) i.toNat
private theorem norm_publicOneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicOneTimePreKeyFile i) = ["public", "one-time-pre-keys", toString i.toNat] := by
  have h : publicOneTimePreKeyFile i = "public/" ++ "one-time-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "one-time-pre-keys" (by decide) (by decide) i.toNat
private theorem norm_publicOneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicOneTimeKyberPreKeyFile i) =
      ["public", "one-time-kyber-pre-keys", toString i.toNat] := by
  have h : publicOneTimeKyberPreKeyFile i =
      "public/" ++ "one-time-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "one-time-kyber-pre-keys" (by decide) (by decide) i.toNat
private theorem norm_publicLastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (publicLastResortKyberPreKeyFile i) =
      ["public", "last-resort-kyber-pre-keys", toString i.toNat] := by
  have h : publicLastResortKyberPreKeyFile i =
      "public/" ++ "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat := rfl
  rw [h]; exact norm_pubSub_nat "last-resort-kyber-pre-keys" (by decide) (by decide) i.toNat

private theorem toString_ne_baseKeys (a b : Nat) : toString a ≠ toString b ++ ".base-keys" := by
  intro h
  have hl := congrArg String.toList h
  have hdig : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hdot : '.' ∈ (toString b ++ ".base-keys").toList := by
    rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  exact absurd (hdig '.' (hl ▸ hdot)) (by decide)

private theorem isKeygenFsKey_encodeDir (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDir W st, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inl ⟨"identity-key-pair", norm_identityKeyPairFile, by decide⟩
    · exact Or.inl ⟨"registration-id", norm_registrationIdFile, by decide⟩
  · cases hp : st.peerId <;> simp [hp] at h2
    subst h2
    exact Or.inr (Or.inl ⟨"identities", partyAddressName st.party.other,
      norm_identityFile_party st.party.other, by decide⟩)
  · cases hs : st.session <;> simp [hs] at h3
    subst h3
    exact Or.inr (Or.inl ⟨"sessions", (partyAddress st.party.other).text,
      norm_sessionFile_party st.party.other, by decide⟩)
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"signed-pre-keys", toString i.toNat, norm_signedPreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-pre-keys", toString i.toNat, norm_oneTimePreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-kyber-pre-keys", toString i.toNat,
      norm_oneTimeKyberPreKeyFile i, by decide⟩)
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat,
        norm_lastResortKyberPreKeyFile i, by decide⟩)
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys",
        norm_baseKeysFile i, by decide⟩)

private theorem isKeygenFsKey_encodeDirForNoEmptyBaseKeys (W : PEParams) (addr : Address) (st : PqParty) :
    ∀ f ∈ encodeDirForNoEmptyBaseKeys W addr st, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeDirForNoEmptyBaseKeys at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inl ⟨"identity-key-pair", norm_identityKeyPairFile, by decide⟩
    · exact Or.inl ⟨"registration-id", norm_registrationIdFile, by decide⟩
  · cases hp : st.peerId <;> simp [hp] at h2
    subst h2
    exact Or.inr (Or.inl ⟨"identities", partyAddressName st.party.other,
      norm_identityFile_party st.party.other, by decide⟩)
  · cases hs : st.session <;> simp [hs] at h3
    subst h3
    exact Or.inr (Or.inl ⟨"sessions", (partyAddress st.party.other).text,
      norm_sessionFile_party st.party.other, by decide⟩)
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"signed-pre-keys", toString i.toNat, norm_signedPreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-pre-keys", toString i.toNat, norm_oneTimePreKeyFile i, by decide⟩)
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-kyber-pre-keys", toString i.toNat,
      norm_oneTimeKyberPreKeyFile i, by decide⟩)
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, _, seen⟩, _, rfl⟩
    simp only [List.mem_cons] at hfl
    rcases hfl with rfl | htail
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat,
        norm_lastResortKyberPreKeyFile i, by decide⟩)
    · split_ifs at htail with hse
      · cases htail
      · simp only [List.mem_singleton] at htail; subst htail
        exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys",
          norm_baseKeysFile i, by decide⟩)

private theorem isKeygenFsKey_encodePublicDir (pub : KeygenPublicDir) :
    ∀ f ∈ encodePublicDir pub, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodePublicDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((h1 | h2) | h3)
  · rcases h1 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨"identity-key", norm_publicIdentityKeyFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨"registration-id", norm_publicRegistrationIdFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"signed-pre-keys", toString pub.signedPreKey.1.toNat,
        norm_publicSignedPreKeyFile _, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"last-resort-kyber-pre-keys", toString pub.lastResort.1.toNat,
        norm_publicLastResortKyberPreKeyFile _, by decide⟩))
  · rcases List.mem_map.mp h2 with ⟨⟨i, _⟩, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-pre-keys", toString i.toNat,
      norm_publicOneTimePreKeyFile i, by decide⟩))
  · rcases List.mem_map.mp h3 with ⟨⟨i, _, _⟩, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-kyber-pre-keys", toString i.toNat,
      norm_publicOneTimeKyberPreKeyFile i, by decide⟩))

private theorem isKeygenFsKey_encodeKeygenOut (W : PEParams) (st : PqParty) (pub : KeygenPublicDir)
    (coins : List (BitVec 8)) :
    ∀ f ∈ encodeKeygenOut W st pub coins, IsKeygenFsKey (Arm64.normalizePath f.1) := by
  intro f hf
  unfold encodeKeygenOut encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | h2) | h3
  · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  · exact isKeygenFsKey_encodeDirForNoEmptyBaseKeys W _ st f h2
  · exact isKeygenFsKey_encodePublicDir pub f h3

private theorem isKeygenFsKey_cliKeygenAllPaths (n : Nat) :
    ∀ p ∈ cliKeygenAllPaths n, IsKeygenFsKey (Arm64.normalizePath p) := by
  intro p hp
  unfold cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inl ⟨"identity-key-pair", norm_identityKeyPairFile, by decide⟩
    · exact Or.inl ⟨"registration-id", norm_registrationIdFile, by decide⟩
    · exact Or.inr (Or.inl ⟨"signed-pre-keys", toString (1#32 : BitVec 32).toNat,
        norm_signedPreKeyFile 1#32, by decide⟩)
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString (1#32 : BitVec 32).toNat,
        norm_lastResortKyberPreKeyFile 1#32, by decide⟩)
    · exact Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys",
        toString (1#32 : BitVec 32).toNat ++ ".base-keys", norm_baseKeysFile 1#32, by decide⟩)
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-pre-keys", _, norm_oneTimePreKeyFile _, by decide⟩)
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inl ⟨"one-time-kyber-pre-keys", _, norm_oneTimeKyberPreKeyFile _, by decide⟩)
  · rcases h4 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨"identity-key", norm_publicIdentityKeyFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨"registration-id", norm_publicRegistrationIdFile, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"signed-pre-keys", _, norm_publicSignedPreKeyFile 1#32, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨"last-resort-kyber-pre-keys", _,
        norm_publicLastResortKyberPreKeyFile 1#32, by decide⟩))
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-pre-keys", _, norm_publicOneTimePreKeyFile _, by decide⟩))
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨"one-time-kyber-pre-keys", _,
      norm_publicOneTimeKyberPreKeyFile _, by decide⟩))

private theorem isKeygenFsKey_cliKeygenPartyPaths (P : Party) (n : Nat) :
    ∀ p ∈ cliKeygenPartyPaths P n, IsKeygenFsKey (Arm64.normalizePath p) := by
  intro p hp
  unfold cliKeygenPartyPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | h3
  · exact Or.inr (Or.inl ⟨"identities", partyAddressName P.other,
      norm_identityFile_party P.other, by decide⟩)
  · exact Or.inr (Or.inl ⟨"sessions", (partyAddress P.other).text,
      norm_sessionFile_party P.other, by decide⟩)
  · exact isKeygenFsKey_cliKeygenAllPaths n p h3

private theorem cliKeygenAllPaths_norm_nodup {n : Nat} (hn : n ≤ 100) :
    ((cliKeygenAllPaths n).map Arm64.normalizePath).Nodup := by
  have hnd_append : ∀ {α : Type} (l₁ l₂ : List α),
      l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := fun l₁ l₂ h1 h2 hd =>
    List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
  have h1 : ([addressFile, identityKeyPairFile, registrationIdFile,
      signedPreKeyFile 1#32, lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32].map
      Arm64.normalizePath).Nodup := by
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
      norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
      norm_baseKeysFile, h1n, toString_one]
    decide
  have h2 : (((List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_oneTimePreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  have h3 : (((List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  have h4 : ([publicIdentityKeyFile, publicRegistrationIdFile,
      publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32].map
      Arm64.normalizePath).Nodup := by
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
      norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
      norm_publicLastResortKyberPreKeyFile, h1n, toString_one]
    decide
  have h5 : (((List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_publicOneTimePreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  have h6 : (((List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, norm_publicOneTimeKyberPreKeyFile, List.cons.injEq, true_and,
      and_true] at heq
    have hto := toString_nat_inj heq
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  unfold cliKeygenAllPaths
  simp only [List.map_append]
  refine hnd_append _ _ (hnd_append _ _ (hnd_append _ _ (hnd_append _ _ (hnd_append _ _ h1 h2 ?_) h3 ?_) h4 ?_) h5 ?_) h6 ?_
  · intro x hx hmem
    rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hx
    simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
      norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
      norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h <;> simp at h
  · intro x hx hmem
    rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with h | h | h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hj; simp at hj
  · intro x hx hmem
    simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
      norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
      norm_publicLastResortKyberPreKeyFile, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [List.mem_append] at hx
    rcases hx with (hx1 | hx2) | hx3
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hmem with h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, rfl⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hmem
      rcases hmem with h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx3; rcases hx3 with ⟨j, _, rfl⟩
      simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile] at hmem
      rcases hmem with h | h | h | h <;> simp at h
  · intro x hx hmem
    rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_publicOneTimePreKeyFile, List.mem_append] at hx
    rcases hx with ((hx1 | hx2) | hx3) | hx4
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with h | h | h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hj; simp at hj
    · rw [List.map_map, List.mem_map] at hx3; rcases hx3 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile] at hj; simp at hj
    · simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
        norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile, List.mem_cons, List.not_mem_nil, or_false] at hx4
      rcases hx4 with h | h | h | h <;> simp at h
  · intro x hx hmem
    rw [List.map_map, List.mem_map] at hmem; rcases hmem with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, norm_publicOneTimeKyberPreKeyFile, List.mem_append] at hx
    rcases hx with (((hx1 | hx2) | hx3) | hx4) | hx5
    · simp only [List.map_cons, List.map_nil, norm_addressFile, norm_identityKeyPairFile,
        norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
        norm_baseKeysFile, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with h | h | h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx2; rcases hx2 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimePreKeyFile] at hj; simp at hj
    · rw [List.map_map, List.mem_map] at hx3; rcases hx3 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_oneTimeKyberPreKeyFile] at hj; simp at hj
    · simp only [List.map_cons, List.map_nil, norm_publicIdentityKeyFile,
        norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile, List.mem_cons, List.not_mem_nil, or_false] at hx4
      rcases hx4 with h | h | h | h <;> simp at h
    · rw [List.map_map, List.mem_map] at hx5; rcases hx5 with ⟨j, _, hj⟩
      simp only [Function.comp_apply, norm_publicOneTimePreKeyFile] at hj; simp at hj

private theorem cliKeygenAllPaths_nodup {n : Nat} (hn : n ≤ 100) :
    (cliKeygenAllPaths n).Nodup :=
  List.Nodup.of_map Arm64.normalizePath (cliKeygenAllPaths_norm_nodup hn)

private theorem cliKeygenPartyPaths_norm_nodup (P : Party) {n : Nat} (hn : n ≤ 100) :
    ((cliKeygenPartyPaths P n).map Arm64.normalizePath).Nodup := by
  unfold cliKeygenPartyPaths
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, cliKeygenAllPaths_norm_nodup hn, ?_⟩
  · simp only [List.map_cons, List.map_nil, norm_identityFile_party,
      show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party,
      partyAddress_text]
    cases P <;> decide
  · intro a ha b hb hab
    subst hab
    simp only [List.map_cons, List.map_nil, norm_identityFile_party,
      show keygenPartyAddress P.other = partyAddress P.other from rfl, norm_sessionFile_party,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [List.mem_map] at hb
    rcases hb with ⟨q, hq, hqeq⟩
    unfold cliKeygenAllPaths at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
          norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hqeq <;>
        rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
      rw [norm_oneTimePreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
      rw [norm_oneTimeKyberPreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases h4 with rfl | rfl | rfl | rfl <;>
        simp only [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
          norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hqeq <;>
        rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
      rw [norm_publicOneTimePreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq
    · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
      rw [norm_publicOneTimeKyberPreKeyFile] at hqeq; rcases ha with h | h <;> rw [h] at hqeq <;> simp at hqeq

private theorem filesOf_cliKeygenReadBack_of_norm_nodup {paths : List String}
    (hnd : (paths.map Arm64.normalizePath).Nodup)
    (hkeys : ∀ p ∈ paths, IsKeygenFsKey (Arm64.normalizePath p))
    (fs : String → Option (List (BitVec 8))) (p : String) :
    filesOf (cliKeygenReadBack paths fs) p =
      match paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
      | some q => fs q
      | none => none := by
  have hrb_keys : ∀ f ∈ cliKeygenReadBack paths fs, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rw [cliKeygenReadBack, List.mem_filterMap] at hf
    rcases hf with ⟨q, hq, hmap⟩
    cases hfq : fs q with
    | none => simp [hfq] at hmap
    | some bs =>
        simp only [hfq, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact hkeys q hq
  by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hpk hrb_keys]
    unfold cliKeygenReadBack
    rw [← List.filterMap_reverse]
    have hrev_nd : (paths.reverse.map Arm64.normalizePath).Nodup := by
      simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
    have hfind_rev :
        paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) =
        paths.reverse.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) := by
      clear hrb_keys hkeys hpk
      induction paths with
      | nil => simp
      | cons hd tl ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          simp only [List.find?_cons, List.reverse_cons, List.find?_append]
          by_cases heq : Arm64.normalizePath hd == Arm64.normalizePath p
          · simp only [heq]
            have hnone : tl.reverse.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) = none := by
              rw [List.find?_eq_none]
              intro q hq
              have hqt : q ∈ tl := List.mem_reverse.mp hq
              intro hqp
              have h1 := eq_of_beq heq
              have h2 := eq_of_beq hqp
              exact hnd.1 (List.mem_map.mpr ⟨q, hqt, h2.trans h1.symm⟩)
            rw [hnone]
            simp
          · simp only [heq]
            have ih' := ih hnd.2 (by simpa [List.map_reverse] using List.nodup_reverse.mpr hnd.2)
            rw [ih']
            cases htf : tl.reverse.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) <;>
              simp
    rw [hfind_rev]
    generalize paths.reverse = l at hrev_nd
    clear hnd hkeys hrb_keys hfind_rev
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons] at hrev_nd
        by_cases heq : Arm64.normalizePath hd == Arm64.normalizePath p
        · simp only [List.find?_cons, heq]
          cases hfh : fs hd with
          | some bs => simp [hfh, heq]
          | none =>
              simp only [List.filterMap_cons, hfh, Option.map_none]
              have hnone : (tl.filterMap (fun q => (fs q).map fun bs => (q, bs))).find?
                  (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none := by
                rw [List.find?_eq_none]
                intro e he hmatch
                rw [List.mem_filterMap] at he
                rcases he with ⟨q, hq, hmap⟩
                cases hfq : fs q with
                | none => simp [hfq] at hmap
                | some bs =>
                    simp only [hfq, Option.map_some, Option.some.injEq] at hmap
                    subst hmap
                    have h1 := eq_of_beq heq
                    have h2 := eq_of_beq hmatch
                    exact hrev_nd.1 (List.mem_map.mpr ⟨q, hq, h2.trans h1.symm⟩)
              simp [hnone]
        · simp only [List.find?_cons, heq]
          cases hfh : fs hd with
          | none => simp only [List.filterMap_cons, hfh, Option.map_none]; exact ih hrev_nd.2
          | some bs => simp only [List.filterMap_cons, hfh, Option.map_some, List.find?_cons, heq]; exact ih hrev_nd.2
  · rw [filesOf_of_not_isKeygenFsKey _ p hrb_keys hpk]
    have hnone : paths.find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) = none := by
      rw [List.find?_eq_none]
      intro q hq hmatch
      exact hpk (eq_of_beq hmatch ▸ hkeys q hq)
    simp [hnone]

/-! ### 1c. `encodeKeygenOut` lookup, the 9 `keygen` byte readers, and `copyPublicBundle` -/

private theorem filesOf_mem_of_norm_nodup {files : List (String × List (BitVec 8))}
    (hkeys : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnd : (files.map (fun f => Arm64.normalizePath f.1)).Nodup)
    {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ files) :
    filesOf files p = some bs := by
  have hp := hkeys (p, bs) hmem
  rw [filesOf_eq_last_kg files p hp hkeys]
  have hrev_nd : (files.reverse.map (fun f => Arm64.normalizePath f.1)).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
  have hrev_mem : (p, bs) ∈ files.reverse := List.mem_reverse.mpr hmem
  generalize files.reverse = l at hrev_nd hrev_mem
  induction l with
  | nil => cases hrev_mem
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hrev_mem with rfl | htl
      · simp
      · have hne : (Arm64.normalizePath hd.1 == Arm64.normalizePath p) = false :=
          beq_eq_false_iff_ne.mpr fun h =>
            hrev_nd.1 (List.mem_map.mpr ⟨(p, bs), htl, h.symm⟩)
        simp only [List.find?_cons, hne]
        exact ih hrev_nd.2 htl

private theorem encodeKeygenOut_paths_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    (encodeKeygenOut W r.1 r.2 t.toList).map Prod.fst =
      [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) := by
  unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
    encodePublicDir
  simp [List.map_map, Function.comp_def, List.append_assoc]

private theorem encodeKeygenOut_norm_nodup (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    ((encodeKeygenOut W r.1 r.2 t.toList).map (fun f => Arm64.normalizePath f.1)).Nodup := by
  dsimp only
  have hmap : (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
      (pqKeygenModel W xeddsaSign P n t).2 t.toList).map (fun f => Arm64.normalizePath f.1) =
      ((encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
        (pqKeygenModel W xeddsaSign P n t).2 t.toList).map Prod.fst).map Arm64.normalizePath := by
    rw [List.map_map]; rfl
  rw [hmap, encodeKeygenOut_paths_eq]
  have hall := cliKeygenAllPaths_norm_nodup hn
  have hsub : (([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup := by
    have hperm :
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
           publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).Sublist
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
           publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
           publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _
          (List.Sublist.append_left
            (List.Sublist.append_left
              (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _) _))))
    have hperm2 :
        List.Perm
          ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
            (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
            (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
            [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
             publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
             publicLastResortKyberPreKeyFile 1#32] ++
            (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
            (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
          (cliKeygenAllPaths n) := by
      unfold cliKeygenAllPaths
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
      have hcomm := List.perm_append_comm
        (l₁ := (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        (l₂ := [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32])
      simpa [List.append_assoc] using List.Perm.append_right
        ([publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
          publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        hcomm
    exact (hperm.map Arm64.normalizePath).nodup ((hperm2.map Arm64.normalizePath).nodup_iff.mpr hall)
  change (Arm64.normalizePath coinsFile ::
    ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
       publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
      (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).map
      Arm64.normalizePath).Nodup
  rw [List.nodup_cons]
  refine ⟨?_, hsub⟩
  rw [norm_coinsFile, List.mem_map]
  rintro ⟨q, hq, hqeq⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rcases h1 with rfl | rfl | rfl | rfl <;>
      simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
        norm_signedPreKeyFile] at hqeq
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hqeq
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hqeq
  · rcases h4 with rfl | rfl | rfl | rfl | rfl <;>
      simp [norm_lastResortKyberPreKeyFile, norm_publicIdentityKeyFile,
        norm_publicRegistrationIdFile, norm_publicSignedPreKeyFile,
        norm_publicLastResortKyberPreKeyFile] at hqeq
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [norm_publicOneTimePreKeyFile] at hqeq
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile] at hqeq

private theorem keygenDirLookup_readBack_encodeKeygenOut (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {p : String} {bs : List (BitVec 8)}
    (hp_all : p ∈ cliKeygenAllPaths n)
    (hmem : (p, bs) ∈ encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
      (pqKeygenModel W xeddsaSign P n t).2 t.toList) :
    keygenDirLookup
      (cliKeygenReadBack (cliKeygenAllPaths n)
        (filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
          (pqKeygenModel W xeddsaSign P n t).2 t.toList))) p = some bs := by
  rw [keygenDirLookup_cliKeygenReadBack_of_mem (cliKeygenAllPaths_nodup hn) _ hp_all]
  exact filesOf_mem_of_norm_nodup (isKeygenFsKey_encodeKeygenOut W _ _ _)
    (encodeKeygenOut_norm_nodup W xeddsaSign P hn t) hmem

private theorem pqKeygenModel_pubIdentityKey_mem (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    (publicIdentityKeyFile, djbKey (keyPairOf W.C r.1.me.idPriv).publicKey.bytes) ∈
      encodeKeygenOut W r.1 r.2 t.toList := by
  unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
  simp

private theorem pqKeygenModel_signed_pub_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)]) :
    (pqKeygenModel W xeddsaSign P n t).2.signedPreKey =
      (1#32, djbKey (keyPairOf W.C spk.priv).publicKey.bytes, spk.sig.toList) ∧
    spk.timestamp = 0#64 := by
  unfold pqKeygenModel at hspk ⊢
  dsimp only at hspk ⊢
  injection hspk with h1
  injection h1 with _ h2
  subst h2
  exact ⟨rfl, rfl⟩

private theorem pqKeygenModel_lastResort_pub_eq (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {klr : PqKyberKey}
    (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])]) :
    (pqKeygenModel W xeddsaSign P n t).2.lastResort =
      (1#32, kyberKey klr.pub, klr.sig.toList) ∧
    klr.timestamp = 0#64 := by
  unfold pqKeygenModel at hklr ⊢
  dsimp only at hklr ⊢
  injection hklr with h1
  injection h1 with _ h2
  injection h2 with h3 _
  subst h3
  exact ⟨rfl, rfl⟩

private theorem keygenPubIdentityKey?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPubIdentityKey? dir = some (toU8 (keyPairOf W.C r.1.me.idPriv).publicKey.bytes.toList) := by
  dsimp only
  have hmem := pqKeygenModel_pubIdentityKey_mem W xeddsaSign P n t
  have hp : publicIdentityKeyFile ∈ cliKeygenAllPaths n := by unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPubIdentityKey?
  rw [hlu]
  simp [djbKey]

private theorem keygenPubRegId?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPubRegId? dir = some r.1.me.regId := by
  dsimp only
  have hmem : (publicRegistrationIdFile, le32 (pqKeygenModel W xeddsaSign P n t).1.me.regId) ∈
      encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
    unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir; simp
  have hp : publicRegistrationIdFile ∈ cliKeygenAllPaths n := by unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPubRegId?
  rw [hlu]
  exact keygenLe32ToBitVec32_le32 _

private theorem keygenPubSignedPreKey?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)]) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPubSignedPreKey? dir =
      some (1, toU8 (keyPairOf W.C spk.priv).publicKey.bytes.toList, toU8 spk.sig.toList) := by
  dsimp only
  have hpub := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).1
  have hmem : (publicSignedPreKeyFile 1#32,
      le32 1#32 ++ djbKey (keyPairOf W.C spk.priv).publicKey.bytes ++ spk.sig.toList) ∈
      encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
    unfold encodeKeygenOut encodeKeygenOutFor encodePublicDir
    rw [hpub]; simp
  have hp : publicSignedPreKeyFile 1#32 ∈ cliKeygenAllPaths n := by unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPubSignedPreKey?
  rw [hlu]
  set pk := (keyPairOf W.C spk.priv).publicKey.bytes
  have hle4 : (le32 1#32).length = 4 := rfl
  have hlen : (le32 1#32 ++ djbKey pk ++ spk.sig.toList).length = 101 := by simp [djbKey, le32]
  have h4 : (le32 1#32 ++ djbKey pk ++ spk.sig.toList)[4]? = some 0x05#8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), hle4]; rfl
  have htake4 : (le32 1#32 ++ djbKey pk ++ spk.sig.toList).take 4 = le32 1#32 := by
    rw [List.append_assoc, list_take_append_eq_len _ _ 4 hle4]
  have hdrop5 : (le32 1#32 ++ djbKey pk ++ spk.sig.toList).drop 5 = pk.toList ++ spk.sig.toList := by
    have h5 : (le32 1#32 ++ [0x05#8]).length = 5 := rfl
    have heq : le32 1#32 ++ djbKey pk ++ spk.sig.toList =
        (le32 1#32 ++ [0x05#8]) ++ (pk.toList ++ spk.sig.toList) := by
      simp [djbKey, List.append_assoc]
    rw [heq, list_drop_append_eq_len _ _ 5 h5]
  have hdrop37 : (le32 1#32 ++ djbKey pk ++ spk.sig.toList).drop 37 = spk.sig.toList := by
    have h37 : (le32 1#32 ++ djbKey pk).length = 37 := by simp [djbKey, le32]
    rw [list_drop_append_eq_len _ _ 37 h37]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hdrop5, hdrop37,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32,
    list_take_append_eq_len pk.toList spk.sig.toList 32 (by simp)]
  rfl

private theorem keygenPubLastResortKyber?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {klr : PqKyberKey}
    (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])]) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPubLastResortKyber? dir = some (1, toU8 klr.pub.toList, toU8 klr.sig.toList) := by
  dsimp only
  have hpub := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).1
  have hmem : (publicLastResortKyberPreKeyFile 1#32,
      le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList) ∈
      encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
    unfold encodeKeygenOut encodeKeygenOutFor encodePublicDir
    rw [hpub]; simp
  have hp : publicLastResortKyberPreKeyFile 1#32 ∈ cliKeygenAllPaths n := by
    unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPubLastResortKyber?
  rw [hlu]
  have hle4 : (le32 1#32).length = 4 := rfl
  have hlen : (le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList).length = 1637 := by
    simp [kyberKey, le32]
  have h4 : (le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList)[4]? = some 0x08#8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), hle4]; rfl
  have htake4 : (le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList).take 4 = le32 1#32 := by
    rw [List.append_assoc, list_take_append_eq_len _ _ 4 hle4]
  have hdrop5 : (le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList).drop 5 =
      klr.pub.toList ++ klr.sig.toList := by
    have h5 : (le32 1#32 ++ [0x08#8]).length = 5 := rfl
    have heq : le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList =
        (le32 1#32 ++ [0x08#8]) ++ (klr.pub.toList ++ klr.sig.toList) := by
      simp [kyberKey, List.append_assoc]
    rw [heq, list_drop_append_eq_len _ _ 5 h5]
  have hdrop1573 : (le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList).drop 1573 = klr.sig.toList := by
    have h1573 : (le32 1#32 ++ kyberKey klr.pub).length = 1573 := by simp [kyberKey, le32]
    rw [list_drop_append_eq_len _ _ 1573 h1573]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hdrop5, hdrop1573,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32,
    list_take_append_eq_len klr.pub.toList klr.sig.toList 1568 (by simp)]
  rfl

private theorem keygenPubOneTimePreKey?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {k : Nat} (hk : k < n) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    let opkSk := CryptoGames.Ratchet.clampScalar
      (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
    keygenPubOneTimePreKey? dir (k + 1) =
      some (UInt32.ofNat (k + 1), toU8 (keyPairOf W.C opkSk).publicKey.bytes.toList) := by
  dsimp only
  set opkSk := CryptoGames.Ratchet.clampScalar
    (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
  set id := BitVec.ofNat 32 (k + 1)
  have hmem : (publicOneTimePreKeyFile id, le32 id ++ djbKey (keyPairOf W.C opkSk).publicKey.bytes) ∈
      encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
    unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
    simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
    exact Or.inr (Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩))
  have hp : publicOneTimePreKeyFile id ∈ cliKeygenAllPaths n := by
    unfold cliKeygenAllPaths
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩)
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPubOneTimePreKey?
  rw [hlu]
  set pk := (keyPairOf W.C opkSk).publicKey.bytes
  have hle4 : (le32 id).length = 4 := rfl
  have hlen : (le32 id ++ djbKey pk).length = 37 := by simp [djbKey, le32]
  have h4 : (le32 id ++ djbKey pk)[4]? = some 0x05#8 := by
    rw [List.getElem?_append_right (by omega), hle4]; rfl
  have htake4 : (le32 id ++ djbKey pk).take 4 = le32 id := list_take_append_eq_len _ _ 4 hle4
  have hdrop5 : (le32 id ++ djbKey pk).drop 5 = pk.toList := by
    have h5 : (le32 id ++ [0x05#8]).length = 5 := rfl
    have heq : le32 id ++ djbKey pk = (le32 id ++ [0x05#8]) ++ pk.toList := by
      simp [djbKey, List.append_assoc]
    rw [heq, list_drop_append_eq_len _ _ 5 h5]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hdrop5, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32]
  rfl

private theorem keygenPrivIdentitySk?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPrivIdentitySk? dir = some (toU8 r.1.me.idPriv.toList) := by
  dsimp only
  set r := pqKeygenModel W xeddsaSign P n t
  set pk := (keyPairOf W.C r.1.me.idPriv).publicKey.bytes
  set sk := r.1.me.idPriv
  have hmem : (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey pk, sk.toList⟩) ∈
      encodeKeygenOut W r.1 r.2 t.toList := by
    unfold encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
    simp [pk, sk]
  have hp : identityKeyPairFile ∈ cliKeygenAllPaths n := by unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPrivIdentitySk?
  rw [hlu, identityKeyPair_encode_form pk sk]
  set bs := [0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8] ++ sk.toList
  have hlen : bs.length = 69 := by simp [bs]
  have h0 : bs[0]? = some 0x0a#8 := rfl
  have h1 : bs[1]? = some 0x21#8 := rfl
  have hpre35 : ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList).length = 35 := by simp
  have hsplit : bs = ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList) ++ ([0x12#8, 0x20#8] ++ sk.toList) := by
    simp [bs, List.append_assoc]
  have h35 : bs[35]? = some 0x12#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre35]; rfl
  have h36 : bs[36]? = some 0x20#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre35]; rfl
  have hdrop : (bs.drop 37).take 32 = sk.toList := by
    have h37 : ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8]).length = 37 := by simp
    rw [show bs.drop 37 = sk.toList from list_drop_append_eq_len _ _ 37 h37]
    simp
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h1, h35, h36, hdrop,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivSignedPreKeySk?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)]) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPrivSignedPreKeySk? dir = some (toU8 spk.priv.toList) := by
  dsimp only
  have hts : spk.timestamp = 0#64 := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).2
  set r := pqKeygenModel W xeddsaSign P n t
  have hspk_eq : spk = ⟨spk.priv, spk.sig, 0#64⟩ := by cases spk; simp_all
  have hmem : (signedPreKeyFile 1#32, signedRecordBytes W.C 1#32 ⟨spk.priv, spk.sig, 0#64⟩) ∈
      encodeKeygenOut W r.1 r.2 t.toList := by
    unfold encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
    rw [hspk, ← hspk_eq]; simp
  have hp : signedPreKeyFile 1#32 ∈ cliKeygenAllPaths n := by unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPrivSignedPreKeySk?
  rw [hlu, signedPreKeyRecord_encode_form W.C spk.priv spk.sig]
  set pk := (keyPairOf W.C spk.priv).publicKey.bytes
  set bs := [0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++
      [0x1a#8, 0x20#8] ++ spk.priv.toList ++ [0x22#8, 0x40#8] ++ spk.sig.toList
  have hlen : bs.length = 137 := by simp [bs]
  have h0 : bs[0]? = some 0x08#8 := rfl
  have h1 : bs[1]? = some 0x01#8 := rfl
  have hpre37 : ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList).length = 37 := by simp
  have hsplit : bs = ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList) ++
      ([0x1a#8, 0x20#8] ++ spk.priv.toList ++ [0x22#8, 0x40#8] ++ spk.sig.toList) := by
    simp [bs, List.append_assoc]
  have h37 : bs[37]? = some 0x1a#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre37]; rfl
  have h38 : bs[38]? = some 0x20#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre37]; rfl
  have hdrop : (bs.drop 39).take 32 = spk.priv.toList := by
    have hpre39 : ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x1a#8, 0x20#8]).length = 39 := by
      simp
    have hsp39 : bs = ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x1a#8, 0x20#8]) ++
        (spk.priv.toList ++ ([0x22#8, 0x40#8] ++ spk.sig.toList)) := by
      simp [bs, List.append_assoc]
    rw [hsp39, list_drop_append_eq_len _ _ 39 hpre39,
      list_take_append_eq_len spk.priv.toList _ 32 (by simp)]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h1, h37, h38, hdrop,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivOneTimePreKeySk?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {k : Nat} (hk : k < n) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    let opkSk := CryptoGames.Ratchet.clampScalar
      (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
    keygenPrivOneTimePreKeySk? dir (k + 1) = some (toU8 opkSk.toList) := by
  dsimp only
  set opkSk := CryptoGames.Ratchet.clampScalar
    (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * k)).take 32))
  set id := BitVec.ofNat 32 (k + 1)
  have hmem : (oneTimePreKeyFile id, oneTimeRecordBytes W.C id opkSk) ∈
      encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
    unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
    simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩))))
  have hp : oneTimePreKeyFile id ∈ cliKeygenAllPaths n := by
    unfold cliKeygenAllPaths
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, List.mem_range.mpr hk, rfl⟩))))
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPrivOneTimePreKeySk?
  rw [hlu, oneTimeRecord_encode_form W.C (k + 1) (by omega) (by omega) opkSk]
  set pk := (keyPairOf W.C opkSk).publicKey.bytes
  set bs := [0x08#8, BitVec.ofNat 8 (k + 1), 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++
      [0x1a#8, 0x20#8] ++ opkSk.toList
  have hlen : bs.length = 71 := by simp [bs]
  have h0 : bs[0]? = some 0x08#8 := rfl
  have hpre37 : ([0x08#8, BitVec.ofNat 8 (k + 1), 0x12#8, 0x21#8, 0x05#8] ++ pk.toList).length = 37 := by
    simp
  have hsplit : bs = ([0x08#8, BitVec.ofNat 8 (k + 1), 0x12#8, 0x21#8, 0x05#8] ++ pk.toList) ++
      ([0x1a#8, 0x20#8] ++ opkSk.toList) := by
    simp [bs, List.append_assoc]
  have h37 : bs[37]? = some 0x1a#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre37]; rfl
  have h38 : bs[38]? = some 0x20#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre37]; rfl
  have hdrop : (bs.drop 39).take 32 = opkSk.toList := by
    have hpre39 : ([0x08#8, BitVec.ofNat 8 (k + 1), 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++
        [0x1a#8, 0x20#8]).length = 39 := by simp
    rw [show bs.drop 39 = opkSk.toList from list_drop_append_eq_len _ _ 39 hpre39]
    simp
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h37, h38, hdrop,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivLastResortKyberSk?_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {klr : PqKyberKey}
    (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])]) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenPrivLastResortKyberSk? dir = some (toU8 klr.sec.toList) := by
  dsimp only
  have hts : klr.timestamp = 0#64 := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).2
  set r := pqKeygenModel W xeddsaSign P n t
  have hklr_eq : klr = ⟨klr.pub, klr.sec, klr.sig, 0#64⟩ := by cases klr; simp_all
  have hmem : (lastResortKyberPreKeyFile 1#32, kyberRecordBytes 1#32 ⟨klr.pub, klr.sec, klr.sig, 0#64⟩) ∈
      encodeKeygenOut W r.1 r.2 t.toList := by
    unfold encodeKeygenOut encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
    rw [hklr, ← hklr_eq]; simp
  have hp : lastResortKyberPreKeyFile 1#32 ∈ cliKeygenAllPaths n := by unfold cliKeygenAllPaths; simp
  have hlu := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp hmem
  unfold keygenPrivLastResortKyberSk?
  rw [hlu, kyberRecord_encode_form klr.pub klr.sec klr.sig]
  set bs := [0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList ++
      [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ klr.sec.toList ++ [0x22#8, 0x40#8] ++ klr.sig.toList
  have hlen : bs.length = 4812 := by simp [bs]
  have h0 : bs[0]? = some 0x08#8 := rfl
  have h1 : bs[1]? = some 0x01#8 := rfl
  have hpre1574 : ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList).length = 1574 := by
    simp
  have hsplit : bs = ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList) ++
      ([0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ klr.sec.toList ++ [0x22#8, 0x40#8] ++ klr.sig.toList) := by
    simp [bs, List.append_assoc]
  have h1574 : bs[1574]? = some 0x1a#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre1574]; rfl
  have h1575 : bs[1575]? = some 0xe1#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre1574]; rfl
  have h1576 : bs[1576]? = some 0x18#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre1574]; rfl
  have h1577 : bs[1577]? = some 0x08#8 := by
    rw [hsplit, List.getElem?_append_right (by omega), hpre1574]; rfl
  have hdrop : (bs.drop 1578).take 3168 = klr.sec.toList := by
    have hpre1578 : ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8]).length = 1578 := by simp
    have hsp1578 : bs = ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ klr.pub.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8]) ++
        (klr.sec.toList ++ ([0x22#8, 0x40#8] ++ klr.sig.toList)) := by
      simp [bs, List.append_assoc]
    rw [hsp1578, list_drop_append_eq_len _ _ 1578 hpre1578,
      list_take_append_eq_len klr.sec.toList _ 3168 (by simp)]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h1, h1574, h1575, h1576, h1577,
    hdrop, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem copyPublicBundle_keygen_eq_publicBundleOf (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {spk : PqSignedKey} (hspk : (pqKeygenModel W xeddsaSign P n t).1.signed = [(1#32, spk)])
    {klr : PqKyberKey}
    (hklr : (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])])
    (opkIdx? : Option (Fin n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    let opkB? := opkIdx?.map fun o =>
      let opkSk := CryptoGames.Ratchet.clampScalar
        (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32))
      (BitVec.ofNat 32 (o.val + 1), (keyPairOf W.C opkSk).publicKey.bytes)
    let b : PreKeyBundleFields :=
      { idPub := (keyPairOf W.C r.1.me.idPriv).publicKey.bytes
        regId := r.1.me.regId
        spkId := 1#32
        spkPub := (keyPairOf W.C spk.priv).publicKey.bytes
        spkSig := spk.sig
        kpkId := 1#32
        kpkPub := klr.pub
        kpkSig := klr.sig
        opk := opkB? }
    copyPublicBundle dir (opkIdx?.map fun o => UInt32.ofNat (o.val + 1)) =
      some ((publicBundleOf b).files bundleDir) := by
  dsimp only
  have hpub_spk := (pqKeygenModel_signed_pub_eq W xeddsaSign P n t hspk).1
  have hpub_klr := (pqKeygenModel_lastResort_pub_eq W xeddsaSign P n t hklr).1
  have hlu_ik := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem W xeddsaSign P n t)
  have hlu_reg := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp)
    (show (publicRegistrationIdFile, le32 (pqKeygenModel W xeddsaSign P n t).1.me.regId) ∈ _ by
      unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir; simp)
  have hlu_spk := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp)
    (show (publicSignedPreKeyFile 1#32,
        le32 1#32 ++ djbKey (keyPairOf W.C spk.priv).publicKey.bytes ++ spk.sig.toList) ∈ _ by
      unfold encodeKeygenOut encodeKeygenOutFor encodePublicDir; rw [hpub_spk]; simp)
  have hlu_klr := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp)
    (show (publicLastResortKyberPreKeyFile 1#32,
        le32 1#32 ++ kyberKey klr.pub ++ klr.sig.toList) ∈ _ by
      unfold encodeKeygenOut encodeKeygenOutFor encodePublicDir; rw [hpub_klr]; simp)
  unfold copyPublicBundle
  rw [hlu_ik, hlu_reg, hlu_spk, hlu_klr]
  cases opkIdx? with
  | none =>
      simp [publicBundleOf, PublicBundle.files]
  | some o =>
      have hbv : (UInt32.ofNat (o.val + 1)).toBitVec = BitVec.ofNat 32 (o.val + 1) := rfl
      have hp_opk : publicOneTimePreKeyFile (BitVec.ofNat 32 (o.val + 1)) ∈ cliKeygenAllPaths n := by
        unfold cliKeygenAllPaths
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨o.val, List.mem_range.mpr o.isLt, rfl⟩)
      have hmem_opk : (publicOneTimePreKeyFile (BitVec.ofNat 32 (o.val + 1)),
          le32 (BitVec.ofNat 32 (o.val + 1)) ++ djbKey (keyPairOf W.C (CryptoGames.Ratchet.clampScalar
            (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)))).publicKey.bytes) ∈
          encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1 (pqKeygenModel W xeddsaSign P n t).2 t.toList := by
        unfold pqKeygenModel encodeKeygenOut encodeKeygenOutFor encodePublicDir
        simp only [List.mem_append, List.map_map, Function.comp_def, List.mem_map]
        exact Or.inr (Or.inl (Or.inr ⟨o.val, List.mem_range.mpr o.isLt, rfl⟩))
      have hlu_opk := keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t hp_opk hmem_opk
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hbv, hlu_opk]
      simp [publicBundleOf, PublicBundle.files]

/-! ### 1d. `FsReadEquiv`, `InputsFsValid`, `KeygenDirInv`, and universal CLI step lemma -/

private theorem dirsFold_entries_set_dir_mono (dirs : List String) (fs : Arm64.FsState)
    (k : Arm64.FsPath) (h : fs.entries k = some .dir) :
    (dirsFold dirs fs).entries k = some .dir := by
  suffices ∀ (prefs : List Arm64.FsPath) (a : Arm64.FsState),
      a.entries k = some .dir →
      (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries k = some .dir by
    induction dirs generalizing fs with
    | nil => exact h
    | cons d ds ih => exact ih _ (this _ fs h)
  intro prefs
  induction prefs with
  | nil => intro a ha; exact ha
  | cons p ps ihp =>
      intro a ha
      rw [List.foldl_cons]
      apply ihp
      simp only [Arm64.FsState.setEntry]
      split
      · rfl
      · exact ha

private theorem foldl_setDir_mem (prefs : List Arm64.FsPath) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hk : k ∈ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries k = some .dir := by
  induction prefs generalizing fs with
  | nil => cases hk
  | cons p ps ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hk with rfl | htail
      · have h0 : (fs.setEntry k (some .dir)).entries k = some .dir := by
          simp [Arm64.FsState.setEntry]
        suffices ∀ (l : List Arm64.FsPath) (a : Arm64.FsState), a.entries k = some .dir →
            (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries k = some .dir by
          exact this ps _ h0
        intro l
        induction l with
        | nil => intro a ha; exact ha
        | cons q qs ihl =>
            intro a ha; rw [List.foldl_cons]; apply ihl
            simp only [Arm64.FsState.setEntry]; split <;> [rfl; exact ha]
      · exact ih _ htail

private theorem dirsFold_entries_of_mem_dir (dirs : List String) (fs : Arm64.FsState)
    {d : String} (hd : d ∈ dirs) {k : Arm64.FsPath}
    (hk : k ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) :
    (dirsFold dirs fs).entries k = some .dir := by
  induction dirs generalizing fs with
  | nil => cases hd
  | cons x xs ih =>
      unfold dirsFold at ih ⊢
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hd with rfl | htl
      · exact dirsFold_entries_set_dir_mono xs _ k (foldl_setDir_mem _ fs hk)
      · exact ih _ htl

private theorem dirsFold_entries_none_of_not_mem (dirs : List String) (fs : Arm64.FsState)
    {k : Arm64.FsPath} (hfs : fs.entries k = none)
    (hnot : ∀ d ∈ dirs, k ∉ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) :
    (dirsFold dirs fs).entries k = none := by
  induction dirs generalizing fs with
  | nil => exact hfs
  | cons x xs ih =>
      unfold dirsFold at ih ⊢
      rw [List.foldl_cons]
      refine ih _ ?_ (fun d hd => hnot d (List.mem_cons_of_mem x hd))
      rw [foldl_dir_entries_ne _ fs k (hnot x List.mem_cons_self)]
      exact hfs

private theorem dirsFold_partyDirs_keygen_none {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    {k : Arm64.FsPath} (hk : IsKeygenFsKey k) :
    (dirsFold dirs {}).entries k = none := by
  have hbase : ({} : Arm64.FsState).entries k = none := by
    change (if k.isEmpty then some Arm64.FsEntry.dir else none) = none
    rw [isKeygenFsKey_nonEmpty hk]; rfl
  refine dirsFold_entries_none_of_not_mem dirs {} hbase ?_
  intro d hd hmem
  have hd_all : d ∈ partyDirs ++ [bundleDir] := by
    rcases hdirs with rfl | rfl
    · exact List.mem_append_left _ hd
    · exact hd
  have hprefs : ∀ x ∈ partyDirs ++ [bundleDir], ∀ p ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath x),
      p ∈ [["identities"], ["sessions"], ["signed-pre-keys"], ["one-time-pre-keys"],
           ["one-time-kyber-pre-keys"], ["last-resort-kyber-pre-keys"], ["public"],
           ["public", "signed-pre-keys"], ["public", "one-time-pre-keys"],
           ["public", "one-time-kyber-pre-keys"], ["public", "last-resort-kyber-pre-keys"],
           ["bundle"]] := by
    decide
  have hkin := hprefs d hd_all k hmem
  rcases hk with ⟨r, rfl, hr⟩ | ⟨dir, a, rfl, hdir⟩ | ⟨r, rfl, hr⟩ | ⟨dir, a, rfl, _⟩
  · clear hprefs hd hd_all hmem hdirs dirs hbase; revert r hr hkin; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
    rcases hkin with h | h | h | h | h | h | h | h | h | h | h | h <;> simp at h
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
    · rcases h with ⟨rfl, _⟩; exact absurd hdir (by decide)
  · clear hprefs hd hd_all hmem hdirs dirs hbase; revert r hr hkin; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
    rcases hkin with h | h | h | h | h | h | h | h | h | h | h | h <;> simp at h

private def NoBundleFiles (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, ∀ a, Arm64.normalizePath f.1 ≠ ["bundle", a]

private theorem dirsFold_subDir_eq_dir {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    {d : String} (hd : d ∈ kgSubDirs) (hb : dirs = partyDirs → d ≠ "bundle") :
    (dirsFold dirs {}).entries [d] = some .dir := by
  have hd_mem : d ∈ dirs := by
    rcases hdirs with rfl | rfl
    · have hne := hb rfl
      revert d hd hne; decide
    · revert d hd; decide
  have hnorm : Arm64.normalizePath d = [d] := by
    clear hdirs dirs hb hd_mem; revert d hd; decide
  refine dirsFold_entries_of_mem_dir dirs {} hd_mem ?_
  rw [hnorm]; simp [Arm64.FsPath.nonEmptyPrefixes]

private def NotPubPath : Arm64.FsPath → Prop
  | "public" :: _ => False
  | _ => True

private theorem setFile_entries_ne (fs : Arm64.FsState) (p : String) (v : Option Arm64.FsEntry)
    (k : Arm64.FsPath) (hne : k ≠ Arm64.normalizePath p) :
    (fs.setFile p v).entries k = fs.entries k := by
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry, hne]

private theorem filesFold_non_keygen_eq_dirsFold {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (files : List (String × List (BitVec 8)))
    (hkeys : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hbun : dirs = partyDirs → NoBundleFiles files)
    {k : Arm64.FsPath} (hnot_kg : ¬ IsKeygenFsKey k) (hnot_pub : NotPubPath k) :
    (filesFold files (dirsFold dirs {})).entries k = (dirsFold dirs {}).entries k := by
  suffices ∀ (fs : Arm64.FsState),
      (∀ d ∈ kgSubDirs, (dirs = partyDirs → d ≠ "bundle") → fs.entries [d] = some .dir) →
      (filesFold files fs).entries k = fs.entries k by
    exact this (dirsFold dirs {}) (fun d hd hb => dirsFold_subDir_eq_dir hdirs hd hb)
  induction files with
  | nil => intro fs _; rfl
  | cons f rest ih =>
      intro fs hfs
      unfold filesFold at ih ⊢
      rw [List.foldl_cons]
      have hf_kg := hkeys f (List.Mem.head _)
      have hne_f : k ≠ Arm64.normalizePath f.1 := fun h => hnot_kg (h ▸ hf_kg)
      have hstep_k : (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast.foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile f.1 (some (.file f.2))).entries k =
          fs.entries k := by
        rw [setFile_entries_ne _ _ _ _ hne_f]
        by_cases hmem : k ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast
        · rw [foldl_setDir_mem _ fs hmem]
          rcases hf_kg with ⟨r, hr, _⟩ | ⟨d, a, hda, hd⟩ | ⟨r, hr, _⟩ | ⟨d, a, hda, _⟩
          · rw [hr] at hmem; cases hmem
          · rw [hda] at hmem
            change k ∈ [[d]] at hmem
            rw [List.mem_singleton] at hmem; subst hmem
            have hnb : dirs = partyDirs → d ≠ "bundle" := fun hdp hdb => by
              subst hdb; exact hbun hdp f (List.Mem.head _) a hda
            exact (hfs d hd hnb).symm
          · rw [hr] at hmem
            change k ∈ [["public"]] at hmem
            rw [List.mem_singleton] at hmem; subst hmem; cases hnot_pub
          · rw [hda] at hmem
            change k ∈ [["public"], ["public", d]] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> cases hnot_pub
        · exact foldl_dir_entries_ne _ fs k hmem
      have hstep_dirs : ∀ d ∈ kgSubDirs, (dirs = partyDirs → d ≠ "bundle") →
          (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast.foldl
            (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile f.1 (some (.file f.2))).entries [d] =
            some .dir := by
        intro d hd hnb
        have hne_d : [d] ≠ Arm64.normalizePath f.1 := by
          rcases hf_kg with ⟨r, hr, hr'⟩ | ⟨_, _, hda, _⟩ | ⟨_, hr, _⟩ | ⟨_, _, hda, _⟩
          · rw [hr]; intro h; injection h with h1; subst h1; exact (kgRoot_not_sub hr').1 hd
          · rw [hda]; simp
          · rw [hr]; simp
          · rw [hda]; simp
        rw [setFile_entries_ne _ _ _ _ hne_d]
        suffices ∀ (l : List Arm64.FsPath) (a : Arm64.FsState), a.entries [d] = some .dir →
            (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries [d] = some .dir by
          exact this _ fs (hfs d hd hnb)
        intro l
        induction l with
        | nil => intro a ha; exact ha
        | cons q qs ihl =>
            intro a ha; rw [List.foldl_cons]; apply ihl
            simp only [Arm64.FsState.setEntry]; split <;> [rfl; exact ha]
      rw [ih (fun x hx => hkeys x (List.Mem.tail _ hx))
          (fun hdp x hx => hbun hdp x (List.Mem.tail _ hx)) _ hstep_dirs, hstep_k]

private theorem filesFold_keygen_not_dir (files : List (String × List (BitVec 8)))
    (fs : Arm64.FsState) {k : Arm64.FsPath} (hk : IsKeygenFsKey k)
    (hfiles : ∀ f ∈ files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hfs : fs.entries k ≠ some .dir) :
    (filesFold files fs).entries k ≠ some .dir := by
  induction files generalizing fs with
  | nil => exact hfs
  | cons f rest ih =>
      unfold filesFold at ih ⊢
      rw [List.foldl_cons]
      apply ih _ (fun x hx => hfiles x (List.Mem.tail _ hx))
      have hf := hfiles f (List.Mem.head _)
      by_cases hkeq : k = Arm64.normalizePath f.1
      · rw [hkeq]; simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]
      · rw [setFile_entries_ne _ _ _ _ hkeq,
          foldl_dir_entries_ne _ fs k (isKeygenFsKey_not_dropLast_prefix hk hf)]
        exact hfs

private theorem option_fsEntry_eq_map_file {e : Option Arm64.FsEntry} (hnd : e ≠ some .dir) :
    e = (fileOfEntry e).map Arm64.FsEntry.file := by
  cases e with
  | none => rfl
  | some v =>
      cases v with
      | dir => exact absurd rfl hnd
      | file bs => rfl

private theorem initFsState_files_keygen_eq {dirs : List String}
    (hdirs : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (i : Inputs) (hdi : i.dirs = dirs)
    (hkeys : ∀ f ∈ i.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    {p : String} (hp : IsKeygenFsKey (Arm64.normalizePath p)) :
    (Arm64.Process.initFsState (cliProcessInputs i)).files p =
      (filesOf i.files p).map Arm64.FsEntry.file := by
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, isKeygenFsKey_nonEmpty hp,
    Bool.false_eq_true, ↓reduceIte]
  have hent : (Arm64.Process.initFsState (cliProcessInputs i)).entries (Arm64.normalizePath p) =
      (filesFold i.files (dirsFold dirs {})).entries (Arm64.normalizePath p) := by
    rw [← hdi]; rfl
  rw [hent]
  have hnd : (filesFold i.files (dirsFold dirs {})).entries (Arm64.normalizePath p) ≠ some .dir :=
    filesFold_keygen_not_dir i.files _ hp hkeys
      (by rw [dirsFold_partyDirs_keygen_none hdirs hp]; simp)
  rw [option_fsEntry_eq_map_file hnd]
  congr 1
  rw [filesOf_eq_fileOfEntry_kg i.files p hp]
  exact (SameFiles.filesFold_same
    (NoFiles.sameFiles (NoFiles.dirsFold_none dirs) NoFiles.base) i.files) (Arm64.normalizePath p)

private theorem fsReadEquiv_of_dirReadEquiv_kg {i₁ i₂ : Inputs}
    (hdirs : i₁.dirs = i₂.dirs)
    (hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys₂ : ∀ f ∈ i₂.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hbun : i₁.dirs = partyDirs → NoBundleFiles i₁.files ∧ NoBundleFiles i₂.files)
    (hdreq : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files)) :
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
                (Arm64.Process.initFsState (cliProcessInputs i₂)) := by
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    by_cases hkg : IsKeygenFsKey (Arm64.normalizePath p)
    · rw [initFsState_files_keygen_eq hdirs_shape i₁ rfl hkeys₁ hkg,
        initFsState_files_keygen_eq hdirs_shape i₂ hdirs.symm hkeys₂ hkg,
        hdreq.1 p hnpub hnbk]
    · simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
      split
      · rfl
      · have hnot_pub : NotPubPath (Arm64.normalizePath p) := by
          unfold isPublicPath at hnpub
          cases h : Arm64.normalizePath p with
          | nil => trivial
          | cons hd tl =>
              rw [h] at hnpub
              by_cases heq : hd = "public"
              · subst heq; simp at hnpub
              · unfold NotPubPath
                split
                · rename_i h'; injection h' with h1; exact absurd h1 heq
                · trivial
        change (filesFold i₁.files (dirsFold i₁.dirs {})).entries (Arm64.normalizePath p) =
          (filesFold i₂.files (dirsFold i₂.dirs {})).entries (Arm64.normalizePath p)
        rw [← hdirs,
          filesFold_non_keygen_eq_dirsFold hdirs_shape i₁.files hkeys₁ (fun h => (hbun h).1) hkg hnot_pub,
          filesFold_non_keygen_eq_dirsFold hdirs_shape i₂.files hkeys₂ (fun h => (hbun h).2) hkg hnot_pub]
  · intro idx
    have hkg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
      Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys",
        norm_baseKeysFile idx, by decide⟩)
    rw [initFsState_files_keygen_eq hdirs_shape i₁ rfl hkeys₁ hkg,
      initFsState_files_keygen_eq hdirs_shape i₂ hdirs.symm hkeys₂ hkg]
    have hbk := hdreq.2 idx
    cases h1 : filesOf i₁.files (baseKeysFile idx) <;>
      cases h2 : filesOf i₂.files (baseKeysFile idx) <;>
      simp only [h1, h2, Option.getD_none, Option.getD_some, Option.map_none, Option.map_some] at hbk ⊢
    · simp
    · exact Or.inr ⟨Or.inl trivial, Or.inr (by rw [← hbk])⟩
    · exact Or.inr ⟨Or.inr (by rw [hbk]), Or.inl trivial⟩
    · exact Or.inl (by rw [hbk])

/-! ### Path loadability and `InputsFsValid` for `keygen` directories -/

private theorem hasLeadingSlash_append_nat (pre : String) (a : Nat)
    (hpre : pre.isEmpty = false) (hsl : Arm64.hasLeadingSlash pre = false) :
    Arm64.hasLeadingSlash (pre ++ toString a) = false := by
  unfold Arm64.hasLeadingSlash at hsl ⊢
  rw [String.toList_append]
  cases hp : pre.toList with
  | nil =>
      have : pre.isEmpty = true := String.isEmpty_iff.mpr (by
        have := congrArg String.ofList hp; simpa using this)
      rw [this] at hpre; cases hpre
  | cons c cs => rw [hp] at hsl; simpa using hsl

private theorem append_slash_nonempty (s : String) : (s ++ "/").isEmpty = false := by
  cases h : (s ++ "/").isEmpty
  · rfl
  · rw [String.isEmpty_iff] at h
    have hlen := congrArg (fun x => x.toList.length) h
    have h1 : "/".toList.length = 1 := by decide
    rw [String.toList_append, List.length_append, h1] at hlen
    simp at hlen

private theorem hasDotDot_false_of_no_dotdot_split {s : String}
    (h : ∀ seg ∈ Arm64.splitSlash s, seg ≠ "..") :
    Arm64.hasDotDot s = false := by
  unfold Arm64.hasDotDot
  simp only [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hmem
  exact h ".." hmem rfl

private theorem loadable_twoSeg_nat (dir : String)
    (hd_slash : ∀ c ∈ dir.toList, c ≠ '/') (hd_ne : dir ≠ "..")
    (hd_lead : Arm64.hasLeadingSlash (dir ++ "/") = false) (a : Nat) :
    Arm64.hasLeadingSlash (dir ++ "/" ++ toString a) = false ∧
    Arm64.hasDotDot (dir ++ "/" ++ toString a) = false := by
  obtain ⟨hslash, _, _⟩ := toString_nat_chars_ne_slash_dot a
  refine ⟨hasLeadingSlash_append_nat (dir ++ "/") a (append_slash_nonempty dir) hd_lead, ?_⟩
  apply hasDotDot_false_of_no_dotdot_split
  have hgo : Arm64.splitSlash (dir ++ "/" ++ toString a) = [dir, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hsl : "/".toList = ['/'] := by decide
    rw [hsl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] dir.toList _ hd_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  rw [hgo]
  intro seg hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl | rfl
  · exact hd_ne
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    have hl : (toString a).toList = Nat.toDigits 10 a := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hdot)
    exact absurd hd (by decide)

private theorem loadable_pubSub_nat (sub : String)
    (hs_slash : ∀ c ∈ sub.toList, c ≠ '/') (hs_ne : sub ≠ "..") (a : Nat) :
    Arm64.hasLeadingSlash ("public/" ++ sub ++ "/" ++ toString a) = false ∧
    Arm64.hasDotDot ("public/" ++ sub ++ "/" ++ toString a) = false := by
  obtain ⟨hslash, _, _⟩ := toString_nat_chars_ne_slash_dot a
  have hlead : Arm64.hasLeadingSlash ("public/" ++ sub ++ "/") = false := by
    unfold Arm64.hasLeadingSlash
    have hp : "public/".toList = 'p' :: "ublic/".toList := by decide
    simp only [String.toList_append, hp, List.cons_append]
    rfl
  refine ⟨hasLeadingSlash_append_nat ("public/" ++ sub ++ "/") a
    (append_slash_nonempty ("public/" ++ sub)) hlead, ?_⟩
  apply hasDotDot_false_of_no_dotdot_split
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl : "/".toList = ['/'] := by decide
    rw [hpub, hsl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (by decide), splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hs_slash, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  rw [hgo]
  intro seg hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl | rfl | rfl
  · decide
  · exact hs_ne
  · intro heq
    have hdot : '.' ∈ (toString a).toList := by rw [heq]; decide
    have hl : (toString a).toList = Nat.toDigits 10 a := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ hdot)
    exact absurd hd (by decide)

private theorem loadable_cliKeygenPartyPaths (P : Party) (n : Nat) :
    ∀ p ∈ cliKeygenPartyPaths P n,
      Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  intro p hp
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · cases P <;> decide
  · change Arm64.hasLeadingSlash (sessionFile (partyAddress P.other)) = false ∧
      Arm64.hasDotDot (sessionFile (partyAddress P.other)) = false
    unfold sessionFile; rw [partyAddress_text]; cases P <;> decide
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact loadable_twoSeg_nat "signed-pre-keys" (by decide) (by decide) (by decide) _
    · exact loadable_twoSeg_nat "last-resort-kyber-pre-keys" (by decide) (by decide) (by decide) _
    · have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
      unfold baseKeysFile; rw [h1n, toString_one]; decide
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
    exact loadable_twoSeg_nat "one-time-pre-keys" (by decide) (by decide) (by decide) _
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
    exact loadable_twoSeg_nat "one-time-kyber-pre-keys" (by decide) (by decide) (by decide) _
  · rcases h4 with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact loadable_pubSub_nat "signed-pre-keys" (by decide) (by decide) _
    · exact loadable_pubSub_nat "last-resort-kyber-pre-keys" (by decide) (by decide) _
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
    exact loadable_pubSub_nat "one-time-pre-keys" (by decide) (by decide) _
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
    exact loadable_pubSub_nat "one-time-kyber-pre-keys" (by decide) (by decide) _

private theorem fileCapBytes_le_maxLfs : fileCapBytes ≤ Arm64.MAX_LFS_FILESIZE := by decide

private theorem inputsFsValid_of_keygenDir {P : Party} {n : Nat}
    {dir extra : List (String × List (BitVec 8))} {cmd : CryptoVerification.SignalSession.Cmd}
    {coins stdin : List (BitVec 8)}
    (hdir : ∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n ∧ f.2.length ≤ fileCapBytes)
    (hextra : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hcoins : coins.length ≤ fileCapBytes) :
    InputsFsValid (cliKeygenDirInputs dir cmd extra coins stdin) := by
  unfold InputsFsValid cliKeygenDirInputs
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with hpd | hcd
    · have hok : ∀ x ∈ partyDirs, (Arm64.hasLeadingSlash x || Arm64.hasDotDot x) = false := by
        decide
      simp [hok d hpd]
    · cases cmd with
      | init a dirB =>
          simp only [List.mem_singleton] at hcd
          rw [hcd, hcmd a dirB rfl]; decide
      | _ => simp at hcd
  · rw [List.any_eq_false]
    intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (h1 | h2) | rfl
    · obtain ⟨hp, hlen⟩ := hdir f h1
      obtain ⟨hL, hD⟩ := loadable_cliKeygenPartyPaths P n f.1 hp
      have hmax : f.2.length ≤ Arm64.MAX_LFS_FILESIZE := le_trans hlen fileCapBytes_le_maxLfs
      simp [hL, hD, hmax]
    · obtain ⟨hL, hD, hlen⟩ := hextra f h2
      have hmax : f.2.length ≤ Arm64.MAX_LFS_FILESIZE := le_trans hlen fileCapBytes_le_maxLfs
      simp [hL, hD, hmax]
    · have hL : Arm64.hasLeadingSlash coinsFile = false := by decide
      have hD : Arm64.hasDotDot coinsFile = false := by decide
      have hmax : coins.length ≤ Arm64.MAX_LFS_FILESIZE := le_trans hcoins fileCapBytes_le_maxLfs
      simp [hL, hD, hmax]

/-! ### `KeygenPartyShape`, `KeygenDirInv`, and preservation across `keygen` / `init` / `send` / `recv` -/

private def KeygenPartyShape (P : Party) (n : Nat) (st : PqParty) : Prop :=
  st.party = P ∧
  st.signed.map Prod.fst = [1#32] ∧
  st.oneTime.map Prod.fst = (List.range n).map (fun k => BitVec.ofNat 32 (k + 1)) ∧
  st.kyberOneTime.map Prod.fst = (List.range n).map (fun k => BitVec.ofNat 32 (k + 2)) ∧
  st.kyberLastResort.map Prod.fst = [1#32]

private def KeygenDirInv (W : PEParams) (P : Party) (n : Nat) (st : PqParty)
    (dir : List (String × List (BitVec 8))) : Prop :=
  KeygenPartyShape P n st ∧
  PqxdhPartyInSpecDomain W st ∧
  (∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n ∧ f.2.length ≤ fileCapBytes) ∧
  DirReadEquiv (filesOf (encodeDir W st)) (filesOf dir)

private theorem isPublicPath_of_encodeDir (W : PEParams) (st : PqParty) :
    ∀ f ∈ encodeDir W st, isPublicPath f.1 = false := by
  intro f hf
  unfold isPublicPath
  have hkg := isKeygenFsKey_encodeDir W st f hf
  rcases hkg with ⟨r, hr, hr'⟩ | ⟨d, a, hda, hd'⟩ | ⟨r, hr, _⟩ | ⟨d, a, hda, _⟩
  · rw [hr]; have hne : r ≠ "public" := (kgRoot_not_sub hr').2
    split
    · rename_i h'; injection h' with h1; exact absurd h1 hne
    · rfl
  · rw [hda]; have hne : d ≠ "public" := by clear hf hda a W st f; revert d hd'; decide
    split
    · rename_i h'; injection h' with h1; exact absurd h1 hne
    · rfl
  · exfalso
    unfold encodeDir at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;>
        simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile] at hr
    · cases hp : st.peerId <;> simp [hp] at h2; subst h2; simp [norm_identityFile_party] at hr
    · cases hs : st.session <;> simp [hs] at h3; subst h3; simp [norm_sessionFile_party] at hr
    · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_signedPreKeyFile] at hr
    · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hr
    · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hr
    · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
      rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
      rcases hfl with rfl | rfl <;> simp [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hr
  · exfalso
    unfold encodeDir at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;>
        simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile] at hda
    · cases hp : st.peerId <;> simp [hp] at h2; subst h2; simp [norm_identityFile_party] at hda
    · cases hs : st.session <;> simp [hs] at h3; subst h3; simp [norm_sessionFile_party] at hda
    · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_signedPreKeyFile] at hda
    · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hda
    · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hda
    · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
      rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
      rcases hfl with rfl | rfl <;> simp [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hda

private theorem encodeDir_path_mem_partyPaths {W : PEParams} {P : Party} {n : Nat} {st : PqParty}
    (hsh : KeygenPartyShape P n st) :
    ∀ f ∈ encodeDir W st, f.1 ∈ cliKeygenPartyPaths P n := by
  obtain ⟨hP, hsig, hot, hkot, hklr⟩ := hsh
  intro f hf
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  unfold cliKeygenPartyPaths cliKeygenAllPaths
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl <;> simp
  · cases hp : st.peerId <;> simp [hp] at h2; subst h2; rw [hP]; simp
  · cases hs : st.session <;> simp [hs] at h3; subst h3; rw [hP]
    exact List.mem_append_left _ (by simp [keygenPartyAddress, partyAddress])
  · rcases List.mem_map.mp h4 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi : i ∈ st.signed.map Prod.fst := List.mem_map.mpr ⟨(i, k), hmem, rfl⟩
    rw [hsig, List.mem_singleton] at hi; subst hi; simp
  · rcases List.mem_map.mp h5 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi : i ∈ st.oneTime.map Prod.fst := List.mem_map.mpr ⟨(i, k), hmem, rfl⟩
    rw [hot, List.mem_map] at hi; rcases hi with ⟨j, hj, rfl⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))))
  · rcases List.mem_map.mp h6 with ⟨⟨i, k⟩, hmem, rfl⟩
    have hi : i ∈ st.kyberOneTime.map Prod.fst := List.mem_map.mpr ⟨(i, k), hmem, rfl⟩
    rw [hkot, List.mem_map] at hi; rcases hi with ⟨j, hj, rfl⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))))
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, k, s⟩, hmem, rfl⟩
    have hi : i ∈ st.kyberLastResort.map Prod.fst := List.mem_map.mpr ⟨(i, k, s), hmem, rfl⟩
    rw [hklr, List.mem_singleton] at hi; subst hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl <;> simp

private theorem encodeDir_noBundle (W : PEParams) (st : PqParty) : NoBundleFiles (encodeDir W st) := by
  intro f hf a hbun
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl <;>
      simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile] at hbun
  · cases hp : st.peerId <;> simp [hp] at h2; subst h2; simp [norm_identityFile_party] at hbun
  · cases hs : st.session <;> simp [hs] at h3; subst h3; simp [norm_sessionFile_party] at hbun
  · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_signedPreKeyFile] at hbun
  · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hbun
  · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hbun
  · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl <;> simp [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hbun

private theorem partyPaths_noBundle (P : Party) (n : Nat)
    {dir : List (String × List (BitVec 8))}
    (hdir : ∀ f ∈ dir, f.1 ∈ cliKeygenPartyPaths P n) : NoBundleFiles dir := by
  intro f hf a hbun
  have hp := hdir f hf
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (h1 | h2) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rw [h1] at hbun; simp [norm_identityFile_party] at hbun
  · rw [h2] at hbun
    change Arm64.normalizePath (sessionFile (partyAddress P.other)) = _ at hbun
    simp [norm_sessionFile_party] at hbun
  · rcases h1 with h | h | h | h | h | h <;> rw [h] at hbun <;>
      simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
        norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hbun
  · rcases List.mem_map.mp h2 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_oneTimePreKeyFile] at hbun
  · rcases List.mem_map.mp h3 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_oneTimeKyberPreKeyFile] at hbun
  · rcases h4 with h | h | h | h <;> rw [h] at hbun <;>
      simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hbun
  · rcases List.mem_map.mp h5 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_publicOneTimePreKeyFile] at hbun
  · rcases List.mem_map.mp h6 with ⟨k, _, h⟩; rw [← h] at hbun; simp [norm_publicOneTimeKyberPreKeyFile] at hbun

private theorem dirReadEquiv_append_right {l₁ l₂ extra : List (String × List (BitVec 8))}
    (hkeys₁ : ∀ f ∈ l₁, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys₂ : ∀ f ∈ l₂, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeysE : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hdreq : DirReadEquiv (filesOf l₁) (filesOf l₂)) :
    DirReadEquiv (filesOf (l₁ ++ extra)) (filesOf (l₂ ++ extra)) := by
  have hpoint : ∀ p : String,
      filesOf (l₁ ++ extra) p =
        match (extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd with
        | some bs => some bs
        | none => filesOf l₁ p := by
    intro p
    by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
    · rw [filesOf_eq_last_kg (l₁ ++ extra) p hp
            (fun f hf => (List.mem_append.mp hf).elim (hkeys₁ f) (hkeysE f)),
          filesOf_eq_last_kg l₁ p hp hkeys₁,
          List.reverse_append, List.find?_append]
      cases extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) <;> rfl
    · rw [filesOf_of_not_isKeygenFsKey (l₁ ++ extra) p
            (fun f hf => (List.mem_append.mp hf).elim (hkeys₁ f) (hkeysE f)) hp,
          filesOf_of_not_isKeygenFsKey l₁ p hkeys₁ hp]
      have hnone : extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none := by
        rw [List.find?_eq_none]
        intro e he hmatch
        exact hp (eq_of_beq hmatch ▸ hkeysE e (List.mem_reverse.mp he))
      simp [hnone]
  have hpoint₂ : ∀ p : String,
      filesOf (l₂ ++ extra) p =
        match (extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p)).map Prod.snd with
        | some bs => some bs
        | none => filesOf l₂ p := by
    intro p
    by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
    · rw [filesOf_eq_last_kg (l₂ ++ extra) p hp
            (fun f hf => (List.mem_append.mp hf).elim (hkeys₂ f) (hkeysE f)),
          filesOf_eq_last_kg l₂ p hp hkeys₂,
          List.reverse_append, List.find?_append]
      cases extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) <;> rfl
    · rw [filesOf_of_not_isKeygenFsKey (l₂ ++ extra) p
            (fun f hf => (List.mem_append.mp hf).elim (hkeys₂ f) (hkeysE f)) hp,
          filesOf_of_not_isKeygenFsKey l₂ p hkeys₂ hp]
      have hnone : extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none := by
        rw [List.find?_eq_none]
        intro e he hmatch
        exact hp (eq_of_beq hmatch ▸ hkeysE e (List.mem_reverse.mp he))
      simp [hnone]
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    rw [hpoint p, hpoint₂ p, hdreq.1 p hnpub hnbk]
  · intro idx
    rw [hpoint (baseKeysFile idx), hpoint₂ (baseKeysFile idx)]
    cases (extra.reverse.find?
      (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath (baseKeysFile idx))).map Prod.snd with
    | some bs => rfl
    | none => exact hdreq.2 idx

private theorem isPublicPath_encodePublicDir (pub : KeygenPublicDir) :
    ∀ f ∈ encodePublicDir pub, isPublicPath f.1 = true := by
  intro f hf
  unfold encodePublicDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  unfold isPublicPath
  rcases hf with ((h1 | h2) | h3)
  · rcases h1 with rfl | rfl | rfl | rfl <;>
      simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile]
  · rcases List.mem_map.mp h2 with ⟨⟨i, _⟩, _, rfl⟩
    simp [norm_publicOneTimePreKeyFile]
  · rcases List.mem_map.mp h3 with ⟨⟨i, _, _⟩, _, rfl⟩
    simp [norm_publicOneTimeKyberPreKeyFile]

private theorem baseKeys_norm_inj {i j : BitVec 32}
    (h : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile j)) : i = j := by
  rw [norm_baseKeysFile, norm_baseKeysFile] at h
  injection h with _ h2
  injection h2 with h3
  have hst := congrArg String.toList h3
  simp only [String.toList_append, List.append_cancel_right_eq] at hst
  exact BitVec.eq_of_toNat_eq (toString_nat_inj (String.ext hst))

private theorem filesOf_encodeDir_eq_encodeKeygenOut_of_nonPublic (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    DirReadEquiv (filesOf (encodeDir W r.1)) (filesOf dir) := by
  dsimp only
  set r := pqKeygenModel W xeddsaSign P n t
  set encOut := encodeKeygenOut W r.1 r.2 t.toList
  have hkeys_out := isKeygenFsKey_encodeKeygenOut W r.1 r.2 t.toList
  have hnd_out := encodeKeygenOut_norm_nodup W xeddsaSign P hn t
  have hkeys_dir := isKeygenFsKey_encodeDir W r.1
  have hnd_all := cliKeygenAllPaths_norm_nodup hn
  have hkeys_all := isKeygenFsKey_cliKeygenAllPaths n
  have hst_shape : KeygenPartyShape P n r.1 := by
    unfold KeygenPartyShape r pqKeygenModel
    simp [List.map_map, Function.comp_def]
  have hmem_iff : ∀ (p : String) (bs : List (BitVec 8)),
      isPublicPath p = false → ¬ isBaseKeysPath p →
      Arm64.normalizePath p ≠ Arm64.normalizePath coinsFile →
      ((p, bs) ∈ encodeDir W r.1 ↔ (p, bs) ∈ encOut) := by
    intro p bs hnpub hnbk hncoins
    have hpub_no : (p, bs) ∉ encodePublicDir r.2 := fun hm => by
      have htr := isPublicPath_encodePublicDir r.2 (p, bs) hm
      rw [htr] at hnpub; cases hnpub
    have hcoins_no : (p, bs) ≠ (coinsFile, t.toList) := fun h =>
      hncoins (congrArg Arm64.normalizePath (congrArg Prod.fst h))
    have hklr_eq : ∃ klr, r.1.kyberLastResort = [(1#32, klr, [])] := ⟨_, rfl⟩
    obtain ⟨klr, hklr⟩ := hklr_eq
    have hbk_no : p ≠ baseKeysFile 1#32 := fun h => hnbk ⟨1#32, congrArg Arm64.normalizePath h⟩
    unfold encOut encodeKeygenOut encodeKeygenOutFor encodeDir encodeDirForNoEmptyBaseKeys
    rw [hklr]
    simp only [List.mem_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.isEmpty_nil, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false, hpub_no, hcoins_no, false_or,
      Prod.mk.injEq, hbk_no, false_and]
  have henc_paths : ((encodeDir W r.1).map Prod.fst) =
      [addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
      (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
      (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
      [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32] := by
    unfold r pqKeygenModel encodeDir
    simp [List.map_map, Function.comp_def, List.append_assoc]
  have hencDir_nd : ((encodeDir W r.1).map (fun f => Arm64.normalizePath f.1)).Nodup := by
    have hsub2 : ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
        (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
        (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
        [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32]).Sublist
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
           publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
           publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.append_left
          (List.Sublist.append_left (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
            (List.nil_sublist _))) _) _))))
    have hperm2 : List.Perm
        ([addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32] ++
          (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
          [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32, publicIdentityKeyFile,
           publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
           publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        (cliKeygenAllPaths n) := by
      unfold cliKeygenAllPaths
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
      have hcomm := List.perm_append_comm
        (l₁ := (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        (l₂ := [lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32])
      simpa [List.append_assoc] using List.Perm.append_right
        ([publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile 1#32,
          publicLastResortKyberPreKeyFile 1#32] ++
          (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
          (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))))
        hcomm
    have hmap : (encodeDir W r.1).map (fun f => Arm64.normalizePath f.1) =
        ((encodeDir W r.1).map Prod.fst).map Arm64.normalizePath := by rw [List.map_map]; rfl
    rw [hmap, henc_paths]
    exact (hsub2.map Arm64.normalizePath).nodup ((hperm2.map Arm64.normalizePath).nodup_iff.mpr hnd_all)
  refine ⟨?_, ?_⟩
  · intro p hnpub hnbk
    rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_all hkeys_all]
    cases hfind : (cliKeygenAllPaths n).find? (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
    | some q =>
        have hq_mem : q ∈ cliKeygenAllPaths n := List.mem_of_find?_eq_some hfind
        have hqp : Arm64.normalizePath q = Arm64.normalizePath p := by
          have hb := List.find?_some (p := fun q => Arm64.normalizePath q == Arm64.normalizePath p) hfind
          exact eq_of_beq hb
        have hq_npub : isPublicPath q = false := by unfold isPublicPath at hnpub ⊢; rw [hqp]; exact hnpub
        have hq_nbk : ¬ isBaseKeysPath q := fun ⟨i, hi⟩ => hnbk ⟨i, hqp ▸ hi⟩
        have hq_ncoins : Arm64.normalizePath q ≠ Arm64.normalizePath coinsFile := by
          intro hqeq
          rw [norm_coinsFile] at hqeq
          unfold cliKeygenAllPaths at hq_mem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
          rcases hq_mem with (((((h1 | h2) | h3) | h4) | h5) | h6)
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
                norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hqeq
          · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [norm_oneTimePreKeyFile] at hqeq
          · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile] at hqeq
          · rcases h4 with rfl | rfl | rfl | rfl <;>
              simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
                norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hqeq
          · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [norm_publicOneTimePreKeyFile] at hqeq
          · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile] at hqeq
        have hpk := hqp ▸ hkeys_all q hq_mem
        have hfiles_p_eq_q : filesOf (encodeDir W r.1) p = filesOf (encodeDir W r.1) q := by
          rw [filesOf_eq_last_kg _ p hpk hkeys_dir, filesOf_eq_last_kg _ q (hkeys_all q hq_mem) hkeys_dir, hqp]
        rw [hfiles_p_eq_q]
        dsimp only
        cases hres : filesOf encOut q with
        | some bs =>
            have hres' := hres
            rw [filesOf_eq_last_kg encOut q (hkeys_all q hq_mem) hkeys_out] at hres'
            cases hf2 : encOut.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
            | none => simp [hf2] at hres'
            | some e =>
                simp only [hf2, Option.map_some, Option.some.injEq] at hres'; subst hres'
                have he_mem : e ∈ encOut := List.mem_reverse.mp (List.mem_of_find?_eq_some hf2)
                have he_eq : Arm64.normalizePath e.1 = Arm64.normalizePath q := by
                  have hb := List.find?_some (p := fun e : String × List (BitVec 8) =>
                    Arm64.normalizePath e.1 == Arm64.normalizePath q) hf2
                  exact eq_of_beq hb
                have he_npub : isPublicPath e.1 = false := by unfold isPublicPath at hq_npub ⊢; rw [he_eq]; exact hq_npub
                have he_nbk : ¬ isBaseKeysPath e.1 := fun ⟨i, hi⟩ => hq_nbk ⟨i, he_eq ▸ hi⟩
                have he_ncoins : Arm64.normalizePath e.1 ≠ Arm64.normalizePath coinsFile := he_eq ▸ hq_ncoins
                have he_dir : e ∈ encodeDir W r.1 := (hmem_iff e.1 e.2 he_npub he_nbk he_ncoins).mpr he_mem
                have hfe := filesOf_mem_of_norm_nodup hkeys_dir hencDir_nd he_dir
                rw [filesOf_eq_last_kg _ q (hkeys_all q hq_mem) hkeys_dir, ← he_eq,
                  ← filesOf_eq_last_kg _ e.1 (hkeys_dir e he_dir) hkeys_dir, hfe]
        | none =>
            by_contra hne
            cases h2 : filesOf (encodeDir W r.1) q with
            | none => exact hne h2
            | some bs =>
                rw [filesOf_eq_last_kg _ q (hkeys_all q hq_mem) hkeys_dir] at h2
                cases hf2 : (encodeDir W r.1).reverse.find?
                    (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
                | none => simp [hf2] at h2
                | some e =>
                    have he_mem : e ∈ encodeDir W r.1 := List.mem_reverse.mp (List.mem_of_find?_eq_some hf2)
                    have he_eq : Arm64.normalizePath e.1 = Arm64.normalizePath q := by
                      have hb := List.find?_some (p := fun e : String × List (BitVec 8) =>
                        Arm64.normalizePath e.1 == Arm64.normalizePath q) hf2
                      exact eq_of_beq hb
                    have he_npub : isPublicPath e.1 = false := by unfold isPublicPath at hq_npub ⊢; rw [he_eq]; exact hq_npub
                    have he_nbk : ¬ isBaseKeysPath e.1 := fun ⟨i, hi⟩ => hq_nbk ⟨i, he_eq ▸ hi⟩
                    have he_ncoins : Arm64.normalizePath e.1 ≠ Arm64.normalizePath coinsFile := he_eq ▸ hq_ncoins
                    have he_out : e ∈ encOut := (hmem_iff e.1 e.2 he_npub he_nbk he_ncoins).mp he_mem
                    have hfe := filesOf_mem_of_norm_nodup hkeys_out hnd_out he_out
                    rw [filesOf_eq_last_kg encOut q (hkeys_all q hq_mem) hkeys_out, ← he_eq,
                      ← filesOf_eq_last_kg encOut e.1 (hkeys_out e he_out) hkeys_out, hfe] at hres
                    cases hres
    | none =>
        have hnot_all : ∀ q ∈ cliKeygenAllPaths n, Arm64.normalizePath q ≠ Arm64.normalizePath p := by
          intro q hq heq
          have := List.find?_eq_none.mp hfind q hq
          exact this (beq_iff_eq.mpr heq)
        by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
        · refine filesOf_miss_kg (encodeDir W r.1) p hpk hkeys_dir ?_
          intro f hf heq
          have hf_fst : f.1 ∈ (encodeDir W r.1).map Prod.fst := List.mem_map_of_mem hf
          rw [henc_paths] at hf_fst
          have hf_in_all : f.1 ∈ cliKeygenAllPaths n := by
            unfold cliKeygenAllPaths
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf_fst ⊢
            rcases hf_fst with (((h1 | h2) | h3) | h4)
            · rcases h1 with h | h | h | h <;> rw [h] <;> simp
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
            · rcases h4 with h | h <;> rw [h] <;> simp
          exact hnot_all f.1 hf_in_all heq.symm
        · exact filesOf_of_not_isKeygenFsKey (encodeDir W r.1) p hkeys_dir hpk
  · intro idx
    rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_all hkeys_all]
    have hbk_kg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
      Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys",
        norm_baseKeysFile idx, by decide⟩)
    by_cases h1 : idx = 1#32
    · subst h1
      have hdir_bk : filesOf (encodeDir W r.1) (baseKeysFile 1#32) = some [] := by
        have hmem : (baseKeysFile 1#32, ([] : List (BitVec 8))) ∈ encodeDir W r.1 := by
          unfold encodeDir r pqKeygenModel; simp [baseKeysBytes]
        exact filesOf_mem_of_norm_nodup hkeys_dir hencDir_nd hmem
      have hout_bk : filesOf encOut (baseKeysFile 1#32) = none := by
        refine filesOf_miss_kg encOut (baseKeysFile 1#32) hbk_kg hkeys_out ?_
        intro f hf heq
        have hmem_fst : f.1 ∈ encOut.map Prod.fst := List.mem_map_of_mem hf
        rw [show encOut.map Prod.fst = _ from encodeKeygenOut_paths_eq W xeddsaSign P n t] at hmem_fst
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_fst
        rcases hmem_fst with (((((ha | hb) | hc) | hd) | he) | hg)
        · rcases ha with h | h | h | h | h <;> rw [h] at heq <;>
            simp [norm_baseKeysFile, norm_coinsFile, norm_addressFile, norm_identityKeyPairFile,
              norm_registrationIdFile, norm_signedPreKeyFile] at heq
        · rcases List.mem_map.mp hb with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_oneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hc with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_oneTimeKyberPreKeyFile] at heq
        · rcases hd with h | h | h | h | h <;> rw [h] at heq
          · rw [norm_baseKeysFile, norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ heq2; injection heq2 with heq3
            exact toString_ne_baseKeys _ _ heq3.symm
          · simp [norm_baseKeysFile, norm_publicIdentityKeyFile] at heq
          · simp [norm_baseKeysFile, norm_publicRegistrationIdFile] at heq
          · simp [norm_baseKeysFile, norm_publicSignedPreKeyFile] at heq
          · simp [norm_baseKeysFile, norm_publicLastResortKyberPreKeyFile] at heq
        · rcases List.mem_map.mp he with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_publicOneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hg with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_publicOneTimeKyberPreKeyFile] at heq
      rw [hdir_bk]
      cases hfind : (cliKeygenAllPaths n).find?
          (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) with
      | none => rfl
      | some q =>
          have hqp : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile 1#32) := by
            have hb := List.find?_some (p := fun q =>
              Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) hfind
            exact eq_of_beq hb
          have hfq : filesOf encOut q = none := by
            rw [filesOf_eq_last_kg encOut q (hqp ▸ hbk_kg) hkeys_out, hqp,
              ← filesOf_eq_last_kg encOut (baseKeysFile 1#32) hbk_kg hkeys_out, hout_bk]
          dsimp only; rw [hfq]; rfl
    · have hdir_none : filesOf (encodeDir W r.1) (baseKeysFile idx) = none := by
        refine filesOf_miss_kg (encodeDir W r.1) (baseKeysFile idx) hbk_kg hkeys_dir ?_
        intro f hf heq
        have hmem_fst := encodeDir_path_mem_partyPaths hst_shape f hf
        unfold cliKeygenPartyPaths cliKeygenAllPaths at hmem_fst
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_fst
        rcases hmem_fst with (h | h) | (((((ha | hb) | hc) | hd) | he) | hg)
        · rw [h] at heq; simp [norm_baseKeysFile, norm_identityFile_party] at heq
        · rw [h] at heq
          change Arm64.normalizePath (baseKeysFile idx) = Arm64.normalizePath (sessionFile (partyAddress P.other)) at heq
          simp [norm_baseKeysFile, norm_sessionFile_party] at heq
        · rcases ha with h | h | h | h | h | h <;> rw [h] at heq
          · simp [norm_baseKeysFile, norm_addressFile] at heq
          · simp [norm_baseKeysFile, norm_identityKeyPairFile] at heq
          · simp [norm_baseKeysFile, norm_registrationIdFile] at heq
          · simp [norm_baseKeysFile, norm_signedPreKeyFile] at heq
          · rw [norm_baseKeysFile, norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ heq2; injection heq2 with heq3
            exact toString_ne_baseKeys _ _ heq3.symm
          · exact h1 (baseKeys_norm_inj heq)
        · rcases List.mem_map.mp hb with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_oneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hc with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_oneTimeKyberPreKeyFile] at heq
        · rcases hd with h | h | h | h <;> rw [h] at heq <;>
            simp [norm_baseKeysFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
              norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at heq
        · rcases List.mem_map.mp he with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_publicOneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hg with ⟨k, _, h⟩; rw [← h] at heq
          simp [norm_baseKeysFile, norm_publicOneTimeKyberPreKeyFile] at heq
      have hfind_none : (cliKeygenAllPaths n).find?
          (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile idx)) = none := by
        rw [List.find?_eq_none]
        intro q hq hmatch
        have heq := eq_of_beq hmatch
        unfold cliKeygenAllPaths at hq
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (((((ha | hb) | hc) | hd) | he) | hg)
        · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [norm_baseKeysFile, norm_addressFile] at heq
          · simp [norm_baseKeysFile, norm_identityKeyPairFile] at heq
          · simp [norm_baseKeysFile, norm_registrationIdFile] at heq
          · simp [norm_baseKeysFile, norm_signedPreKeyFile] at heq
          · rw [norm_baseKeysFile, norm_lastResortKyberPreKeyFile] at heq
            injection heq with _ heq2; injection heq2 with heq3
            exact toString_ne_baseKeys _ _ heq3
          · exact h1 (baseKeys_norm_inj heq.symm)
        · rcases List.mem_map.mp hb with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_oneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hc with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_oneTimeKyberPreKeyFile] at heq
        · rcases hd with rfl | rfl | rfl | rfl <;>
            simp [norm_baseKeysFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
              norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at heq
        · rcases List.mem_map.mp he with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_publicOneTimePreKeyFile] at heq
        · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩; simp [norm_baseKeysFile, norm_publicOneTimeKyberPreKeyFile] at heq
      rw [hdir_none, hfind_none]

private theorem encodePublicDir_len_le (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    ∀ f ∈ encodePublicDir (pqKeygenModel W xeddsaSign P n t).2, f.2.length ≤ fileCapBytes := by
  intro f hf
  unfold pqKeygenModel encodePublicDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.map_map, Function.comp_def] at hf
  unfold fileCapBytes
  rcases hf with ((h1 | h2) | h3)
  · rcases h1 with rfl | rfl | rfl | rfl <;> simp [djbKey, kyberKey, le32]
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
    simp [le32, djbKey]
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
    simp [le32, kyberKey]

private theorem encodeKeygenOut_len_le (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    ∀ f ∈ encodeKeygenOut W r.1 r.2 t.toList, f.2.length ≤ fileCapBytes := by
  dsimp only
  have hwf := pqKeygenModel_inSpecDomain W xeddsaSign P n hn t
  intro f hf
  unfold encodeKeygenOut encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | hdir) | hpub
  · have ht : t.toList.length = keygenTapeLen n := t.2
    dsimp only
    rw [ht]
    unfold keygenTapeLen fileCapBytes
    omega
  · have hmem_enc : f ∈ encodeDir W (pqKeygenModel W xeddsaSign P n t).1 ∧
        ∀ i, f.1 ≠ baseKeysFile i := by
      unfold encodeDirForNoEmptyBaseKeys at hdir
      have hklr_empty : ∃ klr, (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort = [(1#32, klr, [])] :=
        ⟨_, rfl⟩
      have hpeer_none : (pqKeygenModel W xeddsaSign P n t).1.peerId = none := rfl
      have hsess_none : (pqKeygenModel W xeddsaSign P n t).1.session = none := rfl
      obtain ⟨klr, hklr⟩ := hklr_empty
      rw [hklr, hpeer_none, hsess_none] at hdir
      simp only [List.mem_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.isEmpty_nil, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hdir
      refine ⟨?_, ?_⟩
      · unfold encodeDir; rw [hklr, hpeer_none, hsess_none]
        simp only [List.mem_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hdir with ((((h1 | h4) | h5) | h6) | rfl)
        · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6)
        · exact Or.inr (Or.inl rfl)
      · intro idx heq
        have heq_n := congrArg Arm64.normalizePath heq
        rcases hdir with ((((h1 | h4) | h5) | h6) | rfl)
        · rcases h1 with rfl | rfl | rfl <;>
            simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
              norm_baseKeysFile] at heq_n
        · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
          simp [norm_signedPreKeyFile, norm_baseKeysFile] at heq_n
        · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
          simp [norm_oneTimePreKeyFile, norm_baseKeysFile] at heq_n
        · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
          simp [norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at heq_n
        · rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at heq_n
          injection heq_n with _ h2; injection h2 with h3
          exact toString_ne_baseKeys _ _ h3
    exact (hwf.2.1 f hmem_enc.1).2 hmem_enc.2
  · exact encodePublicDir_len_le W xeddsaSign P n t f hpub

private theorem keygenDirInv_after_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    KeygenDirInv W P n r.1 dir := by
  dsimp only
  refine ⟨?_, pqKeygenModel_inSpecDomain W xeddsaSign P n hn t, ?_,
    filesOf_encodeDir_eq_encodeKeygenOut_of_nonPublic W xeddsaSign P hn t⟩
  · unfold KeygenPartyShape pqKeygenModel
    simp [List.map_map, Function.comp_def]
  · intro f hf
    rw [cliKeygenReadBack, List.mem_filterMap] at hf
    rcases hf with ⟨q, hq, hmap⟩
    cases hfq : filesOf (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
        (pqKeygenModel W xeddsaSign P n t).2 t.toList) q with
    | none => simp [hfq] at hmap
    | some bs =>
        simp only [hfq, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        refine ⟨by unfold cliKeygenPartyPaths; exact List.mem_append_right _ hq, ?_⟩
        have hkg := isKeygenFsKey_cliKeygenAllPaths n q hq
        rw [filesOf_eq_last_kg _ q hkg (isKeygenFsKey_encodeKeygenOut W _ _ _)] at hfq
        cases hf2 : (encodeKeygenOut W (pqKeygenModel W xeddsaSign P n t).1
            (pqKeygenModel W xeddsaSign P n t).2 t.toList).reverse.find?
            (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
        | none => simp [hf2] at hfq
        | some e =>
            simp only [hf2, Option.map_some, Option.some.injEq] at hfq
            rw [← hfq]
            exact encodeKeygenOut_len_le W xeddsaSign P hn t e
              (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))

private theorem filesOf_filter_ne_addr {dir : List (String × List (BitVec 8))}
    (hkeys : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1))
    {p : String} (hnp : Arm64.normalizePath p ≠ Arm64.normalizePath addressFile)
    (hdir_addr : ∀ f ∈ dir, Arm64.normalizePath f.1 = Arm64.normalizePath addressFile → f.1 = addressFile) :
    filesOf (dir.filter (·.1 != addressFile)) p = filesOf dir p := by
  have hkeys_f : ∀ f ∈ dir.filter (·.1 != addressFile), IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => hkeys f (List.mem_of_mem_filter hf)
  by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hp hkeys_f, filesOf_eq_last_kg _ p hp hkeys]
    rw [← List.filter_reverse]
    have hrev_addr : ∀ f ∈ dir.reverse,
        Arm64.normalizePath f.1 = Arm64.normalizePath addressFile → f.1 = addressFile :=
      fun f hf => hdir_addr f (List.mem_reverse.mp hf)
    generalize dir.reverse = l at hrev_addr
    induction l with
    | nil => simp
    | cons hd tl ih =>
        rw [List.filter_cons]
        by_cases hha : (hd.1 != addressFile) = true
        · simp only [hha, ↓reduceIte, List.find?_cons]
          by_cases hmatch : (Arm64.normalizePath hd.1 == Arm64.normalizePath p) = true
          · simp [hmatch]
          · simp only [Bool.not_eq_true] at hmatch
            simp only [hmatch]
            exact ih (fun f hf => hrev_addr f (List.Mem.tail _ hf))
        · simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hha
          have hne : (Arm64.normalizePath addressFile == Arm64.normalizePath p) = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm hnp)
          simp only [hha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne]
          exact ih (fun f hf => hrev_addr f (List.Mem.tail _ hf))
  · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_f hp, filesOf_of_not_isKeygenFsKey _ p hkeys hp]

private theorem textBytes_partyAddressA_len_le :
    (textBytes (keygenPartyAddress .A).text).length ≤ fileCapBytes := by
  have hwf := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .A 0 (by omega)
    (List.Vector.replicate (keygenTapeLen 0) 0#8)
  have hmem : (addressFile, textBytes (partyAddress .A).text) ∈
      encodeDir realPEParams (pqKeygenModel realPEParams realXeddsaSignVec .A 0
        (List.Vector.replicate (keygenTapeLen 0) 0#8)).1 := by
    unfold encodeDir pqKeygenModel; simp
  have hne : ∀ i, addressFile ≠ baseKeysFile i := fun i h => by
    have h' := congrArg Arm64.normalizePath h
    simp [norm_addressFile, norm_baseKeysFile] at h'
  exact (hwf.2.1 _ hmem).2 hne

private theorem keygenDirInv_dirA_init {W : PEParams} {n : Nat}
    {st : PqParty} {dir : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv W .B n st dir)
    (hpeer : st.peerId = none) (hsess : st.session = none)
    (hdir_all : ∀ f ∈ dir, f.1 ∈ cliKeygenAllPaths n)
    (ikB : List.Vector (BitVec 8) 32) :
    let stA : PqParty := { st with party := .A, peerId := some ⟨⟨ikB⟩⟩ }
    let dirA : List (String × List (BitVec 8)) :=
      dir.filter (·.1 != addressFile) ++
        [(addressFile, CryptoVerification.SignalSession.textBytes (keygenPartyAddress .A).text),
         (identityFile (partyAddressName .B), djbKey ikB)]
    KeygenDirInv W .A n stA dirA := by
  dsimp only
  obtain ⟨hsh, hwf, hmem_dir, hdreq⟩ := hInv
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenAllPaths n f.1 (hdir_all f hf)
  have hkeys_st : ∀ f ∈ encodeDir W st, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    isKeygenFsKey_encodeDir W st
  set stA : PqParty := { st with party := .A, peerId := some ⟨⟨ikB⟩⟩ }
  set extra : List (String × List (BitVec 8)) :=
    [(addressFile, textBytes (keygenPartyAddress .A).text),
     (identityFile (partyAddressName .B), djbKey ikB)]
  set dirA := dir.filter (·.1 != addressFile) ++ extra
  have hkeys_stA : ∀ f ∈ encodeDir W stA, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    isKeygenFsKey_encodeDir W stA
  have hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact Or.inl ⟨"address", norm_addressFile, by decide⟩
    · exact Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, by decide⟩)
  have hkeys_dirA : ∀ f ∈ dirA, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (fun h => hkeys_dir f (List.mem_of_mem_filter h)) (hkeys_extra f)
  have haddr_len : (textBytes (keygenPartyAddress .A).text).length ≤ fileCapBytes :=
    textBytes_partyAddressA_len_le
  have hid_len : (djbKey ikB).length ≤ fileCapBytes := by simp [djbKey, fileCapBytes]
  have hser_ikB : (CryptoGames.LibsignalSession.IdentityKey.mk ⟨ikB⟩).serialize = djbKey ikB := rfl
  refine ⟨⟨rfl, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2⟩, ?_, ?_, ?_⟩
  · -- PqxdhPartyInSpecDomain W stA
    refine ⟨fun _ _ h => by simp [stA, hsess] at h, ?_, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
    intro f hf
    unfold encodeDir at hf
    simp only [stA, hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((((h1 | h4) | h5) | h6) | h7)
    · rcases h1 with (rfl | rfl | rfl) | rfl
      · exact ⟨lt_of_le_of_lt haddr_len (by unfold fileCapBytes; omega), fun _ => haddr_len⟩
      · exact hwf.2.1 _ (by unfold encodeDir; simp)
      · exact hwf.2.1 _ (by unfold encodeDir; simp)
      · change (CryptoGames.LibsignalSession.IdentityKey.mk ⟨ikB⟩).serialize.length < 2 ^ 31 ∧
          ((∀ i, identityFile (partyAddressName Party.A.other) ≠ baseKeysFile i) →
            (CryptoGames.LibsignalSession.IdentityKey.mk ⟨ikB⟩).serialize.length ≤ fileCapBytes)
        rw [hser_ikB]
        exact ⟨lt_of_le_of_lt hid_len (by unfold fileCapBytes; omega), fun _ => hid_len⟩
    · exact hwf.2.1 f (by unfold encodeDir; simp [h4])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h5])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h6])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h7])
  · -- mem partyPaths & len ≤ fileCapBytes
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · have hm := List.mem_of_mem_filter h1
      exact ⟨by unfold cliKeygenPartyPaths; exact List.mem_append_right _ (hdir_all f hm),
        (hmem_dir f hm).2⟩
    · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨by unfold cliKeygenPartyPaths cliKeygenAllPaths; simp, haddr_len⟩
      · exact ⟨by unfold cliKeygenPartyPaths; simp [Party.other], hid_len⟩
  · -- DirReadEquiv (filesOf (encodeDir W stA)) (filesOf dirA)
    have hdir_addr_eq : ∀ f ∈ dir,
        Arm64.normalizePath f.1 = Arm64.normalizePath addressFile → f.1 = addressFile := by
      intro f hf heq
      have hp := hdir_all f hf
      unfold cliKeygenAllPaths at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · rcases h1 with h | h | h | h | h | h
        · exact h
        · rw [h] at heq; simp [norm_addressFile, norm_identityKeyPairFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_registrationIdFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_signedPreKeyFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_lastResortKyberPreKeyFile] at heq
        · rw [h] at heq; simp [norm_addressFile, norm_baseKeysFile] at heq
      · rcases List.mem_map.mp h2 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_oneTimePreKeyFile] at heq
      · rcases List.mem_map.mp h3 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_oneTimeKyberPreKeyFile] at heq
      · rcases h4 with h | h | h | h <;> rw [h] at heq <;>
          simp [norm_addressFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
            norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at heq
      · rcases List.mem_map.mp h5 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_publicOneTimePreKeyFile] at heq
      · rcases List.mem_map.mp h6 with ⟨k, _, h⟩; rw [← h] at heq; simp [norm_addressFile, norm_publicOneTimeKyberPreKeyFile] at heq
    set tailFiles :=
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
      st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
      st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
      (st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
    have hst_eq : encodeDir W st =
        (addressFile, textBytes (partyAddress st.party).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) :: tailFiles := by
      unfold encodeDir; rw [hpeer, hsess]; simp only [tailFiles, List.append_nil, List.cons_append,
        List.nil_append, List.append_assoc]; rfl
    have hstA_eq : encodeDir W stA =
        (addressFile, textBytes (keygenPartyAddress .A).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) ::
          (identityFile (partyAddressName .B), djbKey ikB) :: tailFiles := by
      unfold encodeDir
      simp only [stA, hsess, Party.other, List.append_nil, List.cons_append, List.nil_append,
        List.append_assoc, tailFiles]
      rfl
    have htail_ne : ∀ f ∈ tailFiles,
        Arm64.normalizePath addressFile ≠ Arm64.normalizePath f.1 ∧
        Arm64.normalizePath (identityFile (partyAddressName .B)) ≠ Arm64.normalizePath f.1 := by
      intro f hf
      simp only [tailFiles, List.mem_append] at hf
      rcases hf with (((h4 | h5) | h6) | h7)
      · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
        exact ⟨by simp [norm_addressFile, norm_signedPreKeyFile],
               by simp [norm_identityFile_party, norm_signedPreKeyFile]⟩
      · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
        exact ⟨by simp [norm_addressFile, norm_oneTimePreKeyFile],
               by simp [norm_identityFile_party, norm_oneTimePreKeyFile]⟩
      · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
        exact ⟨by simp [norm_addressFile, norm_oneTimeKyberPreKeyFile],
               by simp [norm_identityFile_party, norm_oneTimeKyberPreKeyFile]⟩
      · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
        rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
        rcases hfl with rfl | rfl
        · exact ⟨by simp [norm_addressFile, norm_lastResortKyberPreKeyFile],
                 by simp [norm_identityFile_party, norm_lastResortKyberPreKeyFile]⟩
        · exact ⟨by simp [norm_addressFile, norm_baseKeysFile],
                 by simp [norm_identityFile_party, norm_baseKeysFile]⟩
    have hpoint : ∀ p : String,
        (Arm64.normalizePath p = Arm64.normalizePath addressFile →
          filesOf (encodeDir W stA) p = some (textBytes (keygenPartyAddress .A).text) ∧
          filesOf dirA p = some (textBytes (keygenPartyAddress .A).text)) ∧
        (Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName .B)) →
          filesOf (encodeDir W stA) p = some (djbKey ikB) ∧
          filesOf dirA p = some (djbKey ikB)) ∧
        (Arm64.normalizePath p ≠ Arm64.normalizePath addressFile →
          Arm64.normalizePath p ≠ Arm64.normalizePath (identityFile (partyAddressName .B)) →
          filesOf (encodeDir W stA) p = filesOf (encodeDir W st) p ∧
          filesOf dirA p = filesOf dir p) := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · intro hpa
        have hpk : IsKeygenFsKey (Arm64.normalizePath p) := by
          rw [hpa]; exact Or.inl ⟨"address", norm_addressFile, by decide⟩
        refine ⟨?_, ?_⟩
        · have hstA_addr : filesOf (encodeDir W stA) addressFile =
              some (textBytes (keygenPartyAddress .A).text) := by
            rw [hstA_eq]
            refine filesOf_hit_kg [] _ addressFile _ (Or.inl ⟨"address", norm_addressFile, by decide⟩)
              (fun f hf => hkeys_stA f (by rw [hstA_eq]; exact List.Mem.tail _ hf)) ?_
            intro f hf
            simp only [List.mem_cons] at hf
            rcases hf with rfl | rfl | rfl | ht
            · simp [norm_addressFile, norm_identityKeyPairFile]
            · simp [norm_addressFile, norm_registrationIdFile]
            · simp [norm_addressFile, norm_identityFile_party]
            · exact (htail_ne f ht).1
          rw [filesOf_eq_last_kg _ p hpk hkeys_stA, hpa,
            ← filesOf_eq_last_kg _ addressFile (hpa ▸ hpk) hkeys_stA, hstA_addr]
        · have hdirA_addr : filesOf dirA addressFile =
              some (textBytes (keygenPartyAddress .A).text) :=
            filesOf_hit_kg (dir.filter (·.1 != addressFile))
              [(identityFile (partyAddressName .B), djbKey ikB)] addressFile _
              (Or.inl ⟨"address", norm_addressFile, by decide⟩)
              (by intro f hf; rw [List.mem_singleton] at hf; subst hf
                  exact Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, by decide⟩))
              (by intro f hf; rw [List.mem_singleton] at hf; subst hf
                  simp [norm_addressFile, norm_identityFile_party])
          rw [filesOf_eq_last_kg _ p hpk hkeys_dirA, hpa,
            ← filesOf_eq_last_kg _ addressFile (hpa ▸ hpk) hkeys_dirA, hdirA_addr]
      · intro hpi
        have hpk : IsKeygenFsKey (Arm64.normalizePath p) := by
          rw [hpi]; exact Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, by decide⟩)
        refine ⟨?_, ?_⟩
        · have hstA_id : filesOf (encodeDir W stA) (identityFile (partyAddressName .B)) = some (djbKey ikB) := by
            have heq : encodeDir W stA =
                [(addressFile, textBytes (keygenPartyAddress .A).text),
                 (identityKeyPairFile, IdentityKeyPairStructure.encode
                    ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
                 (registrationIdFile, le32 st.me.regId)] ++
                (identityFile (partyAddressName .B), djbKey ikB) :: tailFiles := hstA_eq
            rw [heq]
            exact filesOf_hit_kg _ tailFiles _ _ (hpi ▸ hpk)
              (fun f hf => hkeys_stA f (by rw [heq]; exact List.mem_append_right _ (List.Mem.tail _ hf)))
              (fun f hf => (htail_ne f hf).2)
          rw [filesOf_eq_last_kg _ p hpk hkeys_stA, hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName .B)) (hpi ▸ hpk) hkeys_stA, hstA_id]
        · have hdirA_id : filesOf dirA (identityFile (partyAddressName .B)) = some (djbKey ikB) := by
            have heq : dirA = (dir.filter (·.1 != addressFile) ++
                [(addressFile, textBytes (keygenPartyAddress .A).text)]) ++
                (identityFile (partyAddressName .B), djbKey ikB) :: [] := by
              simp [dirA, extra, List.append_assoc]
            rw [heq]
            exact filesOf_hit_kg _ [] _ _ (hpi ▸ hpk) (by simp) (by simp)
          rw [filesOf_eq_last_kg _ p hpk hkeys_dirA, hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName .B)) (hpi ▸ hpk) hkeys_dirA, hdirA_id]
      · intro hna hni
        refine ⟨?_, ?_⟩
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · rw [filesOf_eq_last_kg _ p hp hkeys_stA, filesOf_eq_last_kg _ p hp hkeys_st, hstA_eq, hst_eq]
            have ha_f : (Arm64.normalizePath addressFile == Arm64.normalizePath p) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hna)
            have hi_f : (Arm64.normalizePath (identityFile (partyAddressName .B)) == Arm64.normalizePath p) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hni)
            simp only [List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil,
              ha_f, hi_f, Option.or_none]
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_stA hp, filesOf_of_not_isKeygenFsKey _ p hkeys_st hp]
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · rw [filesOf_append_kg_right (dir.filter (·.1 != addressFile)) extra p hp hkeys_extra
              (by intro f hf; simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hf
                  rcases hf with rfl | rfl; exact hna; exact hni)]
            exact filesOf_filter_ne_addr hkeys_dir hna hdir_addr_eq
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_dirA hp, filesOf_of_not_isKeygenFsKey _ p hkeys_dir hp]
    refine ⟨?_, ?_⟩
    · intro p hnpub hnbk
      by_cases hpa : Arm64.normalizePath p = Arm64.normalizePath addressFile
      · obtain ⟨h1, h2⟩ := (hpoint p).1 hpa; rw [h1, h2]
      · by_cases hpi : Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName .B))
        · obtain ⟨h1, h2⟩ := (hpoint p).2.1 hpi; rw [h1, h2]
        · obtain ⟨h1, h2⟩ := (hpoint p).2.2 hpa hpi; rw [h1, h2, hdreq.1 p hnpub hnbk]
    · intro idx
      have hna : Arm64.normalizePath (baseKeysFile idx) ≠ Arm64.normalizePath addressFile := by
        simp [norm_baseKeysFile, norm_addressFile]
      have hni : Arm64.normalizePath (baseKeysFile idx) ≠
          Arm64.normalizePath (identityFile (partyAddressName .B)) := by
        simp [norm_baseKeysFile, norm_identityFile_party]
      obtain ⟨h1, h2⟩ := (hpoint (baseKeysFile idx)).2.2 hna hni
      rw [h1, h2, hdreq.2 idx]

private theorem keygenDirInv_dirB_init {W : PEParams} {n : Nat}
    {st : PqParty} {dir : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv W .B n st dir)
    (hpeer : st.peerId = none) (hsess : st.session = none)
    (ikA : List.Vector (BitVec 8) 32) :
    let stB : PqParty := { st with peerId := some ⟨⟨ikA⟩⟩ }
    let dirB : List (String × List (BitVec 8)) :=
      dir ++ [(identityFile (partyAddressName .A), djbKey ikA)]
    KeygenDirInv W .B n stB dirB := by
  dsimp only
  obtain ⟨hsh, hwf, hmem_dir, hdreq⟩ := hInv
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths .B n f.1 (hmem_dir f hf).1
  have hkeys_st : ∀ f ∈ encodeDir W st, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    isKeygenFsKey_encodeDir W st
  set stB : PqParty := { st with peerId := some ⟨⟨ikA⟩⟩ }
  set extra : List (String × List (BitVec 8)) := [(identityFile (partyAddressName .A), djbKey ikA)]
  set dirB := dir ++ extra
  have hkeys_stB : ∀ f ∈ encodeDir W stB, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    isKeygenFsKey_encodeDir W stB
  have hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf; rw [List.mem_singleton] at hf; subst hf
    exact Or.inr (Or.inl ⟨"identities", partyAddressName .A, norm_identityFile_party .A, by decide⟩)
  have hkeys_dirB : ∀ f ∈ dirB, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra f)
  have hid_len : (djbKey ikA).length ≤ fileCapBytes := by simp [djbKey, fileCapBytes]
  have hser_ikA : (CryptoGames.LibsignalSession.IdentityKey.mk ⟨ikA⟩).serialize = djbKey ikA := rfl
  refine ⟨⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2⟩, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ h => by simp [stB, hsess] at h, ?_, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
    intro f hf
    unfold encodeDir at hf
    simp only [stB, hsess, hsh.1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((((h1 | h4) | h5) | h6) | h7)
    · rcases h1 with (rfl | rfl | rfl) | rfl
      · exact hwf.2.1 _ (by unfold encodeDir; rw [hsh.1]; simp)
      · exact hwf.2.1 _ (by unfold encodeDir; rw [hsh.1]; simp)
      · exact hwf.2.1 _ (by unfold encodeDir; rw [hsh.1]; simp)
      · change (CryptoGames.LibsignalSession.IdentityKey.mk ⟨ikA⟩).serialize.length < 2 ^ 31 ∧
          ((∀ i, identityFile (partyAddressName Party.B.other) ≠ baseKeysFile i) →
            (CryptoGames.LibsignalSession.IdentityKey.mk ⟨ikA⟩).serialize.length ≤ fileCapBytes)
        rw [hser_ikA]
        exact ⟨lt_of_le_of_lt hid_len (by unfold fileCapBytes; omega), fun _ => hid_len⟩
    · exact hwf.2.1 f (by unfold encodeDir; simp [h4])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h5])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h6])
    · exact hwf.2.1 f (by unfold encodeDir; simp [h7])
  · intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hmem_dir f h1
    · rw [List.mem_singleton] at h2; subst h2
      exact ⟨by unfold cliKeygenPartyPaths; simp [Party.other], hid_len⟩
  · set tailFiles :=
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
      st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
      st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
      (st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
    have hst_eq : encodeDir W st =
        (addressFile, textBytes (partyAddress .B).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) :: tailFiles := by
      unfold encodeDir; rw [hpeer, hsess, hsh.1]; simp only [tailFiles, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]; rfl
    have hstB_eq : encodeDir W stB =
        (addressFile, textBytes (partyAddress .B).text) ::
          (identityKeyPairFile, IdentityKeyPairStructure.encode
              ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ::
          (registrationIdFile, le32 st.me.regId) ::
          (identityFile (partyAddressName .A), djbKey ikA) :: tailFiles := by
      unfold encodeDir
      simp only [stB, hsess, hsh.1, Party.other, List.append_nil, List.cons_append, List.nil_append,
        List.append_assoc, tailFiles]
      rfl
    have htail_ne : ∀ f ∈ tailFiles,
        Arm64.normalizePath (identityFile (partyAddressName .A)) ≠ Arm64.normalizePath f.1 := by
      intro f hf
      simp only [tailFiles, List.mem_append] at hf
      rcases hf with (((h4 | h5) | h6) | h7)
      · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_identityFile_party, norm_signedPreKeyFile]
      · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_identityFile_party, norm_oneTimePreKeyFile]
      · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩; simp [norm_identityFile_party, norm_oneTimeKyberPreKeyFile]
      · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
        rcases List.mem_map.mp hl with ⟨⟨i, _, _⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
        rcases hfl with rfl | rfl <;>
          simp [norm_identityFile_party, norm_lastResortKyberPreKeyFile, norm_baseKeysFile]
    have hpoint : ∀ p : String,
        (Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName .A)) →
          filesOf (encodeDir W stB) p = some (djbKey ikA) ∧
          filesOf dirB p = some (djbKey ikA)) ∧
        (Arm64.normalizePath p ≠ Arm64.normalizePath (identityFile (partyAddressName .A)) →
          filesOf (encodeDir W stB) p = filesOf (encodeDir W st) p ∧
          filesOf dirB p = filesOf dir p) := by
      intro p
      refine ⟨?_, ?_⟩
      · intro hpi
        have hpk : IsKeygenFsKey (Arm64.normalizePath p) := by
          rw [hpi]; exact Or.inr (Or.inl ⟨"identities", partyAddressName .A, norm_identityFile_party .A, by decide⟩)
        refine ⟨?_, ?_⟩
        · have hstB_id : filesOf (encodeDir W stB) (identityFile (partyAddressName .A)) = some (djbKey ikA) := by
            have heq : encodeDir W stB =
                [(addressFile, textBytes (partyAddress .B).text),
                 (identityKeyPairFile, IdentityKeyPairStructure.encode
                    ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
                 (registrationIdFile, le32 st.me.regId)] ++
                (identityFile (partyAddressName .A), djbKey ikA) :: tailFiles := hstB_eq
            rw [heq]
            exact filesOf_hit_kg _ tailFiles _ _ (hpi ▸ hpk)
              (fun f hf => hkeys_stB f (by rw [heq]; exact List.mem_append_right _ (List.Mem.tail _ hf)))
              htail_ne
          rw [filesOf_eq_last_kg _ p hpk hkeys_stB, hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName .A)) (hpi ▸ hpk) hkeys_stB, hstB_id]
        · have hdirB_id : filesOf dirB (identityFile (partyAddressName .A)) = some (djbKey ikA) :=
            filesOf_hit_kg dir [] _ _ (hpi ▸ hpk) (by simp) (by simp)
          rw [filesOf_eq_last_kg _ p hpk hkeys_dirB, hpi,
            ← filesOf_eq_last_kg _ (identityFile (partyAddressName .A)) (hpi ▸ hpk) hkeys_dirB, hdirB_id]
      · intro hni
        refine ⟨?_, ?_⟩
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · rw [filesOf_eq_last_kg _ p hp hkeys_stB, filesOf_eq_last_kg _ p hp hkeys_st, hstB_eq, hst_eq]
            have hi_f : (Arm64.normalizePath (identityFile (partyAddressName .A)) == Arm64.normalizePath p) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hni)
            simp only [List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil,
              hi_f, Option.or_none]
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_stB hp, filesOf_of_not_isKeygenFsKey _ p hkeys_st hp]
        · by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
          · exact filesOf_append_kg_right dir extra p hp hkeys_extra
              (by intro f hf; rw [List.mem_singleton] at hf; subst hf; exact hni)
          · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_dirB hp, filesOf_of_not_isKeygenFsKey _ p hkeys_dir hp]
    refine ⟨?_, ?_⟩
    · intro p hnpub hnbk
      by_cases hpi : Arm64.normalizePath p = Arm64.normalizePath (identityFile (partyAddressName .A))
      · obtain ⟨h1, h2⟩ := (hpoint p).1 hpi; rw [h1, h2]
      · obtain ⟨h1, h2⟩ := (hpoint p).2 hpi; rw [h1, h2, hdreq.1 p hnpub hnbk]
    · intro idx
      have hni : Arm64.normalizePath (baseKeysFile idx) ≠
          Arm64.normalizePath (identityFile (partyAddressName .A)) := by
        simp [norm_baseKeysFile, norm_identityFile_party]
      obtain ⟨h1, h2⟩ := (hpoint (baseKeysFile idx)).2 hni
      rw [h1, h2, hdreq.2 idx]

private theorem encodeDir_full_covers_nonPublic {W : PEParams} {P : Party} {n : Nat} {st' : PqParty}
    (hsh : KeygenPartyShape P n st')
    (hpeer : st'.peerId.isSome = true) (hsess : st'.session.isSome = true)
    {q : String} (hq : q ∈ cliKeygenPartyPaths P n) (hnpub : isPublicPath q = false) :
    ∃ bs, (q, bs) ∈ encodeDir W st' := by
  obtain ⟨hP, hsig, hot, hkot, hklr⟩ := hsh
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold encodeDir
  rcases hq with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · cases hp : st'.peerId with
    | none => simp [hp] at hpeer
    | some k => exact ⟨k.serialize, by rw [hP]; simp⟩
  · cases hs : st'.session with
    | none => simp [hs] at hsess
    | some xg =>
        rcases xg with ⟨x, g⟩
        exact ⟨encodeRecordUnderExtras (fun _ => x) g, by
          rw [hP]; simp [keygenPartyAddress, partyAddress]⟩
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨textBytes (partyAddress st'.party).text, by simp⟩
    · exact ⟨IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st'.me.idPriv).publicKey.bytes,
        st'.me.idPriv.toList⟩, by simp⟩
    · exact ⟨le32 st'.me.regId, by simp⟩
    · cases hs : st'.signed with
      | nil => simp [hs] at hsig
      | cons e rest =>
          rcases e with ⟨i, k⟩
          simp only [hs, List.map_cons, List.cons.injEq] at hsig
          rcases hsig with ⟨rfl, _⟩
          exact ⟨signedRecordBytes W.C 1#32 k, by simp⟩
    · cases hk : st'.kyberLastResort with
      | nil => simp [hk] at hklr
      | cons e rest =>
          rcases e with ⟨i, k, s⟩
          simp only [hk, List.map_cons, List.cons.injEq] at hklr
          rcases hklr with ⟨rfl, _⟩
          exact ⟨kyberRecordBytes 1#32 k, by simp⟩
    · cases hk : st'.kyberLastResort with
      | nil => simp [hk] at hklr
      | cons e rest =>
          rcases e with ⟨i, k, s⟩
          simp only [hk, List.map_cons, List.cons.injEq] at hklr
          rcases hklr with ⟨rfl, _⟩
          exact ⟨baseKeysBytes s, by simp⟩
  · rcases List.mem_map.mp h2 with ⟨k, hk, rfl⟩
    have hmem_id : BitVec.ofNat 32 (k + 1) ∈ st'.oneTime.map Prod.fst := by
      rw [hot]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hmem_id with ⟨⟨i, opt⟩, hmem, hi⟩
    dsimp only at hi; subst hi
    cases opt with
    | none =>
        exact ⟨[], by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr
            (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 1), none), hmem, rfl⟩)))⟩
    | some sk =>
        exact ⟨oneTimeRecordBytes W.C (BitVec.ofNat 32 (k + 1)) sk,
          by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr
              (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 1), some sk), hmem, rfl⟩)))⟩
  · rcases List.mem_map.mp h3 with ⟨k, hk, rfl⟩
    have hmem_id : BitVec.ofNat 32 (k + 2) ∈ st'.kyberOneTime.map Prod.fst := by
      rw [hkot]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hmem_id with ⟨⟨i, opt⟩, hmem, hi⟩
    dsimp only at hi; subst hi
    cases opt with
    | none =>
        exact ⟨[], by simp only [List.mem_append]; exact Or.inl (Or.inr
            (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 2), none), hmem, rfl⟩))⟩
    | some kk =>
        exact ⟨kyberRecordBytes (BitVec.ofNat 32 (k + 2)) kk,
          by simp only [List.mem_append]; exact Or.inl (Or.inr
              (List.mem_map.mpr ⟨(BitVec.ofNat 32 (k + 2), some kk), hmem, rfl⟩))⟩
  · rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [isPublicPath, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at hnpub
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩
    simp [isPublicPath, norm_publicOneTimePreKeyFile] at hnpub
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩
    simp [isPublicPath, norm_publicOneTimeKyberPreKeyFile] at hnpub

private theorem eq_baseKeys1_of_mem_partyPaths {P : Party} {n : Nat} {q : String}
    (hq : q ∈ cliKeygenPartyPaths P n) {idx : BitVec 32}
    (hidx : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile idx)) :
    q = baseKeysFile 1#32 ∧ idx = 1#32 := by
  unfold cliKeygenPartyPaths cliKeygenAllPaths at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl) | (((((h1 | h2) | h3) | h4) | h5) | h6)
  · simp [norm_identityFile_party, norm_baseKeysFile] at hidx
  · change Arm64.normalizePath (sessionFile (partyAddress P.other)) = _ at hidx
    simp [norm_sessionFile_party, norm_baseKeysFile] at hidx
  · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [norm_addressFile, norm_baseKeysFile] at hidx
    · simp [norm_identityKeyPairFile, norm_baseKeysFile] at hidx
    · simp [norm_registrationIdFile, norm_baseKeysFile] at hidx
    · simp [norm_signedPreKeyFile, norm_baseKeysFile] at hidx
    · rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at hidx
      injection hidx with _ h2; injection h2 with h3
      exact absurd h3 (toString_ne_baseKeys _ _)
    · exact ⟨rfl, (baseKeys_norm_inj hidx).symm⟩
  · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; simp [norm_oneTimePreKeyFile, norm_baseKeysFile] at hidx
  · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩; simp [norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at hidx
  · rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
        norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile, norm_baseKeysFile] at hidx
  · rcases List.mem_map.mp h5 with ⟨k, _, rfl⟩; simp [norm_publicOneTimePreKeyFile, norm_baseKeysFile] at hidx
  · rcases List.mem_map.mp h6 with ⟨k, _, rfl⟩; simp [norm_publicOneTimeKyberPreKeyFile, norm_baseKeysFile] at hidx

private theorem baseKeysBytes_length_eq (s : List (BitVec 32 × List.Vector (BitVec 8) 32)) :
    (baseKeysBytes s).length = 37 * s.length := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
      unfold baseKeysBytes at ih ⊢
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [ih]
      have h1 : (le32 hd.1).length = 4 := rfl
      have h2 : (djbKey hd.2).length = 33 := by simp [djbKey]
      omega

private theorem encodeDir_len_le_fileCap {W : PEParams} {st : PqParty}
    (hwf : PqxdhPartyInSpecDomain W st)
    (hlr : CryptoVerification.SignalSession.lastResortUses st ≤ 50000)
    {e : String × List (BitVec 8)} (he : e ∈ encodeDir W st) :
    e.2.length ≤ fileCapBytes := by
  by_cases hbk : ∀ i, e.1 ≠ baseKeysFile i
  · exact (hwf.2.1 e he).2 hbk
  · push Not at hbk
    rcases hbk with ⟨idx, hidx⟩
    unfold encodeDir at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;>
        (have := congrArg Arm64.normalizePath hidx;
         simp [norm_addressFile, norm_identityKeyPairFile, norm_registrationIdFile,
           norm_baseKeysFile] at this)
    · cases hp : st.peerId <;> simp [hp] at h2
      subst h2; have := congrArg Arm64.normalizePath hidx
      simp [norm_identityFile_party, norm_baseKeysFile] at this
    · cases hs : st.session <;> simp [hs] at h3
      subst h3; have := congrArg Arm64.normalizePath hidx
      simp [norm_sessionFile_party, norm_baseKeysFile] at this
    · rcases List.mem_map.mp h4 with ⟨⟨i, _⟩, _, rfl⟩
      have := congrArg Arm64.normalizePath hidx; simp [norm_signedPreKeyFile, norm_baseKeysFile] at this
    · rcases List.mem_map.mp h5 with ⟨⟨i, _⟩, _, rfl⟩
      have := congrArg Arm64.normalizePath hidx; simp [norm_oneTimePreKeyFile, norm_baseKeysFile] at this
    · rcases List.mem_map.mp h6 with ⟨⟨i, _⟩, _, rfl⟩
      have := congrArg Arm64.normalizePath hidx; simp [norm_oneTimeKyberPreKeyFile, norm_baseKeysFile] at this
    · rcases List.mem_flatten.mp h7 with ⟨l, hl, hfl⟩
      rcases List.mem_map.mp hl with ⟨⟨i, k, s⟩, hmem, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
      rcases hfl with rfl | rfl
      · have := congrArg Arm64.normalizePath hidx
        rw [norm_lastResortKyberPreKeyFile, norm_baseKeysFile] at this
        injection this with _ h2; injection h2 with h3
        exact absurd h3 (toString_ne_baseKeys _ _)
      · rw [baseKeysBytes_length_eq]
        have hsle : s.length ≤ CryptoVerification.SignalSession.lastResortUses st := by
          unfold CryptoVerification.SignalSession.lastResortUses
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨(i, k, s), hmem, rfl⟩)
        unfold fileCapBytes
        omega

private theorem cliKeygenAfter_of_pqStep {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    {W : PEParams} {P : Party} {n : Nat} (hn : n ≤ 100)
    {st st' : PqParty} {dir : List (String × List (BitVec 8))}
    {i₁ i₂ : Inputs} {out : List (BitVec 8)} {o₂ : Outcome}
    (hInv : KeygenDirInv W P n st dir)
    (hstep : PqStep X W st st')
    (hlr : CryptoVerification.SignalSession.lastResortUses st' ≤ 50000)
    (hi₁_keys : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hi₂_pub : ∀ p, isPublicPath p = true → filesOf i₂.files p = filesOf dir p)
    (hODRE : OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
      (.exited 0 out (filesOf (i₁.files ++ encodeDir W st'))) o₂) :
    ∃ (dir' : List (String × List (BitVec 8))) (x' : CryptoVerification.E2E.RecordExtras)
      (g' : CryptoGames.LibsignalSession.GhostState Bytes),
      st'.session = some (x', g') ∧
      cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) =
        some (dir', encodeRecordUnderExtras (fun _ => x') g', out) ∧
      KeygenDirInv W P n st' dir' := by
  obtain ⟨hsh, hwf, hmem_dir, _⟩ := hInv
  obtain ⟨hP', _, hsig', hot', hkot', hklr', _, _, hpeer', hsess'⟩ :=
    CryptoVerification.SignalSession.pqStep_preserves_shape hstep
  have hsh' : KeygenPartyShape P n st' := ⟨hP'.trans hsh.1, hsig'.trans hsh.2.1,
    hot'.trans hsh.2.2.1, hkot'.trans hsh.2.2.2.1, hklr'.trans hsh.2.2.2.2⟩
  have hwf' : PqxdhPartyInSpecDomain W st' := (wfPq_step_r3 hwf hstep (by omega)).1
  cases hs' : st'.session with
  | none => simp [hs'] at hsess'
  | some xg =>
      rcases xg with ⟨x', g'⟩
      cases o₂ with
      | aborted => cases hODRE
      | exited c₂ out₂ fs₂ =>
          obtain ⟨hc, hout, hdreq₂, hpub₂⟩ := hODRE
          subst hc; subst hout
          have hkeys_st' := isKeygenFsKey_encodeDir W st'
          have hkeys_all₁ : ∀ f ∈ i₁.files ++ encodeDir W st', IsKeygenFsKey (Arm64.normalizePath f.1) :=
            fun f hf => (List.mem_append.mp hf).elim (hi₁_keys f) (hkeys_st' f)
          have hkeys_pp := isKeygenFsKey_cliKeygenPartyPaths P n
          have hnd_pp := cliKeygenPartyPaths_norm_nodup P hn
          have hkeys_dir := fun f hf => hkeys_pp f.1 (hmem_dir f hf).1
          have hcov : ∀ q ∈ cliKeygenPartyPaths P n, isPublicPath q = false →
              filesOf (i₁.files ++ encodeDir W st') q = filesOf (encodeDir W st') q := by
            intro q hq hnpub
            obtain ⟨bs, hbs⟩ := encodeDir_full_covers_nonPublic hsh' hpeer' hsess' hq hnpub
            have hqk := hkeys_pp q hq
            rw [filesOf_eq_last_kg _ q hqk hkeys_all₁, filesOf_eq_last_kg _ q hqk hkeys_st',
              List.reverse_append, List.find?_append]
            have hne_none : (encodeDir W st').reverse.find?
                (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) ≠ none := by
              intro hno
              exact List.find?_eq_none.mp hno (q, bs) (List.mem_reverse.mpr hbs) (beq_self_eq_true _)
            cases hf : (encodeDir W st').reverse.find?
                (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
            | none => exact absurd hf hne_none
            | some e => rfl
          have hsess_fs₂ : fs₂ (sessionFile (keygenPartyAddress P.other)) =
              some (encodeRecordUnderExtras (fun _ => x') g') := by
            have hnpub : isPublicPath (sessionFile (keygenPartyAddress P.other)) = false := by
              unfold isPublicPath
              change (match Arm64.normalizePath (sessionFile (partyAddress P.other)) with
                | "public" :: _ => true | _ => false) = false
              rw [norm_sessionFile_party]; rfl
            have hnbk : ¬ isBaseKeysPath (sessionFile (keygenPartyAddress P.other)) := by
              rintro ⟨i, hi⟩
              change Arm64.normalizePath (sessionFile (partyAddress P.other)) = _ at hi
              rw [norm_sessionFile_party, norm_baseKeysFile] at hi; simp at hi
            rw [← hdreq₂.1 _ hnpub hnbk]
            change filesOf (i₁.files ++ encodeDir W st') (sessionFile (partyAddress P.other)) = _
            rw [← hsh'.1]
            exact CryptoVerification.SignalSession.filesOf_append_encodeDir_sessionFile_eq
              W i₁.files st' x' g' hs'
          refine ⟨cliKeygenReadBack (cliKeygenPartyPaths P n) fs₂, x', g', rfl, ?_, ?_⟩
          · change some (cliKeygenReadBack (cliKeygenPartyPaths P n) fs₂,
                (fs₂ (sessionFile (keygenPartyAddress P.other))).getD [], out) = _
            rw [hsess_fs₂]; rfl
          · refine ⟨hsh', hwf', ?_, ?_⟩
            · intro f hf
              rw [cliKeygenReadBack, List.mem_filterMap] at hf
              rcases hf with ⟨q, hq, hmap⟩
              cases hfq : fs₂ q with
              | none => simp [hfq] at hmap
              | some bs =>
                  simp only [hfq, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  refine ⟨hq, ?_⟩
                  by_cases hpub : isPublicPath q = true
                  · have hfq' : filesOf dir q = some bs := by
                      rw [← hi₂_pub q hpub, ← (hpub₂ q hpub).2, hfq]
                    rw [filesOf_eq_last_kg dir q (hkeys_pp q hq) hkeys_dir] at hfq'
                    cases hf2 : dir.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
                    | none => simp [hf2] at hfq'
                    | some e =>
                        simp only [hf2, Option.map_some, Option.some.injEq] at hfq'
                        rw [← hfq']
                        exact (hmem_dir e (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))).2
                  · simp only [Bool.not_eq_true] at hpub
                    by_cases hbk : isBaseKeysPath q
                    · rcases hbk with ⟨idx, hidx⟩
                      obtain ⟨hq1, hidx1⟩ := eq_baseKeys1_of_mem_partyPaths hq hidx
                      subst hq1; subst hidx1
                      have hgd : bs = (filesOf (encodeDir W st') (baseKeysFile 1#32)).getD [] := by
                        have h1 := hdreq₂.2 1#32
                        rw [hfq, hcov (baseKeysFile 1#32) hq hpub] at h1
                        exact h1.symm
                      rw [hgd]
                      cases hf_enc : filesOf (encodeDir W st') (baseKeysFile 1#32) with
                      | none => simp
                      | some bs' =>
                          simp only [Option.getD_some]
                          rw [filesOf_eq_last_kg _ (baseKeysFile 1#32) (hkeys_pp _ hq) hkeys_st'] at hf_enc
                          cases hf2 : (encodeDir W st').reverse.find?
                              (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath (baseKeysFile 1#32)) with
                          | none => simp [hf2] at hf_enc
                          | some e =>
                              simp only [hf2, Option.map_some, Option.some.injEq] at hf_enc
                              rw [← hf_enc]
                              exact encodeDir_len_le_fileCap hwf' hlr
                                (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))
                    · have hfq' : filesOf (encodeDir W st') q = some bs := by
                        rw [← hcov q hq hpub, hdreq₂.1 q hpub hbk, hfq]
                      rw [filesOf_eq_last_kg _ q (hkeys_pp q hq) hkeys_st'] at hfq'
                      cases hf2 : (encodeDir W st').reverse.find?
                          (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath q) with
                      | none => simp [hf2] at hfq'
                      | some e =>
                          simp only [hf2, Option.map_some, Option.some.injEq] at hfq'
                          rw [← hfq']
                          change e.2.length ≤ fileCapBytes
                          exact encodeDir_len_le_fileCap hwf' hlr
                            (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))
            · refine ⟨?_, ?_⟩
              · intro p hnpub hnbk
                rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_pp hkeys_pp]
                cases hfind : (cliKeygenPartyPaths P n).find?
                    (fun q => Arm64.normalizePath q == Arm64.normalizePath p) with
                | some q =>
                    have hq_mem : q ∈ cliKeygenPartyPaths P n := List.mem_of_find?_eq_some hfind
                    have hqp : Arm64.normalizePath q = Arm64.normalizePath p := by
                      have hb := List.find?_some (p := fun q => Arm64.normalizePath q == Arm64.normalizePath p) hfind
                      exact eq_of_beq hb
                    have hq_npub : isPublicPath q = false := by unfold isPublicPath at hnpub ⊢; rw [hqp]; exact hnpub
                    have hq_nbk : ¬ isBaseKeysPath q := fun ⟨i, hi⟩ => hnbk ⟨i, hqp ▸ hi⟩
                    dsimp only
                    rw [← hdreq₂.1 q hq_npub hq_nbk, hcov q hq_mem hq_npub,
                      filesOf_eq_last_kg _ p (hqp ▸ hkeys_pp q hq_mem) hkeys_st',
                      filesOf_eq_last_kg _ q (hkeys_pp q hq_mem) hkeys_st', hqp]
                | none =>
                    have hnot_pp : ∀ q ∈ cliKeygenPartyPaths P n, Arm64.normalizePath q ≠ Arm64.normalizePath p := by
                      intro q hq heq
                      exact List.find?_eq_none.mp hfind q hq (beq_iff_eq.mpr heq)
                    by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
                    · refine filesOf_miss_kg (encodeDir W st') p hpk hkeys_st' ?_
                      intro f hf heq
                      exact hnot_pp f.1 (encodeDir_path_mem_partyPaths hsh' f hf) heq.symm
                    · exact filesOf_of_not_isKeygenFsKey (encodeDir W st') p hkeys_st' hpk
              · intro idx
                rw [filesOf_cliKeygenReadBack_of_norm_nodup hnd_pp hkeys_pp]
                have hbk_kg : IsKeygenFsKey (Arm64.normalizePath (baseKeysFile idx)) :=
                  Or.inr (Or.inl ⟨"last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys",
                    norm_baseKeysFile idx, by decide⟩)
                by_cases h1 : idx = 1#32
                · subst h1
                  have hq1_mem : baseKeysFile 1#32 ∈ cliKeygenPartyPaths P n := by
                    unfold cliKeygenPartyPaths cliKeygenAllPaths; simp
                  have hne_none : (cliKeygenPartyPaths P n).find?
                      (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) ≠ none :=
                    fun hno => List.find?_eq_none.mp hno (baseKeysFile 1#32) hq1_mem (beq_self_eq_true _)
                  cases hfind : (cliKeygenPartyPaths P n).find?
                      (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) with
                  | none => exact absurd hfind hne_none
                  | some q =>
                      have hq_mem : q ∈ cliKeygenPartyPaths P n := List.mem_of_find?_eq_some hfind
                      have hqp : Arm64.normalizePath q = Arm64.normalizePath (baseKeysFile 1#32) := by
                        have hb := List.find?_some (p := fun q =>
                          Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile 1#32)) hfind
                        exact eq_of_beq hb
                      have hq_eq : q = baseKeysFile 1#32 := (eq_baseKeys1_of_mem_partyPaths hq_mem hqp).1
                      subst hq_eq
                      dsimp only
                      have hnpub : isPublicPath (baseKeysFile 1#32) = false := by
                        unfold isPublicPath; rw [norm_baseKeysFile]; rfl
                      rw [← hcov (baseKeysFile 1#32) hq1_mem hnpub, hdreq₂.2 1#32]
                · have hfind_none : (cliKeygenPartyPaths P n).find?
                      (fun q => Arm64.normalizePath q == Arm64.normalizePath (baseKeysFile idx)) = none := by
                    rw [List.find?_eq_none]
                    intro q hq hmatch
                    exact h1 (eq_baseKeys1_of_mem_partyPaths hq (eq_of_beq hmatch)).2
                  have hdir_none : filesOf (encodeDir W st') (baseKeysFile idx) = none := by
                    refine filesOf_miss_kg (encodeDir W st') (baseKeysFile idx) hbk_kg hkeys_st' ?_
                    intro f hf heq
                    exact List.find?_eq_none.mp hfind_none f.1 (encodeDir_path_mem_partyPaths hsh' f hf)
                      (beq_iff_eq.mpr heq.symm)
                  rw [hdir_none, hfind_none]

private theorem cliKeygenAfter_of_nonZero_outcome {P : Party} {n : Nat}
    {f₁ f₂ : String → Option (List (BitVec 8))} {o₁ o₂ : Outcome}
    (hODRE : OutcomeDirReadEquiv f₁ f₂ o₁ o₂)
    (hnz : ∀ out fs, o₁ ≠ .exited 0 out fs) :
    cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) = none := by
  cases o₁ with
  | aborted =>
      cases o₂ <;> simp [OutcomeDirReadEquiv] at hODRE ⊢; rfl
  | exited c out fs =>
      cases o₂ with
      | aborted => cases hODRE
      | exited c₂ out₂ fs₂ =>
          obtain ⟨hc, _, _, _⟩ := hODRE
          subst hc
          have hcne : c ≠ 0 := fun h => hnz out fs (by rw [h])
          unfold cliKeygenAfter
          cases c with
          | zero => exact absurd rfl hcne
          | succ _ => rfl

private theorem keygenRun_via_hDir {run₀ : CryptoVerification.SignalSession.CliRun} {W : PEParams}
    {P : Party} {n : Nat} {st : PqParty} {dir extra : List (String × List (BitVec 8))}
    {cmd : CryptoVerification.SignalSession.Cmd} {coins stdin : List (BitVec 8)}
    {i₁ : Inputs}
    (hDir : CliSpecDirReadEquivTotal run₀ W)
    (hInv : KeygenDirInv W P n st dir)
    (hDom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain W st₀ ∧
      ((st₀.session = none ∧
          ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen),
            i₁ = pqInitInputs W st₀ b t) ∨
        (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
          m.length < 2 ^ 32 ∧ i₁ = pqSendInputs W st₀ m r) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ i₁ = pqRecvInputs W st₀ (CryptoVerification.E2E.wireWhisper :: c) rc) ∨
        (∃ (m : CryptoVerification.E2E.PreKeyMessageFields) (rc : BitVec 256),
          m.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st₀.session = some (x, g) → CryptoVerification.SignalSession.PqSessionMatches x g m) ∧
          i₁ = pqRecvInputs W st₀ (CryptoVerification.E2E.wirePrekey :: m.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some CryptoVerification.E2E.wireWhisper ∧
          c.head? ≠ some CryptoVerification.E2E.wirePrekey ∧
          i₁ = pqRecvInputs W st₀ c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ CryptoVerification.SignalSession.PksmRejectedAt st₀ body ∧
          i₁ = pqRecvInputs W st₀ (CryptoVerification.E2E.wirePrekey :: body) rc)))
    (hargv : i₁.argv = cmd.argv) (hstdin : i₁.stdin = stdin)
    (hdirs : i₁.dirs = (cliKeygenDirInputs dir cmd extra coins stdin).dirs)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hfiles : i₁.files = encodeDir W st ++ extra ++ [(coinsFile, coins)])
    (hextra_kg : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_load : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes)
    (hextra_nbun : i₁.dirs = partyDirs → NoBundleFiles extra)
    (hcoins : coins.length ≤ fileCapBytes) :
    let i₂ := cliKeygenDirInputs dir cmd extra coins stdin
    ∃ o₁ o₂, run₀ i₁ = some o₁ ∧ run₀ i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂ := by
  dsimp only
  obtain ⟨_, _, hmem_dir, hdreq⟩ := hInv
  set i₂ := cliKeygenDirInputs dir cmd extra coins stdin
  have hvalid : InputsFsValid i₂ :=
    inputsFsValid_of_keygenDir hmem_dir hextra_load hcmd hcoins
  have hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir] := by
    rw [hdirs]
    dsimp only [i₂, cliKeygenDirInputs]
    cases hcmd' : cmd with
    | init a d => exact Or.inr (by rw [hcmd a d hcmd'])
    | _ => exact Or.inl (by simp)
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hmem_dir f hf).1
  have hkeys_extra_c : ∀ f ∈ extra ++ [(coinsFile, coins)], IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hextra_kg f h1
    · rw [List.mem_singleton] at h2; subst h2; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    rw [hfiles, List.append_assoc]
    intro f hf
    exact (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir W st f) (hkeys_extra_c f)
  have hkeys₂ : ∀ f ∈ i₂.files, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    change ∀ f ∈ dir ++ extra ++ [(coinsFile, coins)], _
    rw [List.append_assoc]
    intro f hf
    exact (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra_c f)
  have hnbun_coins : NoBundleFiles [(coinsFile, coins)] := by
    intro f hf a hbun; rw [List.mem_singleton] at hf; subst hf; simp [norm_coinsFile] at hbun
  have hbun : i₁.dirs = partyDirs → NoBundleFiles i₁.files ∧ NoBundleFiles i₂.files := by
    intro hpd
    have he := hextra_nbun hpd
    refine ⟨?_, ?_⟩
    · rw [hfiles]; intro f hf a h
      simp only [List.mem_append] at hf
      rcases hf with (h1 | h2) | h3
      · exact encodeDir_noBundle W st f h1 a h
      · exact he f h2 a h
      · exact hnbun_coins f h3 a h
    · change NoBundleFiles (dir ++ extra ++ [(coinsFile, coins)])
      intro f hf a h
      simp only [List.mem_append] at hf
      rcases hf with (h1 | h2) | h3
      · exact partyPaths_noBundle P n (fun x hx => (hmem_dir x hx).1) f h1 a h
      · exact he f h2 a h
      · exact hnbun_coins f h3 a h
  have hdreq_all : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files) := by
    rw [hfiles, List.append_assoc]
    change DirReadEquiv (filesOf (encodeDir W st ++ (extra ++ [(coinsFile, coins)])))
      (filesOf (dir ++ extra ++ [(coinsFile, coins)]))
    rw [List.append_assoc]
    exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir W st) hkeys_dir hkeys_extra_c hdreq
  have hfs := fsReadEquiv_of_dirReadEquiv_kg hdirs hdirs_shape hkeys₁ hkeys₂ hbun hdreq_all
  exact hDir i₁ i₂ hDom hvalid hargv hstdin hfs

/-! ## 2. Hop A0: Log projection (`cliPqxdhExpFlaggedWithKeygen` → `keygenCliExpCoinLogged`) -/

private abbrev KgLogM : Type → Type := WriterT (List Inputs) ProbComp
private abbrev KgByteLogM : Type → Type := WriterT (List (List (BitVec 8))) ProbComp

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
    (c : List (BitVec 8)) (rc : BitVec 256) :
    Option (KeygenCliPartyState × Nat × Nat × List (BitVec 8)) :=
  (cliKeygenAfter s.bin.party s.paths (run (cliKeygenRecvInp s c rc))).map fun (dir', recB, pt) =>
    match (CryptoVerification.E2E.bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
    | some (.ok msg) =>
        let (t, ep') := s.bin.epochs.recv msg.senderRatchetKey
        ({ bin := { party := s.bin.party, bytes := recB, epochs := ep' }
           paths := s.paths, dir := dir' }, t, msg.counter.toNat + 1, pt)
    | _ =>
        ({ bin := { party := s.bin.party, bytes := recB, epochs := s.bin.epochs }
           paths := s.paths, dir := dir' }, s.bin.epochs.epoch, 0, pt)

private def cliKeygenReceivePure (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState) (c : List (BitVec 8))
    (rc : BitVec 256) : Option (KeygenCliPartyState × Nat × Nat × Plain l) :=
  let call := fun _ : Unit =>
    (cliKeygenRecvPure run s c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)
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

private def cliKeygenSchemePure (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (stA0 stB0 : KeygenCliPartyState) :
    SMSchemeR Unit KeygenCliPartyState (Plain l) (BitVec 512) (BitVec 256) Bytes where
  initA _ := stA0
  initB _ := stB0
  send s m rs := cliKeygenSendPure run s m.toList rs
  receive s c rc := cliKeygenReceivePure run l regIdA hdr s c rc

private def keygenRunStdSMCoinLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    KeygenCliDrvMT S l CoinLogM ((cliGameSmSpec l (BitVec 512)).Range q) := do
  let scheme := smSchemeCoinLogged (cliKeygenSchemePure run l bi.regIdA bi.hdr (gs.st .A) (gs.st .B))
  let cfg := cliKeygenConfigSpkS (Msg := Plain l) decT encT
  let gsIn : GameState KeygenCliPartyState (Plain l) Bytes := match q with
    | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
    | _ => gs
  let (r, gsOut) ←
    StateT.lift (StateT.lift
      ((cliOracleImplRM KeygenCliPartyState.bin scheme (2 + 1) qep cfg q).run gsIn))
  let gs' : GameState KeygenCliPartyState (Plain l) Bytes := match q, r with
    | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _) =>
        match gsIn.inTransit .A c with
        | some rMatched =>
            { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
        | none => { gsOut with trans := gs.trans }
    | .inl (.inl (.inr (.B, _))), _ => { gsOut with trans := gs.trans }
    | _, _ => gsOut
  let im' := keygenMetaAfterSM ds bi im q r
  set { ds with insts := ds.insts.set i { bi with gs := some gs' },
                instMeta := ds.instMeta.set i im' }
  return r

private def keygenStepLocalSMCoinLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes) :
    (q : (cliGameSmSpec l (BitVec 512)).Domain) →
      KeygenCliDrvMT S l CoinLogM ((cliGameSmSpec l (BitVec 512)).Range q)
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
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KeygenCliDrvMT S l CoinLogM) := fun ⟨i, q⟩ => do
  let ds ← get
  if !keygenDrvInstClean ds i then return bhSmDefaultWithSpqr q
  else
    match ds.insts[i]?, ds.instMeta[i]? with
    | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && keygenInstIkACorrupted ds bi then
          let imCorr : ModelDriverInstanceMeta S :=
            { im with bobAccepted := true, ikACorrAtAccept := true }
          set { ds with instMeta := ds.instMeta.set i imCorr }
          return bhSmDefaultWithSpqr q
        else
          match bi.gs with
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

private theorem sendTapesOfInputs_cliKeygenInputs (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)) :
    sendTapesOfInputs [cliKeygenInputs addr n t] = [] := by
  have hlen : ¬ cliKeygenTapeLen n = 64 := by unfold cliKeygenTapeLen; omega
  simp [sendTapesOfInputs, cliCoinsTape?, cliKeygenInputs, hlen]

private theorem sendTapesOfInputs_cliKeygenInitInp (dirA bundleFiles : List (String × List (BitVec 8)))
    (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    sendTapesOfInputs [cliKeygenInitInp dirA bundleFiles t] = [] := by
  simp [sendTapesOfInputs, cliCoinsTape?, cliKeygenInitInp, cliKeygenDirInputs,
    CryptoVerification.E2E.initiateTapeLen]

private theorem sendTapesOfInputs_cliKeygenRecvInp (s : KeygenCliPartyState)
    (c : List (BitVec 8)) (rc : BitVec 256) :
    sendTapesOfInputs [cliKeygenRecvInp s c rc] = [] := by
  simp [sendTapesOfInputs, cliCoinsTape?, cliKeygenRecvInp, cliKeygenDirInputs, keyToBytes32]

private theorem sendTapesOfInputs_cliKeygenSendInp (s : KeygenCliPartyState)
    (m : List (BitVec 8)) (rs : BitVec 512) :
    sendTapesOfInputs [cliKeygenSendInp s m rs] = [coinBytes rs] := by
  simp [sendTapesOfInputs, cliCoinsTape?, cliKeygenSendInp, cliKeygenDirInputs, coinBytes_length]

private def kgMapLogW {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : WriterT (List ω₁) ProbComp α) : WriterT (List ω₂) ProbComp α :=
  WriterT.mk (Prod.map id φ <$> m.run)

private theorem kgMapLogW_pure {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (a : α) :
    kgMapLogW φ (pure a) = pure a := by
  show (kgMapLogW φ (pure a)).run = (pure a : WriterT (List ω₂) ProbComp α).run
  simp [kgMapLogW, hnil]

private theorem kgMapLogW_map {ω₁ ω₂ α β : Type} (φ : List ω₁ → List ω₂) (f : α → β)
    (m : WriterT (List ω₁) ProbComp α) :
    kgMapLogW φ (f <$> m) = f <$> kgMapLogW φ m := by
  show (kgMapLogW φ (f <$> m)).run = (f <$> kgMapLogW φ m).run
  simp [kgMapLogW, Functor.map_map]

private theorem kgMapLogW_bind {ω₁ ω₂ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : WriterT (List ω₁) ProbComp α) (k : α → WriterT (List ω₁) ProbComp β) :
    kgMapLogW φ (m >>= k) = kgMapLogW φ m >>= fun a => kgMapLogW φ (k a) := by
  show (kgMapLogW φ (m >>= k)).run = (kgMapLogW φ m >>= fun a => kgMapLogW φ (k a)).run
  simp [kgMapLogW, map_eq_bind_pure_comp, bind_assoc, happ]

private theorem kgMapLogW_liftM {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (c : ProbComp α) :
    kgMapLogW φ (liftM c) = liftM c := by
  show (kgMapLogW φ (liftM c)).run = (liftM c : WriterT (List ω₂) ProbComp α).run
  dsimp [kgMapLogW, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp [Functor.map_map, hnil]

private def kgMapLogS1 {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α) :
    StateT σ (WriterT (List ω₂) ProbComp) α :=
  fun s => kgMapLogW φ (m.run s)

private theorem kgMapLogS1_pure {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (a : α) :
    kgMapLogS1 φ (pure a : StateT σ (WriterT (List ω₁) ProbComp) α) = pure a :=
  funext fun _ => kgMapLogW_pure φ hnil _

private theorem kgMapLogS1_map {ω₁ ω₂ σ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (f : α → β) (m : StateT σ (WriterT (List ω₁) ProbComp) α) :
    kgMapLogS1 φ (f <$> m) = f <$> kgMapLogS1 φ m :=
  funext fun s => by
    change kgMapLogW φ (m.run s >>= fun x => pure (f x.1, x.2)) =
      (kgMapLogW φ (m.run s) >>= fun x => pure (f x.1, x.2))
    rw [kgMapLogW_bind φ happ]
    exact congrArg (kgMapLogW φ (m.run s) >>= ·) (funext fun x => kgMapLogW_pure φ hnil (f x.1, x.2))

private theorem kgMapLogS1_bind {ω₁ ω₂ σ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α)
    (k : α → StateT σ (WriterT (List ω₁) ProbComp) β) :
    kgMapLogS1 φ (m >>= k) = kgMapLogS1 φ m >>= fun a => kgMapLogS1 φ (k a) :=
  funext fun s => by
    change kgMapLogW φ (m.run s >>= fun x => (k x.1).run x.2) =
      kgMapLogW φ (m.run s) >>= fun x => kgMapLogW φ ((k x.1).run x.2)
    exact kgMapLogW_bind φ happ _ _

private theorem kgMapLogS1_get {ω₁ ω₂ σ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) :
    kgMapLogS1 φ (get : StateT σ (WriterT (List ω₁) ProbComp) σ) = get :=
  funext fun _ => kgMapLogW_pure φ hnil _

private theorem kgMapLogS1_set {ω₁ ω₂ σ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (s' : σ) :
    kgMapLogS1 φ (set s' : StateT σ (WriterT (List ω₁) ProbComp) PUnit) = set s' :=
  funext fun _ => kgMapLogW_pure φ hnil _

private theorem kgMapLogS1_lift {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (m : WriterT (List ω₁) ProbComp α) :
    kgMapLogS1 φ (StateT.lift m : StateT σ (WriterT (List ω₁) ProbComp) α) =
      StateT.lift (kgMapLogW φ m) :=
  funext fun s => by
    change kgMapLogW φ (m >>= fun a => pure (a, s)) = (kgMapLogW φ m >>= fun a => pure (a, s))
    rw [kgMapLogW_bind φ happ]
    exact congrArg (kgMapLogW φ m >>= ·) (funext fun a => kgMapLogW_pure φ hnil (a, s))

private theorem kgMapLogS1_liftStateT {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (hnil : φ [] = []) (x : StateT σ ProbComp α) :
    kgMapLogS1 φ (liftStateT (n := WriterT (List ω₁) ProbComp) x) =
      liftStateT (n := WriterT (List ω₂) ProbComp) x :=
  funext fun s => kgMapLogW_liftM φ hnil (x s)

private def kgMapLogS2 {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) :
    StateT σ₁ (StateT σ₂ (WriterT (List ω₂) ProbComp)) α :=
  fun s₁ => kgMapLogS1 φ (m.run s₁)

private theorem kgMapLogS2_pure {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (a : α) :
    kgMapLogS2 φ (pure a : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) = pure a :=
  funext fun _ => kgMapLogS1_pure φ hnil _

private theorem kgMapLogS2_bind {ω₁ ω₂ σ₁ σ₂ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α)
    (k : α → StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) β) :
    kgMapLogS2 φ (m >>= k) = kgMapLogS2 φ m >>= fun a => kgMapLogS2 φ (k a) :=
  funext fun s₁ => by
    change kgMapLogS1 φ (m.run s₁ >>= fun x => (k x.1).run x.2) =
      kgMapLogS1 φ (m.run s₁) >>= fun x => kgMapLogS1 φ ((k x.1).run x.2)
    exact kgMapLogS1_bind φ happ _ _

private theorem kgMapLogS2_get {ω₁ ω₂ σ₁ σ₂ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) :
    kgMapLogS2 φ (get : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) σ₁) = get :=
  funext fun _ => kgMapLogS1_pure φ hnil _

private theorem kgMapLogS2_set {ω₁ ω₂ σ₁ σ₂ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (s₁' : σ₁) :
    kgMapLogS2 φ (set s₁' : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) PUnit) = set s₁' :=
  funext fun _ => kgMapLogS1_pure φ hnil _

private theorem kgMapLogS2_modify {ω₁ ω₂ σ₁ σ₂ : Type} (φ : List ω₁ → List ω₂)
    (hnil : φ [] = []) (f : σ₁ → σ₁) :
    kgMapLogS2 φ (modify f : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) PUnit) =
      modify f :=
  funext fun _ => funext fun _ => kgMapLogW_pure φ hnil _

private theorem kgMapLogS2_lift {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (m : StateT σ₂ (WriterT (List ω₁) ProbComp) α) :
    kgMapLogS2 φ (StateT.lift m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) =
      StateT.lift (kgMapLogS1 φ m) :=
  funext fun s₁ => by
    change kgMapLogS1 φ (m >>= fun a => pure (a, s₁)) = (kgMapLogS1 φ m >>= fun a => pure (a, s₁))
    rw [kgMapLogS1_bind φ happ]
    exact congrArg (kgMapLogS1 φ m >>= ·) (funext fun a => kgMapLogS1_pure φ hnil (a, s₁))

private theorem kgMapLogS2_lift_prob {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = []) (c : ProbComp α) :
    kgMapLogS2 φ (StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) =
      StateT.lift (liftM c) := by
  rw [kgMapLogS2_lift φ happ hnil]
  change StateT.lift (kgMapLogS1 φ (StateT.lift (liftM c))) = StateT.lift (StateT.lift (liftM c))
  rw [kgMapLogS1_lift φ happ hnil, kgMapLogW_liftM φ hnil]

private theorem kgMapLogS2_liftQueryImplStateT2 {ι ω₁ ω₂ σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (h : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp))) (q : spec.Domain) :
    kgMapLogS2 φ (liftQueryImplStateT2 (n := WriterT (List ω₁) ProbComp) h q) =
      liftQueryImplStateT2 (n := WriterT (List ω₂) ProbComp) h q :=
  funext fun s₁ => funext fun s₂ => kgMapLogW_liftM φ hnil (((h q).run s₁).run s₂)

private def kgMapLogScheme {ω₁ ω₂ Key St Msg Coins RCoins C : Type}
    (φ : List ω₁ → List ω₂)
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C) :
    SMSchemeRM (WriterT (List ω₂) ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send s m rs := kgMapLogW φ (sm.send s m rs)
  receive s c rc := kgMapLogW φ (sm.receive s c rc)

private theorem kgMapLogS1_transmitRM {ω₁ ω₂ Key St Msg Coins RCoins C : Type}
    [SampleableType Coins] (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party × Msg × Option Coins) :
    kgMapLogS1 φ (transmitRM sm Δ qep cfg q) = transmitRM (kgMapLogScheme φ sm) Δ qep cfg q := by
  rcases q with ⟨P, m, r⟩
  unfold transmitRM
  simp only [kgMapLogS1_bind φ happ, kgMapLogS1_get φ hnil]
  congr 1; funext s
  cases cfg.sendOK s P
  · simp [kgMapLogS1_pure φ hnil]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    · simp only [Bool.false_eq_true, ↓reduceIte, kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil,
        kgMapLogW_liftM φ hnil]
      congr 1; funext ⟨coins, bad⟩
      cases s.epMgmt Δ qep P bad with
      | none => exact kgMapLogS1_pure φ hnil _
      | some s₁ =>
        simp [kgMapLogScheme, kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil,
          kgMapLogS1_map φ happ hnil, kgMapLogS1_set φ hnil]
    · simp [kgMapLogS1_pure φ hnil]

private theorem kgMapLogS1_challRM {ω₁ ω₂ Key St Msg Coins RCoins C : Type}
    [SampleableType Coins] (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party × Msg × Msg × Option Coins) :
    kgMapLogS1 φ (challRM sm Δ qep cfg q) = challRM (kgMapLogScheme φ sm) Δ qep cfg q := by
  rcases q with ⟨P, m₀, m₁, r⟩
  unfold challRM
  simp only [kgMapLogS1_bind φ happ, kgMapLogS1_get φ hnil]
  congr 1; funext s
  cases cfg.sendOK s P
  · simp [kgMapLogS1_pure φ hnil]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    · simp only [Bool.false_eq_true, ↓reduceIte, kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil,
        kgMapLogW_liftM φ hnil]
      congr 1; funext ⟨coins, bad⟩
      cases s.epMgmt Δ qep P bad with
      | none => exact kgMapLogS1_pure φ hnil _
      | some s₁ =>
        dsimp only
        cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        · simp [kgMapLogScheme, kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil,
            kgMapLogS1_map φ happ hnil, kgMapLogS1_set φ hnil]
        · simp [kgMapLogS1_pure φ hnil]
    · simp [kgMapLogS1_pure φ hnil]

private theorem kgMapLogS1_deliverRM {ω₁ ω₂ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C)
    (cfg : ConfigR St Msg C) (q : Party × C) :
    kgMapLogS1 φ (deliverRM sm cfg q) = deliverRM (kgMapLogScheme φ sm) cfg q := by
  rcases q with ⟨P, c⟩
  unfold deliverRM
  simp only [kgMapLogS1_bind φ happ, kgMapLogS1_get φ hnil]
  congr 1; funext s
  cases s.win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit P.other c with
    | none => exact kgMapLogS1_pure φ hnil _
    | some r =>
      dsimp only
      simp only [kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil, kgMapLogW_liftM φ hnil]
      congr 1; funext rc
      dsimp only [kgMapLogScheme]
      congr 1; funext out
      cases out with
      | none =>
        dsimp only
        split_ifs
        · rw [kgMapLogS1_bind φ happ, kgMapLogS1_set φ hnil]
          exact congrArg _ (funext fun _ => kgMapLogS1_pure φ hnil _)
        · exact kgMapLogS1_pure φ hnil _
      | some x =>
        rcases x with ⟨st', t', i', m'⟩
        dsimp only
        split_ifs <;>
          (rw [kgMapLogS1_bind φ happ, kgMapLogS1_set φ hnil]
           exact congrArg _ (funext fun _ => kgMapLogS1_pure φ hnil _))
  · simp [kgMapLogS1_pure φ hnil]

private theorem kgMapLogS1_injectRM {ω₁ ω₂ Key St Msg Coins RCoins C : Type}
    [DecidableEq C] [SampleableType RCoins]
    (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party × C) :
    kgMapLogS1 φ (injectRM sm Δ qep cfg q) = injectRM (kgMapLogScheme φ sm) Δ qep cfg q := by
  rcases q with ⟨P, c⟩
  unfold injectRM
  simp only [kgMapLogS1_bind φ happ, kgMapLogS1_get φ hnil]
  congr 1; funext s
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, kgMapLogS1_bind φ happ, kgMapLogS1_lift φ happ hnil,
      kgMapLogW_liftM φ hnil]
    congr 1; funext rc
    dsimp only [kgMapLogScheme]
    congr 1; funext out
    cases out with
    | none => exact kgMapLogS1_pure φ hnil _
    | some x =>
      rcases x with ⟨st', t', i', m'⟩
      dsimp only
      split_ifs
      · exact kgMapLogS1_pure φ hnil _
      · rw [kgMapLogS1_bind φ happ, kgMapLogS1_set φ hnil]
        exact congrArg _ (funext fun _ => kgMapLogS1_pure φ hnil _)
      · rw [kgMapLogS1_bind φ happ, kgMapLogS1_set φ hnil]
        exact congrArg _ (funext fun _ => kgMapLogS1_pure φ hnil _)
      · exact kgMapLogS1_pure φ hnil _
  · simp [kgMapLogS1_pure φ hnil]

private theorem kgMapLogS1_cliOracleImplRM {ω₁ ω₂ Key St' St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (proj : St' → St)
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St' Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C)
    (q : (CryptoGames.SM.spec St Msg Coins C).Domain) :
    kgMapLogS1 φ (cliOracleImplRM proj sm Δ qep cfg q) =
      cliOracleImplRM proj (kgMapLogScheme φ sm) Δ qep cfg q := by
  rcases q with (((q₁ | q₂) | q₃) | q₄) | q₅
  · exact kgMapLogS1_transmitRM φ happ hnil sm Δ qep cfg q₁
  · exact kgMapLogS1_challRM φ happ hnil sm Δ qep cfg q₂
  · exact kgMapLogS1_deliverRM φ happ hnil sm cfg q₃
  · exact kgMapLogS1_injectRM φ happ hnil sm Δ qep cfg q₄
  · exact kgMapLogS1_liftStateT φ hnil _

private theorem kgMapLogW_runLogged_of_empty (run : CliRun) (inp : Inputs)
    (hempty : sendTapesOfInputs [inp] = []) :
    kgMapLogW sendTapesOfInputs (cliKeygenRunLogged run inp) =
      kgMapLogW (List.map coinBytes) (cliKeygenRunCoinLogged run inp) := by
  show (kgMapLogW sendTapesOfInputs (cliKeygenRunLogged run inp)).run =
    (kgMapLogW (List.map coinBytes) (cliKeygenRunCoinLogged run inp)).run
  dsimp [kgMapLogW, cliKeygenRunLogged, cliKeygenRunCoinLogged, liftM, monadLift,
    MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp [hempty]

private theorem kgMapLogScheme_cliKeygenSchemeM_eq (run : CliRun) (l : Nat)
    (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (stA0 stB0 : KeygenCliPartyState) :
    kgMapLogScheme sendTapesOfInputs (cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA0 stB0) =
      kgMapLogScheme (List.map coinBytes)
        (smSchemeCoinLogged (cliKeygenSchemePure run l regIdA hdr stA0 stB0)) := by
  unfold kgMapLogScheme
  dsimp only [cliKeygenSchemeM, smSchemeCoinLogged, cliKeygenSchemePure]
  congr 1
  · funext s m rs
    show (kgMapLogW sendTapesOfInputs (cliKeygenSendM (cliKeygenRunLogged run) s m.toList rs)).run =
      (kgMapLogW (List.map coinBytes)
        (MonadWriter.tell [rs] >>= fun _ => pure (cliKeygenSendPure run s m.toList rs))).run
    simp [kgMapLogW, cliKeygenSendM, cliKeygenSendPure, cliKeygenRunLogged,
      sendTapesOfInputs_cliKeygenSendInp]
    rfl
  · funext s c rc
    show (kgMapLogW sendTapesOfInputs
        (cliKeygenReceiveM (cliKeygenRunLogged run) l regIdA hdr s c rc)).run =
      (kgMapLogW (List.map coinBytes) (pure (cliKeygenReceivePure run l regIdA hdr s c rc))).run
    dsimp only [cliKeygenReceiveM, cliKeygenReceivePure]
    cases cliKeygenLenOk c with
    | false => simp [kgMapLogW]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.bin.party with
      | A =>
        dsimp only
        split_ifs
        · simp [kgMapLogW]
        · simp [kgMapLogW, cliKeygenRecvM, cliKeygenRecvPure, cliKeygenRunLogged,
            sendTapesOfInputs_cliKeygenRecvInp]
          rfl
      | B =>
        dsimp only
        cases bhDecodePreKeyMsgE c with
        | none =>
          dsimp only
          split_ifs
          · simp [kgMapLogW, cliKeygenRecvM, cliKeygenRecvPure, cliKeygenRunLogged,
              sendTapesOfInputs_cliKeygenRecvInp]
            rfl
          · simp [kgMapLogW]
          · simp [kgMapLogW, cliKeygenRecvM, cliKeygenRecvPure, cliKeygenRunLogged,
              sendTapesOfInputs_cliKeygenRecvInp]
            rfl
          · simp [kgMapLogW]
        | some m =>
          dsimp only
          split_ifs <;>
            simp [kgMapLogW, cliKeygenRecvM, cliKeygenRecvPure, cliKeygenRunLogged,
              sendTapesOfInputs_cliKeygenRecvInp] <;> rfl

private theorem kgMapLogS2_pure_eq {σ₁ σ₂ α : Type} (a : α) :
    kgMapLogS2 sendTapesOfInputs (pure a : StateT σ₁ (StateT σ₂ KgLogM) α) =
      kgMapLogS2 (List.map coinBytes) (pure a : StateT σ₁ (StateT σ₂ CoinLogM) α) :=
  (kgMapLogS2_pure sendTapesOfInputs sendTapesOfInputs_nil a).trans
    (kgMapLogS2_pure (List.map coinBytes) List.map_nil a).symm

private theorem kgMapLogS2_bind_eq {σ₁ σ₂ α β : Type}
    {m₁ : StateT σ₁ (StateT σ₂ KgLogM) α} {m₂ : StateT σ₁ (StateT σ₂ CoinLogM) α}
    {k₁ : α → StateT σ₁ (StateT σ₂ KgLogM) β} {k₂ : α → StateT σ₁ (StateT σ₂ CoinLogM) β}
    (hm : kgMapLogS2 sendTapesOfInputs m₁ = kgMapLogS2 (List.map coinBytes) m₂)
    (hk : ∀ a, kgMapLogS2 sendTapesOfInputs (k₁ a) = kgMapLogS2 (List.map coinBytes) (k₂ a)) :
    kgMapLogS2 sendTapesOfInputs (m₁ >>= k₁) = kgMapLogS2 (List.map coinBytes) (m₂ >>= k₂) := by
  rw [kgMapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
    kgMapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append), hm]
  exact congrArg (kgMapLogS2 (List.map coinBytes) m₂ >>= ·) (funext hk)

private theorem kgMapLogS2_get_eq {σ₁ σ₂ : Type} :
    kgMapLogS2 sendTapesOfInputs (get : StateT σ₁ (StateT σ₂ KgLogM) σ₁) =
      kgMapLogS2 (List.map coinBytes) (get : StateT σ₁ (StateT σ₂ CoinLogM) σ₁) :=
  (kgMapLogS2_get sendTapesOfInputs sendTapesOfInputs_nil).trans
    (kgMapLogS2_get (List.map coinBytes) List.map_nil).symm

private theorem kgMapLogS2_set_eq {σ₁ σ₂ : Type} (s₁' : σ₁) :
    kgMapLogS2 sendTapesOfInputs (set s₁' : StateT σ₁ (StateT σ₂ KgLogM) PUnit) =
      kgMapLogS2 (List.map coinBytes) (set s₁' : StateT σ₁ (StateT σ₂ CoinLogM) PUnit) :=
  (kgMapLogS2_set sendTapesOfInputs sendTapesOfInputs_nil s₁').trans
    (kgMapLogS2_set (List.map coinBytes) List.map_nil s₁').symm

private theorem kgMapLogS2_modify_eq {σ₁ σ₂ : Type} (f : σ₁ → σ₁) :
    kgMapLogS2 sendTapesOfInputs (modify f : StateT σ₁ (StateT σ₂ KgLogM) PUnit) =
      kgMapLogS2 (List.map coinBytes) (modify f : StateT σ₁ (StateT σ₂ CoinLogM) PUnit) :=
  (kgMapLogS2_modify sendTapesOfInputs sendTapesOfInputs_nil f).trans
    (kgMapLogS2_modify (List.map coinBytes) List.map_nil f).symm

private theorem kgMapLogS2_lift_get_eq {σ₁ σ₂ : Type} :
    kgMapLogS2 sendTapesOfInputs (StateT.lift get : StateT σ₁ (StateT σ₂ KgLogM) σ₂) =
      kgMapLogS2 (List.map coinBytes) (StateT.lift get : StateT σ₁ (StateT σ₂ CoinLogM) σ₂) := by
  rw [kgMapLogS2_lift sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
    kgMapLogS2_lift (List.map coinBytes) (fun xs ys => List.map_append) List.map_nil,
    kgMapLogS1_get sendTapesOfInputs sendTapesOfInputs_nil,
    kgMapLogS1_get (List.map coinBytes) List.map_nil]

private theorem kgMapLogS2_lift_set_eq {σ₁ σ₂ : Type} (s₂' : σ₂) :
    kgMapLogS2 sendTapesOfInputs (StateT.lift (set s₂') : StateT σ₁ (StateT σ₂ KgLogM) PUnit) =
      kgMapLogS2 (List.map coinBytes) (StateT.lift (set s₂') : StateT σ₁ (StateT σ₂ CoinLogM) PUnit) := by
  rw [kgMapLogS2_lift sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
    kgMapLogS2_lift (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil,
    kgMapLogS1_set sendTapesOfInputs sendTapesOfInputs_nil,
    kgMapLogS1_set (List.map coinBytes) List.map_nil]

private theorem kgMapLogS2_lift_prob_eq {σ₁ σ₂ α : Type} (c : ProbComp α) :
    kgMapLogS2 sendTapesOfInputs (StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ KgLogM) α) =
      kgMapLogS2 (List.map coinBytes) (StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ CoinLogM) α) :=
  (kgMapLogS2_lift_prob sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil c).trans
    (kgMapLogS2_lift_prob (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil c).symm

private theorem kgMapLogS2_lift_stateT_eq {σ₁ σ₂ α : Type} (x : StateT σ₂ ProbComp α) :
    kgMapLogS2 sendTapesOfInputs
        (StateT.lift (liftStateT (n := KgLogM) x) : StateT σ₁ (StateT σ₂ KgLogM) α) =
      kgMapLogS2 (List.map coinBytes)
        (StateT.lift (liftStateT (n := CoinLogM) x) : StateT σ₁ (StateT σ₂ CoinLogM) α) := by
  rw [kgMapLogS2_lift sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
    kgMapLogS2_lift (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil,
    kgMapLogS1_liftStateT sendTapesOfInputs sendTapesOfInputs_nil,
    kgMapLogS1_liftStateT (List.map coinBytes) List.map_nil]

private theorem kgMapLogS2_lift2_eq {σ₁ σ₂ α : Type}
    {m₁ : KgLogM α} {m₂ : CoinLogM α}
    (h : kgMapLogW sendTapesOfInputs m₁ = kgMapLogW (List.map coinBytes) m₂) :
    kgMapLogS2 sendTapesOfInputs
        (StateT.lift (StateT.lift m₁) : StateT σ₁ (StateT σ₂ KgLogM) α) =
      kgMapLogS2 (List.map coinBytes)
        (StateT.lift (StateT.lift m₂) : StateT σ₁ (StateT σ₂ CoinLogM) α) := by
  rw [kgMapLogS2_lift sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
    kgMapLogS1_lift sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
    kgMapLogS2_lift (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil,
    kgMapLogS1_lift (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil, h]

private theorem kgMapLogS2_cliRunStdSMKeygenM_eq (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S) (gs : GameState KeygenCliPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    kgMapLogS2 sendTapesOfInputs
        (CryptoVerification.E2E.cliRunStdSMKeygenM S l (cliKeygenRunLogged run) qep decT encT
          ds i bi im gs q) =
      kgMapLogS2 (List.map coinBytes)
        (keygenRunStdSMCoinLogged S l run qep decT encT ds i bi im gs q) := by
  unfold CryptoVerification.E2E.cliRunStdSMKeygenM keygenRunStdSMCoinLogged
  refine kgMapLogS2_bind_eq (kgMapLogS2_lift2_eq ?_) fun ⟨r, gsOut⟩ =>
    kgMapLogS2_bind_eq (kgMapLogS2_set_eq _) fun _ => kgMapLogS2_pure_eq _
  change (kgMapLogS1 sendTapesOfInputs _).run _ = (kgMapLogS1 (List.map coinBytes) _).run _
  rw [kgMapLogS1_cliOracleImplRM sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
    kgMapLogS1_cliOracleImplRM (List.map coinBytes) (fun _ _ => List.map_append) List.map_nil,
    kgMapLogScheme_cliKeygenSchemeM_eq]
  rfl

private theorem kgMapLogS2_cliStepLocalSMKeygenM_eq (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S) (gs : GameState KeygenCliPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    kgMapLogS2 sendTapesOfInputs
        (CryptoVerification.E2E.cliStepLocalSMKeygenM S l (cliKeygenRunLogged run) qep decT encT
          ds i bi im gs q) =
      kgMapLogS2 (List.map coinBytes)
        (keygenStepLocalSMCoinLogged S l run qep decT encT ds i bi im gs q) := by
  rcases q with (((q₁ | q₂) | ⟨p, c⟩) | ⟨p, c⟩) | q₅
  · exact kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _
  · exact kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _
  · cases p <;>
      dsimp only [CryptoVerification.E2E.cliStepLocalSMKeygenM, keygenStepLocalSMCoinLogged] <;>
      split_ifs <;>
      first | exact kgMapLogS2_pure_eq _ | exact kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _
  · cases p <;>
      dsimp only [CryptoVerification.E2E.cliStepLocalSMKeygenM, keygenStepLocalSMCoinLogged] <;>
      split_ifs
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _
    · exact kgMapLogS2_bind_eq (kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _)
        fun _ => kgMapLogS2_pure_eq _
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _
  · exact kgMapLogS2_cliRunStdSMKeygenM_eq S l run qep decT encT ds i bi im gs _

private theorem kgMapLogS2_cliDrvSMKeygenM_eq (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l))
    (q : (cliGameDrSpec l (BitVec 512)).Domain) :
    kgMapLogS2 sendTapesOfInputs
        (cliDrvSMKeygenM S l (cliKeygenRunLogged run) qep decT encT
          (liftQueryImplStateT2 (n := KgLogM) ext) q) =
      kgMapLogS2 (List.map coinBytes)
        (keygenDrvSMCoinLogged S l run qep decT encT
          (liftQueryImplStateT2 (n := CoinLogM) ext) q) := by
  rcases q with ⟨i, sq⟩
  dsimp only [cliDrvSMKeygenM, keygenDrvSMCoinLogged]
  refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
  split_ifs
  · exact kgMapLogS2_pure_eq _
  · cases ds.insts[i]? with
    | none => exact kgMapLogS2_pure_eq _
    | some bi =>
      cases ds.instMeta[i]? with
      | none => exact kgMapLogS2_pure_eq _
      | some im =>
        dsimp only
        split_ifs
        · exact kgMapLogS2_bind_eq (kgMapLogS2_set_eq _) fun _ => kgMapLogS2_pure_eq _
        · cases bi.gs with
          | none =>
            refine kgMapLogS2_bind_eq
              ((kgMapLogS2_liftQueryImplStateT2 sendTapesOfInputs sendTapesOfInputs_nil ext sq).trans
                (kgMapLogS2_liftQueryImplStateT2 (List.map coinBytes) List.map_nil ext sq).symm)
              fun r => kgMapLogS2_bind_eq (kgMapLogS2_set_eq _) fun _ => kgMapLogS2_pure_eq _
          | some gs => exact kgMapLogS2_cliStepLocalSMKeygenM_eq S l run qep decT encT ds i bi im gs sq

private theorem kgMapLogS2_cliDrvKeygenInitiateM_eq (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bnd : SignalPqxdh.PreKeyBundleInput) :
    kgMapLogS2 sendTapesOfInputs
        (CryptoVerification.E2E.cliDrvKeygenInitiateM (M := KgLogM) S (l := l) P sid u bnd) =
      kgMapLogS2 (List.map coinBytes)
        (CryptoVerification.E2E.cliDrvKeygenInitiateM (M := CoinLogM) S (l := l) P sid u bnd) := by
  unfold CryptoVerification.E2E.cliDrvKeygenInitiateM
  refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st => ?_
  split
  · exact kgMapLogS2_pure_eq _
  · split
    · split_ifs
      · exact kgMapLogS2_pure_eq _
      · exact kgMapLogS2_pure_eq _
      · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun t_init => ?_
        dsimp only
        split_ifs
        · exact kgMapLogS2_pure_eq _
        · split
          · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun ⟨drKeyReal, roCache'⟩ => ?_
            split
            · refine kgMapLogS2_bind_eq (kgMapLogS2_pure_eq _) fun dk =>
                kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                  kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => ?_
              split <;> exact kgMapLogS2_pure_eq _
            · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun dk =>
                kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                  kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => ?_
              split <;> exact kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_pure_eq _

private theorem kgMapLogS2_cliDrvKeygenAcceptOpkM_eq (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr) :
    kgMapLogS2 sendTapesOfInputs
        (CryptoVerification.E2E.cliDrvKeygenAcceptOpkM (M := KgLogM) S (l := l) P k j o hdr) =
      kgMapLogS2 (List.map coinBytes)
        (CryptoVerification.E2E.cliDrvKeygenAcceptOpkM (M := CoinLogM) S (l := l) P k j o hdr) := by
  unfold CryptoVerification.E2E.cliDrvKeygenAcceptOpkM
  refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st => ?_
  split
  · exact kgMapLogS2_pure_eq _
  · split
    · exact kgMapLogS2_pure_eq _
    · split
      · exact kgMapLogS2_pure_eq _
      · split
        · split
          · split
            · split
              · exact kgMapLogS2_pure_eq _
              · rcases hchk : SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val
                    hdr.pqspkId hdr.spkId hdr.ekAPk with ⟨replayOk, usedTriples'⟩
                dsimp only
                split
                · split
                  · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun ⟨drKey, roCache'⟩ =>
                      kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                        kgMapLogS2_bind_eq (kgMapLogS2_lift_stateT_eq _) fun _ => ?_
                    split <;> exact kgMapLogS2_pure_eq _
                  · exact kgMapLogS2_pure_eq _
                · exact kgMapLogS2_pure_eq _
            · exact kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
        · exact kgMapLogS2_pure_eq _

private theorem kgMapLogS2_cliDrvKeygenAcceptNoOpkM_eq (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr) :
    kgMapLogS2 sendTapesOfInputs
        (CryptoVerification.E2E.cliDrvKeygenAcceptNoOpkM (M := KgLogM) S (l := l) P k j rIdx hdr) =
      kgMapLogS2 (List.map coinBytes)
        (CryptoVerification.E2E.cliDrvKeygenAcceptNoOpkM (M := CoinLogM) S (l := l) P k j rIdx hdr) := by
  unfold CryptoVerification.E2E.cliDrvKeygenAcceptNoOpkM
  refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st => ?_
  split
  · exact kgMapLogS2_pure_eq _
  · split
    · exact kgMapLogS2_pure_eq _
    · split
      · exact kgMapLogS2_pure_eq _
      · split
        · split
          · rcases hchk : SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val
                hdr.pqspkId hdr.spkId hdr.ekAPk with ⟨replayOk, usedTriples'⟩
            dsimp only
            split
            · split
              · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun ⟨drKey, roCache'⟩ =>
                  kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                    kgMapLogS2_bind_eq (kgMapLogS2_lift_stateT_eq _) fun _ => ?_
                split <;> exact kgMapLogS2_pure_eq _
              · exact kgMapLogS2_pure_eq _
            · exact kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
        · exact kgMapLogS2_pure_eq _

private theorem kgMapLogS2_cliDrvKeygenKiM_eq (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (q : SignalPqxdh.KeyIndQuery S) :
    kgMapLogS2 sendTapesOfInputs (cliDrvKeygenKiM S l P (cliKeygenRunLogged run) q) =
      kgMapLogS2 (List.map coinBytes) (cliDrvKeygenKiM S l P (cliKeygenRunCoinLogged run) q) := by
  cases q with
  | testSession _ | revealDhSecrets => exact kgMapLogS2_pure_eq _
  | initPrin u =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun tape =>
        kgMapLogS2_bind_eq
          (kgMapLogS2_lift2_eq (kgMapLogW_runLogged_of_empty run _ (sendTapesOfInputs_cliKeygenInputs _ _ _)))
          fun out => ?_
      split
      · split
        · split
          · split
            · exact kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
            · exact kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
        · exact kgMapLogS2_pure_eq _
      · exact kgMapLogS2_pure_eq _
  | genSPK u j =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · split
      · refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
        split
        · split
          · split
            · split
              · split
                · exact kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                    kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
                · exact kgMapLogS2_pure_eq _
              · exact kgMapLogS2_pure_eq _
            · exact kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
        · exact kgMapLogS2_pure_eq _
      · exact kgMapLogS2_pure_eq _
  | genOPK u j o =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
      split
      · split
        · split
          · exact kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
              kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
        · exact kgMapLogS2_pure_eq _
      · exact kgMapLogS2_pure_eq _
  | initiateOPK u i bnd =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_bind_eq (kgMapLogS2_cliDrvKeygenInitiateM_eq S P (.sendOPK u i) u bnd) fun r =>
        kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
  | initiateNoOPK u i bnd =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_bind_eq (kgMapLogS2_cliDrvKeygenInitiateM_eq S P (.sendNoOPK u i) u bnd) fun r =>
        kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
  | acceptOPK k j o hdr =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_bind_eq (kgMapLogS2_cliDrvKeygenAcceptOpkM_eq S P k j o hdr) fun r =>
        kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
  | acceptNoOPK k j rIdx hdr =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_bind_eq (kgMapLogS2_cliDrvKeygenAcceptNoOpkM_eq S P k j rIdx hdr) fun r =>
        kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
  | roQuery secrets =>
    dsimp only [cliDrvKeygenKiM]
    exact kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st =>
      kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun ⟨dk, roCache'⟩ =>
        kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ => kgMapLogS2_pure_eq _
  | corruptIK u =>
    dsimp only [cliDrvKeygenKiM]
    refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
    split
    · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_bind_eq (kgMapLogS2_lift_stateT_eq _) fun r =>
        kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _
  | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [cliDrvKeygenKiM]
    exact kgMapLogS2_bind_eq (kgMapLogS2_lift_stateT_eq _) fun r =>
      kgMapLogS2_bind_eq (kgMapLogS2_modify_eq _) fun _ => kgMapLogS2_pure_eq _

private theorem kgMapLogS2_cliDrvKeygenStartM_eq (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) :
    kgMapLogS2 sendTapesOfInputs (cliDrvKeygenStartM S l P (cliKeygenRunLogged run) mode sid) =
      kgMapLogS2 (List.map coinBytes) (cliDrvKeygenStartM S l P (cliKeygenRunCoinLogged run) mode sid) := by
  unfold cliDrvKeygenStartM
  refine kgMapLogS2_bind_eq kgMapLogS2_get_eq fun ds => ?_
  split
  · refine kgMapLogS2_bind_eq kgMapLogS2_lift_get_eq fun st0 =>
      kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun ⟨resp1, st1⟩ => ?_
    split
    · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun ⟨resp2, st⟩ => ?_
      split
      · refine kgMapLogS2_bind_eq (kgMapLogS2_lift_prob_eq _) fun t_dr => ?_
        split
        · split
          · split
            · dsimp only
              split_ifs
              · exact kgMapLogS2_pure_eq _
              · split
                · split
                  · split
                    · split
                      · split
                        · split
                          · refine kgMapLogS2_bind_eq (kgMapLogS2_lift2_eq ?_) fun optStA0 => ?_
                            · unfold cliKeygenInitM
                              rw [kgMapLogW_map, kgMapLogW_map,
                                kgMapLogW_runLogged_of_empty run _ (sendTapesOfInputs_cliKeygenInitInp _ _ _)]
                            · split
                              · exact kgMapLogS2_bind_eq (kgMapLogS2_lift_set_eq _) fun _ =>
                                  kgMapLogS2_bind_eq (kgMapLogS2_set_eq _) fun _ =>
                                    kgMapLogS2_pure_eq _
                              · exact kgMapLogS2_pure_eq _
                          · exact kgMapLogS2_pure_eq _
                        · exact kgMapLogS2_pure_eq _
                      · exact kgMapLogS2_pure_eq _
                    · exact kgMapLogS2_pure_eq _
                  · exact kgMapLogS2_pure_eq _
                · exact kgMapLogS2_pure_eq _
            · exact kgMapLogS2_pure_eq _
          · exact kgMapLogS2_pure_eq _
        · exact kgMapLogS2_pure_eq _
      · exact kgMapLogS2_pure_eq _
    · exact kgMapLogS2_pure_eq _
  · exact kgMapLogS2_pure_eq _

private theorem kgMapLogS2_cliDrvImplKeygenM_eq (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    kgMapLogS2 sendTapesOfInputs
        (cliDrvImplKeygenM S l P (cliKeygenRunLogged run) qep decT encT
          (liftQueryImplStateT2 (n := KgLogM) ext) mode t) =
      kgMapLogS2 (List.map coinBytes)
        (keygenDrvImplCoinLogged S l P run qep decT encT ext mode t) := by
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · change kgMapLogS2 sendTapesOfInputs
        (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l KgLogM)) t_unif) =
      kgMapLogS2 (List.map coinBytes)
        (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l CoinLogM)) t_unif)
    rw [QueryImpl.liftTarget_apply, QueryImpl.liftTarget_apply]
    exact kgMapLogS2_lift_prob_eq _
  · exact kgMapLogS2_cliDrvKeygenKiM_eq S l P run t_ki
  · cases t_ctl with
    | startDR sid => exact kgMapLogS2_cliDrvKeygenStartM_eq S l P run mode sid
  · exact kgMapLogS2_cliDrvSMKeygenM_eq S l run qep decT encT ext t_sm

private theorem kgMapLogS2_simulateQ_eq {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl₁ : QueryImpl spec (StateT σ₁ (StateT σ₂ KgLogM)))
    (impl₂ : QueryImpl spec (StateT σ₁ (StateT σ₂ CoinLogM)))
    (himpl : ∀ t, kgMapLogS2 sendTapesOfInputs (impl₁ t) = kgMapLogS2 (List.map coinBytes) (impl₂ t))
    {α : Type} (oa : OracleComp spec α) :
    kgMapLogS2 sendTapesOfInputs (simulateQ impl₁ oa) =
      kgMapLogS2 (List.map coinBytes) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    exact (kgMapLogS2_pure sendTapesOfInputs sendTapesOfInputs_nil a).trans
      (kgMapLogS2_pure (List.map coinBytes) List.map_nil a).symm
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query,
      kgMapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append, himpl t,
      simulateQ_bind, simulateQ_spec_query,
      kgMapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append)]
    exact congrArg (kgMapLogS2 (List.map coinBytes) (impl₂ t) >>= ·) (funext ih)

theorem hopA0_flagged_sendTapes_eq_cliCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (M : CryptoVerification.E2E.MathPqxdhOracles)
    (W : CryptoVerification.E2E.PEParamsWithKeygen) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run M W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$>
        keygenCliExpCoinLogged S run M W ℓ qep decT encT A := by
  change (kgMapLogW sendTapesOfInputs (do
      let P := modelPrimsWithKeygen M W
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      let ((b', ds), st) ←
        (runCliKeygenDriverLogged S ℓ P run qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
          A).run (SignalPqxdh.KeyIndState.empty S true)
      if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
      else return (b' == b || keygenDriverSomeInstanceWon ds b))).run =
    (kgMapLogW (List.map coinBytes) (do
      let P := modelPrimsWithKeygen M W
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      let ((b', ds), st) ←
        (((simulateQ (keygenDrvImplCoinLogged S ℓ P run qep decT encT bhNoExtWithSpqr
            (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true))
      if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
      else return (b' == b || keygenDriverSomeInstanceWon ds b))).run
  congr 1
  simp only [kgMapLogW_bind sendTapesOfInputs sendTapesOfInputs_append,
    kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil,
    kgMapLogW_bind (List.map coinBytes) (fun xs ys => List.map_append),
    kgMapLogW_liftM (List.map coinBytes) List.map_nil]
  congr 1; funext b
  unfold runCliKeygenDriverLogged
  have hsim := kgMapLogS2_simulateQ_eq _ _
    (kgMapLogS2_cliDrvImplKeygenM_eq S ℓ (modelPrimsWithKeygen M W) run qep decT encT bhNoExtWithSpqr
      (fun _ _ _ _ _ => some b)) A.run
  have hrun : kgMapLogW sendTapesOfInputs
      (((simulateQ (cliDrvImplKeygenM S ℓ (modelPrimsWithKeygen M W) (cliKeygenRunLogged run) qep
          decT encT (liftQueryImplStateT2 (n := KgLogM) bhNoExtWithSpqr)
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)) =
      kgMapLogW (List.map coinBytes)
      (((simulateQ (keygenDrvImplCoinLogged S ℓ (modelPrimsWithKeygen M W) run qep decT encT
          bhNoExtWithSpqr (fun _ _ _ _ _ => some b)) A.run).run {}).run
          (SignalPqxdh.KeyIndState.empty S true)) :=
    congrFun (congrFun hsim {}) (SignalPqxdh.KeyIndState.empty S true)
  rw [hrun]
  congr 1; funext ⟨⟨b', ds⟩, st⟩
  split_ifs
  · exact (kgMapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (kgMapLogW_liftM (List.map coinBytes) List.map_nil _).symm
  · exact (kgMapLogW_pure sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (kgMapLogW_pure (List.map coinBytes) List.map_nil _).symm

/-! ## 2b. Hop A1: Eliminating `run₀` and retained `dir`s (`keygenCliExpCoinLogged` = `keygenModelExpCoinLogged`) -/

private theorem list_getD_eq_getElem_kg {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem u8Vec_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) :
    u8Vec n (CryptoVerification.E2E.vecU8 v) = v := by
  apply Subtype.ext
  change ((CryptoVerification.E2E.ofU8 (CryptoVerification.E2E.vecU8 v)) ++
    List.replicate n 0#8).take n = v.toList
  have hof : CryptoVerification.E2E.ofU8 (CryptoVerification.E2E.vecU8 v) = v.toList := by
    unfold CryptoVerification.E2E.ofU8 CryptoVerification.E2E.vecU8 toU8
    rw [List.map_map]
    have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext fun b => UInt8.toBitVec_ofBitVec b
    rw [hid, List.map_id]
  rw [hof, list_take_append_eq_len _ _ n v.toList_length]

theorem vecU8_u8Vec_of_len {n : Nat} {bs : SignalPqxdh.Bytes} (h : bs.length = n) :
    CryptoVerification.E2E.vecU8 (u8Vec n bs) = bs := by
  unfold CryptoVerification.E2E.vecU8 toU8 u8Vec CryptoVerification.E2E.fitVec
  change (((CryptoVerification.E2E.ofU8 bs ++ List.replicate n 0#8).take n).map UInt8.ofBitVec) = bs
  have hlen : (CryptoVerification.E2E.ofU8 bs).length = n := by simp [CryptoVerification.E2E.ofU8, h]
  rw [list_take_append_eq_len _ _ n hlen]
  unfold CryptoVerification.E2E.ofU8
  rw [List.map_map]
  have hid : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id := funext fun b => UInt8.ofBitVec_toBitVec b
  rw [hid, List.map_id]

private theorem realXeddsaSign_length_64
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (sk msg r : SignalPqxdh.Bytes) :
    (CryptoGames.XEdDSA.realXeddsaSign sk msg r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 :=
    hP.compress_len
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    hP.scalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign
  dsimp only
  simp [hcomp, hadd]

private theorem vecU8_realXeddsaSignVec
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) :
    CryptoVerification.E2E.vecU8 (realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (CryptoVerification.E2E.vecU8 sk) (toU8 m)
        (CryptoVerification.E2E.vecU8 r) := by
  unfold realXeddsaSignVec
  exact vecU8_u8Vec_of_len (realXeddsaSign_length_64 hP _ _ _)

private theorem realPEParams_keyPairOf_pub (sk : List.Vector (BitVec 8) 32) :
    CryptoVerification.E2E.vecU8 (keyPairOf realPEParams.C sk).publicKey.bytes =
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).x25519Base
        (CryptoVerification.E2E.vecU8 sk) := by
  change CryptoVerification.E2E.vecU8
      (CryptoGames.RFC7748.x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar sk)) =
    CryptoVerification.E2E.vecU8
      (CryptoGames.RFC7748.x25519PubFromSecretRef
        (CryptoGames.Ratchet.clampScalar (u8Vec 32 (CryptoVerification.E2E.vecU8 sk))))
  rw [u8Vec_vecU8]

private theorem kyber1024KeyPair_lengths (seed : List (BitVec 8)) :
    (CryptoGames.MLKEM.kyber1024KeyPair seed).1.length = 1568 ∧
    (CryptoGames.MLKEM.kyber1024KeyPair seed).2.length = 3168 := by
  unfold CryptoGames.MLKEM.kyber1024KeyPair
  simp

private theorem kyber1024KemKeyGen_vecU8 (seed : List.Vector (BitVec 8) 64) :
    CryptoGames.MLKEM.kyber1024KemKeyGen (CryptoVerification.E2E.vecU8 seed) =
      (CryptoVerification.E2E.vecU8
          (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair seed.toList).1),
       CryptoVerification.E2E.vecU8
          (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed.toList).2)) := by
  unfold CryptoGames.MLKEM.kyber1024KemKeyGen
  have hseed : (CryptoVerification.E2E.vecU8 seed).map UInt8.toBitVec = seed.toList := by
    unfold CryptoVerification.E2E.vecU8 toU8
    rw [List.map_map]
    have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext fun b => UInt8.toBitVec_ofBitVec b
    rw [hid, List.map_id]
  rw [hseed]
  obtain ⟨h1, h2⟩ := kyber1024KeyPair_lengths seed.toList
  rcases hkp : CryptoGames.MLKEM.kyber1024KeyPair seed.toList with ⟨pk, sk⟩
  rw [hkp] at h1 h2
  dsimp only
  have hbv : ∀ {m : Nat} (xs : List (BitVec 8)), xs.length = m →
      (CryptoGames.MLKEM.toByteVec m xs).toList = xs := by
    intro m xs hlen
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [CryptoGames.MLKEM.toByteVec]
      change ((List.range m).map (fun j => xs.getD j 0#8))[i]'(by simp; omega) = xs[i]
      rw [List.getElem_map, List.getElem_range, list_getD_eq_getElem_kg _ _ _ hi2]
  unfold CryptoVerification.E2E.vecU8 toU8
  rw [hbv pk h1, hbv sk h2]

private theorem sliceVec_eq_vecSlice {m : Nat} (t : List.Vector (BitVec 8) m)
    (off len : Nat) (h : off + len ≤ m) :
    CryptoGames.MLKEM.toByteVec len ((t.toList.drop off).take len) =
      Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t off len h := by
  apply List.Vector.ext; intro i
  simp only [CryptoGames.MLKEM.toByteVec,
    Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice, List.Vector.get_ofFn]
  have hlt : i.val < ((t.toList.drop off).take len).length := by
    simp [t.toList_length]; omega
  change ((List.range len).map (fun j => ((t.toList.drop off).take len).getD j 0#8))[i.val]'(by simp) =
    t.get ⟨off + i.val, by omega⟩
  rw [List.getElem_map, List.getElem_range, list_getD_eq_getElem_kg _ _ _ hlt,
    List.getElem_take, List.getElem_drop]
  rfl

private theorem stride4_eq_splitStrided_fst {m : Nat} (t : List.Vector (BitVec 8) m)
    (off : Nat) (h : off + 256 ≤ m) :
    CryptoVerification.SignalSession.stride4Bytes64 t.toList off =
      (Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitStrided256
        (Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t off 256 h)).1 := by
  apply List.Vector.ext; intro j
  simp only [CryptoVerification.SignalSession.stride4Bytes64,
    Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitStrided256,
    Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice, List.Vector.get_ofFn]
  have hlt : off + 4 * j.val < t.toList.length := by rw [t.toList_length]; omega
  rw [list_getD_eq_getElem_kg _ _ _ hlt]
  rfl

private theorem pqKeygenModel_fields_from_parts (P : Party) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let parts := Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitKeygenTape n t
    let r := pqKeygenModel realPEParams realXeddsaSignVec P n t
    let idPriv := CryptoGames.Ratchet.clampScalar parts.idSkRaw
    let spkPriv := CryptoGames.Ratchet.clampScalar parts.spkSkRaw
    let spkPub := djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes
    let spkSig := realXeddsaSignVec idPriv spkPub parts.rSpk
    let klrPair := CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList
    let klrPub := CryptoGames.MLKEM.toByteVec 1568 klrPair.1
    let klrSec := CryptoGames.MLKEM.toByteVec 3168 klrPair.2
    let klrSig := realXeddsaSignVec idPriv (kyberKey klrPub) parts.rLr
    r.1.me.idPriv = idPriv ∧
    r.1.me.regId = CryptoVerification.SignalSession.le32Val parts.regIdBytes.toList ∧
    r.1.signed = [(1#32, ⟨spkPriv, spkSig, 0#64⟩)] ∧
    r.1.kyberLastResort = [(1#32, ⟨klrPub, klrSec, klrSig, 0#64⟩, [])] ∧
    (∀ o : Fin n,
      CryptoGames.Ratchet.clampScalar
          (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)) =
        CryptoGames.Ratchet.clampScalar (parts.opkSkRaws.get o)) := by
  dsimp only [pqKeygenModel,
    Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitKeygenTape]
  have hid : CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop 0).take 32) =
      Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t 0 32
        (by unfold keygenTapeLen; omega) := sliceVec_eq_vecSlice t 0 32 (by unfold keygenTapeLen; omega)
  have hreg : (t.toList.drop 32).take 4 =
      (Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t 32 4
        (by unfold keygenTapeLen; omega)).toList := by
    apply List.ext_getElem
    · simp [t.toList_length]; unfold keygenTapeLen; omega
    · intro i h1 h2
      simp only [Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice,
        List.Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
      rfl
  have hspk : CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop 36).take 32) =
      Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t 36 32
        (by unfold keygenTapeLen; omega) := sliceVec_eq_vecSlice t 36 32 (by unfold keygenTapeLen; omega)
  have hrspk : CryptoGames.MLKEM.toByteVec 64 ((t.toList.drop 68).take 64) =
      Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t 68 64
        (by unfold keygenTapeLen; omega) := sliceVec_eq_vecSlice t 68 64 (by unfold keygenTapeLen; omega)
  have hlr : CryptoVerification.SignalSession.stride4Bytes64 t.toList 132 =
      (Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitStrided256
        (Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t 132 256
          (by unfold keygenTapeLen; omega))).1 :=
    stride4_eq_splitStrided_fst t 132 (by unfold keygenTapeLen; omega)
  have hrlr : CryptoGames.MLKEM.toByteVec 64 ((t.toList.drop 388).take 64) =
      Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.vecSlice t 388 64
        (by unfold keygenTapeLen; omega) := sliceVec_eq_vecSlice t 388 64 (by unfold keygenTapeLen; omega)
  refine ⟨by rw [hid]; rfl, by rw [hreg]; rfl, by rw [hid, hspk, hrspk]; rfl, by rw [hid, hlr, hrlr]; rfl, fun o => ?_⟩
  simp only [List.Vector.get_ofFn]
  congr 1
  exact sliceVec_eq_vecSlice t (452 + 352 * o.val) 32 (by unfold keygenTapeLen; omega)

/-! ### General CPS relational coupling over `StateT σ₁ (StateT τ₁ CoinLogM)` -/

theorem kgWriterT_run_pure {α : Type} (a : α) :
    (pure a : CoinLogM α).run = pure (a, []) := rfl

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
    exact ih r s₁' k₁' s₂' k₂' hR'
      (fun x => cont₁ (x.1, w ++ x.2)) (fun x => cont₂ (x.1, w ++ x.2))
      fun a s₁'' k₁'' s₂'' k₂'' w' hR'' => hcont a s₁'' k₁'' s₂'' k₂'' (w ++ w') hR''

/-! ### Pure-model `keygen` game (`keygenModelExpCoinLogged`, zero `run₀`, zero retained dirs) -/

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
    QueryImpl (SignalPqxdh.keyIndSpec S) (KgModDrvM S l) := fun q =>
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
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KgModDrvM S l) := fun ⟨i, q⟩ => do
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
    QueryImpl (CryptoVerification.E2E.bhDrCtlSpec S) (KgModDrvM S l)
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
    have hf2 : CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some (djbKey ⟨baseKeyL, hbk⟩)) =
        [0x12#8, 0x21#8, 0x05#8] ++ baseKeyL := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField djbKey
      simp only [List.Vector.toList_mk, List.length_cons, hbk,
        show 32 + 1 = 33 from rfl,
        show CryptoGames.LibsignalSessionApi.Prost.key 2 2 = [0x12#8] by rw [prost_key_lt128_kg 2 2 (by omega)],
        show CryptoGames.LibsignalSessionApi.Prost.varint 33 = [0x21#8] by rw [CryptoGames.LibsignalSessionApi.Prost.varint]; simp,
        List.cons_append, List.nil_append]
    have hf3 : CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some (djbKey ⟨idPubL, hid⟩)) =
        [0x1a#8, 0x21#8, 0x05#8] ++ idPubL := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField djbKey
      simp only [List.Vector.toList_mk, List.length_cons, hid,
        show 32 + 1 = 33 from rfl,
        show CryptoGames.LibsignalSessionApi.Prost.key 3 2 = [0x1a#8] by rw [prost_key_lt128_kg 3 2 (by omega)],
        show CryptoGames.LibsignalSessionApi.Prost.varint 33 = [0x21#8] by rw [CryptoGames.LibsignalSessionApi.Prost.varint]; simp,
        List.cons_append, List.nil_append]
    have hf4 : CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some inner) =
        [0x22#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ inner := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [show CryptoGames.LibsignalSessionApi.Prost.key 4 2 = [0x22#8] by rw [prost_key_lt128_kg 4 2 (by omega)]]
    have hf5 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) =
        [0x28#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint regId.toNat := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [show CryptoGames.LibsignalSessionApi.Prost.key 5 0 = [0x28#8] by rw [prost_key_lt128_kg 5 0 (by omega)]]
    have hf6 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) =
        [0x30#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint spkId.toNat := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [show CryptoGames.LibsignalSessionApi.Prost.key 6 0 = [0x30#8] by rw [prost_key_lt128_kg 6 0 (by omega)]]
    have hf7 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some kpkId) =
        [0x38#8] ++ CryptoGames.LibsignalSessionApi.Prost.varint kpkId.toNat := by
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [show CryptoGames.LibsignalSessionApi.Prost.key 7 0 = [0x38#8] by rw [prost_key_lt128_kg 7 0 (by omega)]]
    have hv1569 : CryptoGames.LibsignalSessionApi.Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp only [show ¬(1569 < 128) by omega, ↓reduceDIte]
      rw [CryptoGames.LibsignalSessionApi.Prost.varint]
      simp [show 1569 / 128 < 128 by omega]
    have hf8 : CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (some (kyberKey ⟨kyberCtL, hct⟩)) =
        [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kyberCtL := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField kyberKey
      simp only [List.Vector.toList_mk, List.length_cons, hct,
        show 1568 + 1 = 1569 from rfl,
        show CryptoGames.LibsignalSessionApi.Prost.key 8 2 = [0x42#8] by rw [prost_key_lt128_kg 8 2 (by omega)],
        hv1569, List.cons_append, List.nil_append]
    let tail8 : List (BitVec 8) := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: kyberCtL
    let tail7 : List (BitVec 8) := 0x38#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint kpkId.toNat ++ tail8)
    let tail6 : List (BitVec 8) := 0x30#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint spkId.toNat ++ tail7)
    let tail5 : List (BitVec 8) := 0x28#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint regId.toNat ++ tail6)
    let tail4 : List (BitVec 8) := 0x22#8 :: (CryptoGames.LibsignalSessionApi.Prost.varint inner.length ++ (inner ++ tail5))
    let tail3 : List (BitVec 8) := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++ tail4)
    let tail2 : List (BitVec 8) := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++ tail3)
    have hbytes :
        (CryptoVerification.E2E.PreKeyMessageFields.mk regId opkId spkId kpkId
          ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩ ⟨idPubL, hid⟩ inner).bytes =
        CryptoGames.LibsignalSession.versionByte CryptoGames.LibsignalSession.currentVersion ::
          (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) := by
      unfold CryptoVerification.E2E.PreKeyMessageFields.bytes
        CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
      rw [hf2, hf3, hf4, hf5, hf6, hf7, hf8]
      simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8, List.append_assoc]
    have hopk_parse : CryptoVerification.E2E.bhParseOptPreKeyId
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId ++ tail2) =
        some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
      cases opkId with
      | none =>
          simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field, tail2,
            CryptoVerification.E2E.bhParseOptPreKeyId]
      | some v =>
          have hf1 : CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 (some v) =
              0x08#8 :: CryptoGames.LibsignalSessionApi.Prost.varint v.toNat := by
            unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
            rw [show CryptoGames.LibsignalSessionApi.Prost.key 1 0 = [0x08#8] by rw [prost_key_lt128_kg 1 0 (by omega)]]
            rfl
          rw [hf1, List.cons_append]
          simp [CryptoVerification.E2E.bhParseOptPreKeyId,
            CryptoVerification.E2E.bhReadProstVarint_varint_append]
    rw [hbytes]
    unfold CryptoVerification.E2E.bhDecodePreKeyMsgERaw
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hopk_parse, Option.bind]
    have ht1 : (baseKeyL ++ tail3).take 32 = baseKeyL := list_take_append_eq_len _ _ 32 hbk
    have hd1 : (baseKeyL ++ tail3).drop 32 = tail3 := list_drop_append_eq_len _ _ 32 hbk
    have ht2 : (idPubL ++ tail4).take 32 = idPubL := list_take_append_eq_len _ _ 32 hid
    have hd2 : (idPubL ++ tail4).drop 32 = tail4 := list_drop_append_eq_len _ _ 32 hid
    have ht3 : (inner ++ tail5).take inner.length = inner := List.take_left
    have hd3 : (inner ++ tail5).drop inner.length = tail5 := List.drop_left
    have ht4 : kyberCtL.take 1568 = kyberCtL := by simp [hct]
    cases opkId <;>
      simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8,
        CryptoVerification.E2E.bhParseDjbKeyField,
        CryptoVerification.E2E.bhParseInnerMsgFieldWithRest,
        CryptoVerification.E2E.bhReadProstVarint_varint_append,
        CryptoVerification.E2E.bhParseUint32Field,
        CryptoVerification.E2E.bhParseKyberCtField, Option.bind,
        ht1, hd1, ht2, hd2, ht3, hd3, ht4, hbk, hid, hct]
  unfold bhDecodePreKeyMsgE
  rw [hraw]
  simp

theorem bhDecodePreKeyMsgE_eq_some_imp_kg {c : Bytes}
    {m : CryptoVerification.E2E.PreKeyMessageFields} (h : bhDecodePreKeyMsgE c = some m) :
    c = CryptoVerification.E2E.wirePrekey :: m.bytes ∧
      c.head? = some CryptoVerification.E2E.wirePrekey := by
  unfold bhDecodePreKeyMsgE at h
  rcases hraw : CryptoVerification.E2E.bhDecodePreKeyMsgERaw c with _ | m' <;> rw [hraw] at h
  · cases h
  · dsimp only at h
    by_cases heq : (c == CryptoVerification.E2E.wirePrekey :: m'.bytes) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h; subst h
      have hc : c = CryptoVerification.E2E.wirePrekey :: m'.bytes := beq_iff_eq.mp heq
      exact ⟨hc, by rw [hc]; rfl⟩
    · simp [heq] at h

theorem bhDecodePreKeyMsgE_head_ne_kg {c : Bytes}
    (h : c.head? ≠ some CryptoVerification.E2E.wirePrekey) :
    bhDecodePreKeyMsgE c = none := by
  cases hdec : bhDecodePreKeyMsgE c with
  | none => rfl
  | some m => exact absurd (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).2 h

private def PqPartyCoreEq (hdr : SignalPqxdh.HandshakeHdr) (p₁ p₂ : PqParty) : Prop :=
  p₁.party = p₂.party ∧ p₁.me = p₂.me ∧ p₁.peerId = p₂.peerId ∧ p₁.session = p₂.session ∧
  (p₁.party = .B → p₁.session = none →
    p₁.signed = p₂.signed ∧
    p₁.kyberLastResort = p₂.kyberLastResort ∧
    List.lookup 1#32 p₁.kyberOneTime = none ∧
    p₂.kyberOneTime = [] ∧
    (∀ id, hdr.opkId? = some id →
      List.lookup id.toBitVec p₁.oneTime = List.lookup id.toBitVec p₂.oneTime))

private theorem pqParty_trusts_eq_of_peerId {p₁ p₂ : PqParty} (h : p₁.peerId = p₂.peerId)
    (k : CryptoGames.LibsignalSession.IdentityKey) :
    p₁.trusts k = p₂.trusts k := by
  unfold PqParty.trusts; rw [h]

private theorem pqInitModel_coreEq {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr} {p₁ p₂ : PqParty}
    (hp : p₁.party = p₂.party) (hme : p₁.me = p₂.me) (hpeer : p₁.peerId = p₂.peerId)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    (pqInitModel X W p₁ b t = some none ∧ pqInitModel X W p₂ b t = some none) ∨
    (∃ p₁' p₂' x g,
      pqInitModel X W p₁ b t = some (some (p₁', [])) ∧
      pqInitModel X W p₂ b t = some (some (p₂', [])) ∧
      p₁'.session = some (x, g) ∧ p₂'.session = some (x, g) ∧
      PqPartyCoreEq hdr p₁' p₂') := by
  unfold pqInitModel
  rw [pqParty_trusts_eq_of_peerId hpeer, hp, hme]
  by_cases ht : (!p₂.trusts ⟨⟨b.idPub⟩⟩) = true
  · simp [ht]
  · simp only [Bool.not_eq_true] at ht
    rw [ht]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hinit : CryptoVerification.E2E.initiateState X W p₂.party p₂.me b t with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some xg =>
        rcases xg with ⟨x, g⟩
        refine Or.inr ⟨{ p₁ with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) },
          { p₂ with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }, x, g,
          by simp [hp, hme], rfl, rfl, rfl, ?_⟩
        exact ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩

private theorem pqSendModel_coreEq {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr}
    {p₁ p₂ : PqParty} (hcore : PqPartyCoreEq hdr p₁ p₂) (m r : List (BitVec 8)) :
    (pqSendModel W p₁ m r = none ∧ pqSendModel W p₂ m r = none) ∨
    (pqSendModel W p₁ m r = some none ∧ pqSendModel W p₂ m r = some none) ∨
    (∃ p₁' p₂' x g' wire,
      pqSendModel W p₁ m r = some (some (p₁', wire)) ∧
      pqSendModel W p₂ m r = some (some (p₂', wire)) ∧
      p₁'.session = some (x, g') ∧ p₂'.session = some (x, g') ∧
      PqPartyCoreEq hdr p₁' p₂' ∧
      (∀ x0 g0, p₁.session = some (x0, g0) → x = x0) ∧
      CryptoVerification.SignalSession.lastResortUses p₁' =
        CryptoVerification.SignalSession.lastResortUses p₁) := by
  obtain ⟨hp, hme, hpeer, hsess, _⟩ := hcore
  unfold pqSendModel
  cases hs1 : p₁.session with
  | none =>
      have hs2 : p₂.session = none := hsess ▸ hs1
      rw [hs2]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | some xg =>
      rcases xg with ⟨x, g⟩
      have hs2 : p₂.session = some (x, g) := hsess ▸ hs1
      rw [hs2]
      dsimp only
      cases henc : CryptoGames.LibsignalSession.SessionState.messageEncrypt W.C protoSignalCodec
          (CryptoVerification.E2E.pqxdhSpqrSession W)
          ((CryptoVerification.E2E.pqxdhSessionParams W).sendAddrs g.party) m r g.session with
      | mk res s' =>
          cases res with
          | error e =>
              cases e <;> simp
          | ok msg =>
              dsimp only
              cases hrem : g.session.remoteIdentity with
              | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | some k =>
                  dsimp only
                  rw [pqParty_trusts_eq_of_peerId hpeer]
                  by_cases hnt : (!p₂.trusts k) = true
                  · simp [hnt]
                  · simp only [Bool.not_eq_true] at hnt
                    rw [hnt]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    refine Or.inr (Or.inr ⟨_, _, x, { g with session := s' }, _, rfl, rfl, rfl, rfl,
                      ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩,
                      fun x0 g0 h0 => by injection h0 with h1; exact (Prod.mk.inj h1).1, rfl⟩)

private theorem pqRecvWhisperModel_coreEq {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr}
    {p₁ p₂ : PqParty} (hcore : PqPartyCoreEq hdr p₁ p₂) (body : List (BitVec 8)) (rc : BitVec 256) :
    (pqRecvWhisperModel W p₁ body rc = none ∧ pqRecvWhisperModel W p₂ body rc = none) ∨
    (pqRecvWhisperModel W p₁ body rc = some none ∧ pqRecvWhisperModel W p₂ body rc = some none) ∨
    (∃ p₁' p₂' x g' pt,
      pqRecvWhisperModel W p₁ body rc = some (some (p₁', pt)) ∧
      pqRecvWhisperModel W p₂ body rc = some (some (p₂', pt)) ∧
      p₁'.session = some (x, g') ∧ p₂'.session = some (x, g') ∧
      PqPartyCoreEq hdr p₁' p₂' ∧
      (∀ x0 g0, p₁.session = some (x0, g0) → x = x0) ∧
      CryptoVerification.SignalSession.lastResortUses p₁' =
        CryptoVerification.SignalSession.lastResortUses p₁) := by
  obtain ⟨hp, hme, hpeer, hsess, _⟩ := hcore
  unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  cases hs1 : p₁.session with
  | none =>
      have hs2 : p₂.session = none := hsess ▸ hs1
      rw [hs2]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | some xg =>
      rcases xg with ⟨x, g⟩
      have hs2 : p₂.session = some (x, g) := hsess ▸ hs1
      rw [hs2]
      dsimp only
      cases htry : SignalMessage.tryFrom protoSignalCodec body with
      | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | ok msg =>
          dsimp only
          cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C
              (CryptoVerification.E2E.pqxdhSpqrSession W)
              ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs g.party)
              msg .whisper rc g.session with
          | mk res s' =>
              cases res with
              | error e => cases e <;> simp
              | ok pt =>
                  dsimp only
                  cases hrem : s'.remoteIdentity with
                  | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                  | some k =>
                      dsimp only
                      rw [pqParty_trusts_eq_of_peerId hpeer]
                      by_cases hnt : (!p₂.trusts k) = true
                      · simp [hnt]
                      · simp only [Bool.not_eq_true] at hnt
                        rw [hnt]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        refine Or.inr (Or.inr ⟨_, _, x, { g with session := s' }, pt, rfl, rfl, rfl, rfl,
                          ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩,
                          fun x0 g0 h0 => by injection h0 with h1; exact (Prod.mk.inj h1).1, rfl⟩)

private theorem pqRecvPrekeyModel_coreEq_some {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr} {p₁ p₂ : PqParty}
    {x : CryptoVerification.E2E.RecordExtras} {g : CryptoGames.LibsignalSession.GhostState Bytes}
    (hcore : PqPartyCoreEq hdr p₁ p₂) (hs1 : p₁.session = some (x, g))
    (m : CryptoVerification.E2E.PreKeyMessageFields) (rc : BitVec 256) :
    (pqRecvPrekeyModel X W p₁ m rc = none ∧ pqRecvPrekeyModel X W p₂ m rc = none) ∨
    (pqRecvPrekeyModel X W p₁ m rc = some none ∧ pqRecvPrekeyModel X W p₂ m rc = some none) ∨
    (∃ p₁' p₂' g' pt,
      pqRecvPrekeyModel X W p₁ m rc = some (some (p₁', pt)) ∧
      pqRecvPrekeyModel X W p₂ m rc = some (some (p₂', pt)) ∧
      p₁'.session = some (x, g') ∧ p₂'.session = some (x, g') ∧
      PqPartyCoreEq hdr p₁' p₂' ∧
      CryptoVerification.SignalSession.lastResortUses p₁' =
        CryptoVerification.SignalSession.lastResortUses p₁) := by
  obtain ⟨hp, hme, hpeer, hsess, _⟩ := hcore
  have hs2 : p₂.session = some (x, g) := hsess ▸ hs1
  unfold pqRecvPrekeyModel
  cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ok inner =>
      dsimp only
      rw [pqParty_trusts_eq_of_peerId hpeer]
      by_cases hnt : (!p₂.trusts ⟨⟨m.idPub⟩⟩) = true
      · simp [hnt]
      · simp only [Bool.not_eq_true] at hnt
        rw [hnt, hs1, hs2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hmat : CryptoVerification.SignalSession.PqSessionMatches x g m
        · simp only [hmat, ↓reduceIte]
          by_cases hrem : g.session.remoteIdentity ≠ some ⟨⟨m.idPub⟩⟩
          · simp [hrem]
          · simp only [hrem, ↓reduceIte]
            cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C
                (CryptoVerification.E2E.pqxdhSpqrSession W)
                ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs g.party)
                inner .preKey rc g.session with
            | mk res s' =>
                cases res with
                | error e => cases e <;> simp
                | ok pt =>
                    refine Or.inr (Or.inr ⟨_, _, { g with session := s' }, pt, rfl, rfl, rfl, rfl,
                      ⟨hp, hme, rfl, rfl, fun _ h => by cases h⟩, rfl⟩)
        · simp [hmat]

private theorem lastResortUses_markKyberUsed_le_add_one {p₁ p₁' : PqParty}
    {m : CryptoVerification.E2E.PreKeyMessageFields}
    (hkot : List.lookup m.kpkId p₁.kyberOneTime = none)
    (hklr : p₁.kyberLastResort.length ≤ 1)
    (hmk : CryptoVerification.SignalSession.markKyberUsed p₁ m = some p₁') :
    CryptoVerification.SignalSession.lastResortUses p₁' ≤
      CryptoVerification.SignalSession.lastResortUses p₁ + 1 := by
  unfold CryptoVerification.SignalSession.markKyberUsed at hmk
  rw [hkot] at hmk
  dsimp only at hmk
  cases hlu : List.lookup m.kpkId p₁.kyberLastResort with
  | none => simp [hlu] at hmk
  | some ks =>
      rcases ks with ⟨k, seen⟩
      rw [hlu] at hmk
      dsimp only at hmk
      by_cases hcond : 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen
      · simp [hcond] at hmk
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hmk
        subst hmk
        unfold CryptoVerification.SignalSession.lastResortUses
        cases hl : p₁.kyberLastResort with
        | nil => simp [hl] at hlu
        | cons e tl =>
            cases tl with
            | cons _ _ => simp [hl] at hklr
            | nil =>
                rcases e with ⟨i, k0, s0⟩
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                split_ifs <;> simp

private theorem pqRecvPrekeyModel_coreEq_none {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    {W : PEParams} {hdr : SignalPqxdh.HandshakeHdr} {p₁ p₂ : PqParty}
    (hcore : PqPartyCoreEq hdr p₁ p₂)
    (hpB : p₁.party = .B) (hs1 : p₁.session = none)
    (hklr_len : p₁.kyberLastResort.length ≤ 1)
    (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hkpk : m.kpkId = 1#32)
    (hopk : m.opkId = hdr.opkId?.map UInt32.toBitVec)
    (rc : BitVec 256) :
    (pqRecvPrekeyModel X W p₁ m rc = none ∧ pqRecvPrekeyModel X W p₂ m rc = none) ∨
    (pqRecvPrekeyModel X W p₁ m rc = some none ∧ pqRecvPrekeyModel X W p₂ m rc = some none) ∨
    (∃ p₁' p₂' x' g' pt,
      pqRecvPrekeyModel X W p₁ m rc = some (some (p₁', pt)) ∧
      pqRecvPrekeyModel X W p₂ m rc = some (some (p₂', pt)) ∧
      p₁'.session = some (x', g') ∧ p₂'.session = some (x', g') ∧
      PqPartyCoreEq hdr p₁' p₂' ∧
      x'.aliceBaseKey = djbKey m.baseKey ∧
      (SignalMessage.tryFrom protoSignalCodec m.inner).isOk = true ∧
      CryptoVerification.SignalSession.lastResortUses p₁' ≤
        CryptoVerification.SignalSession.lastResortUses p₁ + 1) := by
  obtain ⟨hp, hme, hpeer, hsess, hB⟩ := hcore
  obtain ⟨hsig, hklr, hkot1, hkot2, hopk_lu⟩ := hB hpB hs1
  have hs2 : p₂.session = none := hsess ▸ hs1
  have hpk_eq : CryptoVerification.SignalSession.preKeysNamedBy p₁ m =
      CryptoVerification.SignalSession.preKeysNamedBy p₂ m := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    rw [hsig, hkpk, hkot1, hkot2, hklr]
    dsimp only
    cases List.lookup m.spkId p₂.signed with
    | none => rfl
    | some s =>
        cases (List.lookup 1#32 p₂.kyberLastResort).map Prod.fst with
        | none => rfl
        | some k =>
            dsimp only
            cases hopk_h : hdr.opkId? with
            | none =>
                have hmopk : m.opkId = none := by rw [hopk, hopk_h]; rfl
                rw [hmopk]; rfl
            | some id =>
                have hmopk : m.opkId = some id.toBitVec := by rw [hopk, hopk_h]; rfl
                rw [hmopk]
                dsimp only
                rw [hopk_lu id hopk_h]; rfl
  unfold pqRecvPrekeyModel
  cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ok inner =>
      dsimp only
      rw [pqParty_trusts_eq_of_peerId hpeer]
      by_cases hnt : (!p₂.trusts ⟨⟨m.idPub⟩⟩) = true
      · simp [hnt]
      · simp only [Bool.not_eq_true] at hnt
        rw [hnt, hs1, hs2, hpk_eq, hp, hme]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hpk : CryptoVerification.SignalSession.preKeysNamedBy p₂ m with
        | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | some k =>
            dsimp only
            cases hrec : CryptoVerification.E2E.recvPrekeyState X W p₂.party p₂.me k m rc with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some opt =>
                cases opt with
                | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                | some res =>
                    rcases res with ⟨x', g', pt⟩
                    dsimp only
                    have habk : x'.aliceBaseKey = djbKey m.baseKey := by
                      unfold CryptoVerification.E2E.recvPrekeyState at hrec
                      rw [htry] at hrec; dsimp only at hrec
                      split_ifs at hrec
                      · simp at hrec
                      · cases hak : SignalPqxdh.Model.acceptKeys
                            (CryptoVerification.E2E.modelPrims X W)
                            (CryptoVerification.E2E.acceptInput W p₂.me k m) with
                        | none => simp [hak] at hrec
                        | some dk =>
                            rw [hak] at hrec; dsimp only at hrec
                            cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
                                W.C (CryptoVerification.E2E.pqxdhSpqrSession W)
                                ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs p₂.party)
                                inner .preKey rc _ with
                            | mk rdec sdec =>
                                rw [hdec] at hrec
                                cases rdec with
                                | error e => cases e <;> simp at hrec
                                | ok pt0 =>
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hrec
                                    rcases hrec with ⟨rfl, _, _⟩
                                    rfl
                    have hmk_iff :
                        (CryptoVerification.SignalSession.markKyberUsed p₁ m = none ∧
                          CryptoVerification.SignalSession.markKyberUsed p₂ m = none) ∨
                        (∃ st1 st2,
                          CryptoVerification.SignalSession.markKyberUsed p₁ m = some st1 ∧
                          CryptoVerification.SignalSession.markKyberUsed p₂ m = some st2 ∧
                          st1.party = st2.party ∧ st1.me = st2.me) := by
                      unfold CryptoVerification.SignalSession.markKyberUsed
                      rw [hkpk, hkot1, hkot2, hklr]
                      dsimp only
                      cases List.lookup 1#32 p₂.kyberLastResort with
                      | none => exact Or.inl ⟨rfl, rfl⟩
                      | some ks =>
                          dsimp only
                          split_ifs
                          · exact Or.inl ⟨rfl, rfl⟩
                          · exact Or.inr ⟨_, _, rfl, rfl, hp, hme⟩
                    rcases hmk_iff with ⟨hmk1, hmk2⟩ | ⟨st1, st2, hmk1, hmk2, hstp, hstme⟩
                    · rw [hmk1, hmk2]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                    · rw [hmk1, hmk2]
                      have hrm_p : (CryptoVerification.SignalSession.removeOpk st1 m).party =
                          (CryptoVerification.SignalSession.removeOpk st2 m).party := by
                        unfold CryptoVerification.SignalSession.removeOpk
                        cases m.opkId <;> exact hstp
                      have hrm_me : (CryptoVerification.SignalSession.removeOpk st1 m).me =
                          (CryptoVerification.SignalSession.removeOpk st2 m).me := by
                        unfold CryptoVerification.SignalSession.removeOpk
                        cases m.opkId <;> exact hstme
                      have hrm_lr : CryptoVerification.SignalSession.lastResortUses
                            (CryptoVerification.SignalSession.removeOpk st1 m) =
                          CryptoVerification.SignalSession.lastResortUses st1 := by
                        unfold CryptoVerification.SignalSession.removeOpk
                        cases m.opkId <;> rfl
                      have hlr_le : CryptoVerification.SignalSession.lastResortUses st1 ≤
                          CryptoVerification.SignalSession.lastResortUses p₁ + 1 :=
                        lastResortUses_markKyberUsed_le_add_one (hkpk ▸ hkot1) hklr_len hmk1
                      refine Or.inr (Or.inr ⟨_, _, x', g', pt, rfl, rfl, rfl, rfl,
                        ⟨hrm_p, hrm_me, rfl, rfl, fun _ h => by cases h⟩, habk, rfl, ?_⟩)
                      change CryptoVerification.SignalSession.lastResortUses
                          (CryptoVerification.SignalSession.removeOpk st1 m) ≤ _
                      rw [hrm_lr]; exact hlr_le

/-! ### Single-call CLI-to-model step bridges (`init`, `send`, `recv`, `cliOracleImplRM`) -/

private def KgPartyRel (n : Nat) (hdr : SignalPqxdh.HandshakeHdr) (P : Party)
    (s₁ : KeygenCliPartyState) (s₂ : KgModPartyState) : Prop :=
  s₁.bin = s₂.bin ∧
  s₁.bin.party = P ∧
  s₁.paths = cliKeygenPartyPaths P n ∧
  ∃ pq₁ : PqParty,
    KeygenDirInv realPEParams P n pq₁ s₁.dir ∧
    CryptoVerification.SignalSession.lastResortUses pq₁ ≤ 1 ∧
    pq₁.kyberLastResort.length ≤ 1 ∧
    PqPartyCoreEq hdr pq₁ s₂.pq ∧
    match pq₁.session with
    | none =>
        P = .B ∧ s₁.bin.bytes = [] ∧ s₁.bin.epochs = { epoch := 0, chains := [] } ∧
        CryptoVerification.SignalSession.lastResortUses pq₁ = 0
    | some (x, g) =>
        s₁.bin.bytes = encodeRecordUnderExtras (fun _ => x) g ∧
        (P = .B → 0 < s₁.bin.epochs.epoch ∧ x.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk))

private theorem publicBundleOf_files_kg (b : PreKeyBundleFields) :
    (∀ f ∈ (publicBundleOf b).files bundleDir, IsKeygenFsKey (Arm64.normalizePath f.1)) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes) := by
  have hcap := (publicBundleOf_files_le_fileCap b bundleDir).1
  refine ⟨?_, ?_⟩
  · intro f hf
    unfold CryptoVerification.SignalSession.PublicBundle.files publicBundleOf at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | hopk
    · exact Or.inr (Or.inl ⟨"bundle", "identity-key", by dsimp only; decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "registration-id", by dsimp only; decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "signed-pre-key", by dsimp only; decide, by decide⟩)
    · exact Or.inr (Or.inl ⟨"bundle", "kyber-pre-key", by dsimp only; decide, by decide⟩)
    · cases hb : b.opk with
      | none => simp [hb] at hopk
      | some ik =>
          simp only [hb, Option.map_some, List.mem_singleton] at hopk
          subst hopk
          exact Or.inr (Or.inl ⟨"bundle", "one-time-pre-key", by dsimp only; decide, by decide⟩)
  · intro f hf
    refine ⟨?_, ?_, (hcap f.1 f.2 hf).2⟩
    · unfold CryptoVerification.SignalSession.PublicBundle.files publicBundleOf at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl | rfl) | hopk
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · cases hb : b.opk with
        | none => simp [hb] at hopk
        | some ik => simp only [hb, Option.map_some, List.mem_singleton] at hopk; subst hopk; dsimp only; decide
    · unfold CryptoVerification.SignalSession.PublicBundle.files publicBundleOf at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl | rfl) | hopk
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · cases hb : b.opk with
        | none => simp [hb] at hopk
        | some ik => simp only [hb, Option.map_some, List.mem_singleton] at hopk; subst hopk; dsimp only; decide

private theorem filesOf_append_nonPub_right {dir extra : List (String × List (BitVec 8))}
    (hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_npub : ∀ f ∈ extra, isPublicPath f.1 = false)
    {p : String} (hpub : isPublicPath p = true) :
    filesOf (dir ++ extra) p = filesOf dir p := by
  have hkeys_all : ∀ f ∈ dir ++ extra, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra f)
  by_cases hpk : IsKeygenFsKey (Arm64.normalizePath p)
  · rw [filesOf_eq_last_kg _ p hpk hkeys_all, filesOf_eq_last_kg _ p hpk hkeys_dir,
      List.reverse_append, List.find?_append]
    have hnone : extra.reverse.find? (fun e => Arm64.normalizePath e.1 == Arm64.normalizePath p) = none := by
      rw [List.find?_eq_none]
      intro e he hmatch
      have heq := eq_of_beq hmatch
      have h1 := hextra_npub e (List.mem_reverse.mp he)
      unfold isPublicPath at h1 hpub
      rw [heq, hpub] at h1
      cases h1
    rw [hnone]; rfl
  · rw [filesOf_of_not_isKeygenFsKey _ p hkeys_all hpk,
      filesOf_of_not_isKeygenFsKey _ p hkeys_dir hpk]

private theorem cliKeygenInitM_eq_kgModInit {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} {n : Nat} (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {hdr : SignalPqxdh.HandshakeHdr}
    {stA_pre stA_min : PqParty} {dirA : List (String × List (BitVec 8))}
    (hInv : KeygenDirInv realPEParams .A n stA_pre dirA)
    (hsess : stA_pre.session = none)
    (hlr : CryptoVerification.SignalSession.lastResortUses stA_pre ≤ 1)
    (hklr : stA_pre.kyberLastResort.length ≤ 1)
    (hp2 : stA_min.party = .A) (hme : stA_pre.me = stA_min.me) (hpeer : stA_pre.peerId = stA_min.peerId)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen) :
    let opt1 :=
      (cliKeygenAfter .A (cliKeygenPartyPaths .A n)
        (run₀ (cliKeygenInitInp dirA ((publicBundleOf b).files bundleDir) t))).map
        fun (dir', recA, _) =>
          ({ bin := { party := .A, bytes := recA, epochs := { epoch := 0, chains := [(⟨b.spkPub⟩, 0)] } }
             paths := cliKeygenPartyPaths .A n
             dir := dir' } : KeygenCliPartyState)
    let opt2 := kgModInit X realPEParams stA_min b t
    (opt1 = none ∧ opt2 = none) ∨
    (∃ s₁ s₂, opt1 = some s₁ ∧ opt2 = some s₂ ∧ KgPartyRel n hdr .A s₁ s₂) := by
  dsimp only
  obtain ⟨hbn_kg, hbn_load⟩ := publicBundleOf_files_kg b
  have hstA_p : stA_pre.party = .A := hInv.1.1
  have hdom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
      ((st₀.session = none ∧
          ∃ (b' : PreKeyBundleFields) (t' : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen),
            pqInitInputs realPEParams stA_pre b t = pqInitInputs realPEParams st₀ b' t') ∨
        (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
          m.length < 2 ^ 32 ∧ pqInitInputs realPEParams stA_pre b t = pqSendInputs realPEParams st₀ m r) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ pqInitInputs realPEParams stA_pre b t = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wireWhisper :: c) rc) ∨
        (∃ (m : CryptoVerification.E2E.PreKeyMessageFields) (rc : BitVec 256),
          m.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st₀.session = some (x, g) → CryptoVerification.SignalSession.PqSessionMatches x g m) ∧
          pqInitInputs realPEParams stA_pre b t = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wirePrekey :: m.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some CryptoVerification.E2E.wireWhisper ∧
          c.head? ≠ some CryptoVerification.E2E.wirePrekey ∧
          pqInitInputs realPEParams stA_pre b t = pqRecvInputs realPEParams st₀ c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ CryptoVerification.SignalSession.PksmRejectedAt st₀ body ∧
          pqInitInputs realPEParams stA_pre b t = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wirePrekey :: body) rc)) :=
    ⟨stA_pre, hInv.2.1, Or.inl ⟨hsess, b, t, rfl⟩⟩
  have hrun_via := keygenRun_via_hDir hDir hInv hdom
    (cmd := .init (keygenPartyAddress .B) bundleDir)
    (extra := (publicBundleOf b).files bundleDir) (coins := t.toList) (stdin := [])
    (by unfold pqInitInputs CryptoVerification.SignalSession.pqInputs; rw [hstA_p]; rfl)
    rfl rfl (fun _ _ h => by injection h with _ h2; exact h2.symm) rfl hbn_kg hbn_load
    (fun h => by unfold pqInitInputs CryptoVerification.SignalSession.pqInputs at h; simp at h)
    (by rw [t.toList_length]; unfold CryptoVerification.E2E.initiateTapeLen fileCapBytes; omega)
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_via
  have hspec₁ := (hSpec stA_pre hInv.2.1).1 b t hsess
  rw [ho₁] at hspec₁
  injection hspec₁ with ho₁_eq
  subst ho₁_eq
  dsimp only [cliKeygenInitInp]
  rw [ho₂]
  have hcore := pqInitModel_coreEq (X := X) (W := realPEParams) (hdr := hdr)
    (hstA_p.trans hp2.symm) hme hpeer b t
  rcases hcore with ⟨hm1, hm2⟩ | ⟨p₁', p₂', x, g, hm1, hm2, hs1', hs2', hcore'⟩
  · left
    have hnz : ∀ out fs, pqxdhExpectedOutcome realPEParams (pqInitInputs realPEParams stA_pre b t)
        (pqInitModel X realPEParams stA_pre b t) ≠ .exited 0 out fs := by
      rw [hm1]; intro out fs h; cases h
    have haft := cliKeygenAfter_of_nonZero_outcome (P := .A) (n := n) hODRE hnz
    rw [haft]
    unfold kgModInit
    rw [hm2]
    exact ⟨rfl, rfl⟩
  · right
    have hstep : PqStep X realPEParams stA_pre p₁' := PqStep.init b t p₁' [] hsess hm1
    have hlr' : CryptoVerification.SignalSession.lastResortUses p₁' ≤ 1 := by
      unfold pqInitModel at hm1
      split_ifs at hm1
      · cases hm1
      · cases hinit : CryptoVerification.E2E.initiateState X realPEParams stA_pre.party stA_pre.me b t with
        | none => rw [hinit] at hm1; cases hm1
        | some xg =>
            rw [hinit] at hm1
            simp only [Option.some.injEq, Prod.mk.injEq] at hm1
            rcases hm1 with ⟨rfl, -⟩
            exact hlr
    have hklr' : p₁'.kyberLastResort.length ≤ 1 := by
      unfold pqInitModel at hm1
      split_ifs at hm1
      · cases hm1
      · cases hinit : CryptoVerification.E2E.initiateState X realPEParams stA_pre.party stA_pre.me b t with
        | none => rw [hinit] at hm1; cases hm1
        | some xg =>
            rw [hinit] at hm1
            simp only [Option.some.injEq, Prod.mk.injEq] at hm1
            rcases hm1 with ⟨rfl, -⟩
            exact hklr
    have hi₁_keys : ∀ f ∈ (pqInitInputs realPEParams stA_pre b t).files,
        IsKeygenFsKey (Arm64.normalizePath f.1) := by
      intro f hf
      unfold pqInitInputs CryptoVerification.SignalSession.pqInputs at hf
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with (h1 | h2) | rfl
      · exact isKeygenFsKey_encodeDir realPEParams stA_pre f h1
      · exact hbn_kg f h2
      · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
    have hi₂_pub : ∀ p, isPublicPath p = true →
        filesOf (cliKeygenDirInputs dirA (.init (keygenPartyAddress .B) bundleDir)
          ((publicBundleOf b).files bundleDir) t.toList []).files p = filesOf dirA p := by
      intro p hpub
      change filesOf (dirA ++ (publicBundleOf b).files bundleDir ++ [(coinsFile, t.toList)]) p = _
      rw [List.append_assoc]
      refine filesOf_append_nonPub_right
        (fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A n f.1 (hInv.2.2.1 f hf).1)
        (fun f hf => (List.mem_append.mp hf).elim (hbn_kg f) (fun h => by
          rw [List.mem_singleton] at h; subst h; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩))
        (fun f hf => by
          rcases List.mem_append.mp hf with h1 | h2
          · unfold CryptoVerification.SignalSession.PublicBundle.files publicBundleOf at h1
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with (rfl | rfl | rfl | rfl) | hopk
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · cases hb : b.opk with
              | none => simp [hb] at hopk
              | some ik => simp only [hb, Option.map_some, List.mem_singleton] at hopk; subst hopk; dsimp only; decide
          · rw [List.mem_singleton] at h2; subst h2
            unfold isPublicPath; rw [norm_coinsFile]; rfl)
        hpub
    rw [hm1] at hODRE
    obtain ⟨dir', x', g', hs1'', haft, hInv'⟩ := cliKeygenAfter_of_pqStep hn hInv hstep (by omega)
      hi₁_keys hi₂_pub hODRE
    have hxgeq : x' = x ∧ g' = g := by
      rw [hs1'] at hs1''; injection hs1'' with h; exact Prod.mk.inj h.symm
    rcases hxgeq with ⟨rfl, rfl⟩
    rw [haft]
    unfold kgModInit
    rw [hm2]; dsimp only; rw [hs2']
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, p₁', hInv', hlr', hklr', hcore', ?_⟩
    rw [hs1']
    exact ⟨rfl, fun h => by cases h⟩

private theorem cliKeygenSendPure_eq_kgModSend {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} {n : Nat} (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {hdr : SignalPqxdh.HandshakeHdr} {P : Party}
    {s₁ : KeygenCliPartyState} {s₂ : KgModPartyState}
    (hRel : KgPartyRel n hdr P s₁ s₂)
    {m : List (BitVec 8)} (hm : m.length < 10 ^ 6) (rs : BitVec 512) :
    ∃ (s₁' : KeygenCliPartyState) (s₂' : KgModPartyState) (wire : List (BitVec 8)),
      cliKeygenSendPure run₀ s₁ m rs = (s₁', wire) ∧
      kgModSend realPEParams s₂ m rs = (s₂', wire) ∧
      KgPartyRel n hdr P s₁' s₂' := by
  obtain ⟨hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩ := hRel
  have hpq_p : pq₁.party = P := hInv.1.1
  let r64 : List.Vector (BitVec 8) 64 := ⟨coinBytes rs, coinBytes_length rs⟩
  have hdom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
      ((st₀.session = none ∧
          ∃ (b' : PreKeyBundleFields) (t' : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen),
            pqSendInputs realPEParams pq₁ m r64 = pqInitInputs realPEParams st₀ b' t') ∨
        (∃ (m' : List (BitVec 8)) (r' : List.Vector (BitVec 8) 64),
          m'.length < 2 ^ 32 ∧ pqSendInputs realPEParams pq₁ m r64 = pqSendInputs realPEParams st₀ m' r') ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ pqSendInputs realPEParams pq₁ m r64 = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wireWhisper :: c) rc) ∨
        (∃ (m' : CryptoVerification.E2E.PreKeyMessageFields) (rc : BitVec 256),
          m'.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st₀.session = some (x, g) → CryptoVerification.SignalSession.PqSessionMatches x g m') ∧
          pqSendInputs realPEParams pq₁ m r64 = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wirePrekey :: m'.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some CryptoVerification.E2E.wireWhisper ∧
          c.head? ≠ some CryptoVerification.E2E.wirePrekey ∧
          pqSendInputs realPEParams pq₁ m r64 = pqRecvInputs realPEParams st₀ c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ CryptoVerification.SignalSession.PksmRejectedAt st₀ body ∧
          pqSendInputs realPEParams pq₁ m r64 = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wirePrekey :: body) rc)) :=
    ⟨pq₁, hInv.2.1, Or.inr (Or.inl ⟨m, r64, by omega, rfl⟩)⟩
  have hrun_via := keygenRun_via_hDir hDir hInv hdom
    (cmd := .send (keygenPartyAddress P.other)) (extra := []) (coins := coinBytes rs) (stdin := m)
    (by unfold pqSendInputs CryptoVerification.SignalSession.pqInputs; rw [hpq_p]; rfl)
    rfl rfl (fun _ _ h => by cases h) rfl (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (by rw [coinBytes_length]; unfold fileCapBytes; omega)
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_via
  have hspec₁ := (hSpec pq₁ hInv.2.1).2.1 m r64 (by omega)
  have hcap1 : ¬ (m.length > CryptoVerification.SignalSession.stdinCapBytes) := by
    unfold CryptoVerification.SignalSession.stdinCapBytes; omega
  have hcap2 : ¬ (m.length > CryptoVerification.SignalSession.maxPlaintextBytes) := by
    unfold CryptoVerification.SignalSession.maxPlaintextBytes; omega
  rw [ho₁] at hspec₁
  simp only [hcap1, hcap2, ↓reduceIte] at hspec₁
  injection hspec₁ with ho₁_eq
  subst ho₁_eq
  have hrun₂ : run₀ (cliKeygenSendInp s₁ m rs) = some o₂ := by
    unfold cliKeygenSendInp; rw [hp]; exact ho₂
  have hcap_or : (decide (m.length > CryptoVerification.SignalSession.stdinCapBytes) ||
      decide (m.length > CryptoVerification.SignalSession.maxPlaintextBytes)) = false := by
    simp [hcap1, hcap2]
  have hsend_core := pqSendModel_coreEq (W := realPEParams) hcore m (coinBytes rs)
  rcases hsend_core with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨pq₁', pq₂', x, g', wire, hm1, hm2, hs1', hs2', hcore', hx0, hlr'⟩
  · have hnz : ∀ out fs, pqxdhExpectedOutcome realPEParams (pqSendInputs realPEParams pq₁ m r64)
        (pqSendModel realPEParams pq₁ m r64.toList) ≠ .exited 0 out fs := by
      change ∀ out fs, pqxdhExpectedOutcome realPEParams _ (pqSendModel realPEParams pq₁ m (coinBytes rs)) ≠ _
      rw [hm1]; intro out fs h; cases h
    have haft := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE hnz
    refine ⟨s₁, s₂, [], ?_, ?_, hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩
    · unfold cliKeygenSendPure; rw [hrun₂, hp, hpaths, haft]
    · unfold kgModSend; simp only [hcap_or, Bool.false_eq_true, ↓reduceIte, hm2]
  · have hnz : ∀ out fs, pqxdhExpectedOutcome realPEParams (pqSendInputs realPEParams pq₁ m r64)
        (pqSendModel realPEParams pq₁ m r64.toList) ≠ .exited 0 out fs := by
      change ∀ out fs, pqxdhExpectedOutcome realPEParams _ (pqSendModel realPEParams pq₁ m (coinBytes rs)) ≠ _
      rw [hm1]; intro out fs h; cases h
    have haft := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE hnz
    refine ⟨s₁, s₂, [], ?_, ?_, hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩
    · unfold cliKeygenSendPure; rw [hrun₂, hp, hpaths, haft]
    · unfold kgModSend; simp only [hcap_or, Bool.false_eq_true, ↓reduceIte, hm2]
  · have hstep : PqStep X realPEParams pq₁ pq₁' := PqStep.send m r64 pq₁' wire (by omega) hm1
    have hklr' : pq₁'.kyberLastResort.length ≤ 1 := by
      have hsh := (CryptoVerification.SignalSession.pqStep_preserves_shape hstep).2.2.2.2.2.1
      have hlen := congrArg List.length hsh
      simp only [List.length_map] at hlen
      omega
    have hi₁_keys : ∀ f ∈ (pqSendInputs realPEParams pq₁ m r64).files,
        IsKeygenFsKey (Arm64.normalizePath f.1) := by
      intro f hf
      unfold pqSendInputs CryptoVerification.SignalSession.pqInputs at hf
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hf
      rcases hf with h1 | rfl
      · exact isKeygenFsKey_encodeDir realPEParams pq₁ f h1
      · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
    have hi₂_pub : ∀ p, isPublicPath p = true →
        filesOf (cliKeygenDirInputs s₁.dir (.send (keygenPartyAddress P.other)) [] (coinBytes rs) m).files p =
          filesOf s₁.dir p := by
      intro p hpub
      change filesOf (s₁.dir ++ [] ++ [(coinsFile, coinBytes rs)]) p = _
      rw [List.append_nil]
      exact filesOf_append_nonPub_right
        (fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hInv.2.2.1 f hf).1)
        (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩)
        (fun f hf => by rw [List.mem_singleton] at hf; subst hf; unfold isPublicPath; rw [norm_coinsFile]; rfl)
        hpub
    have hm1' : pqSendModel realPEParams pq₁ m r64.toList = some (some (pq₁', wire)) := hm1
    rw [hm1'] at hODRE
    obtain ⟨dir', x', g'', hs1'', haft, hInv'⟩ := cliKeygenAfter_of_pqStep hn hInv hstep (by omega)
      hi₁_keys hi₂_pub hODRE
    have hxgeq : x' = x ∧ g'' = g' := by
      rw [hs1'] at hs1''; injection hs1'' with h; exact Prod.mk.inj h.symm
    rcases hxgeq with ⟨rfl, rfl⟩
    refine ⟨{ bin := { party := s₁.bin.party, bytes := encodeRecordUnderExtras (fun _ => x') g'',
                       epochs := s₁.bin.epochs.send s₁.bin.party }, paths := s₁.paths, dir := dir' },
      { bin := { party := s₂.bin.party, bytes := encodeRecordUnderExtras (fun _ => x') g'',
                 epochs := s₂.bin.epochs.send s₂.bin.party }, pq := pq₂' },
      wire, ?_, ?_, ?_⟩
    · unfold cliKeygenSendPure; rw [hrun₂, hp, hpaths, haft]
    · unfold kgModSend; simp only [hcap_or, Bool.false_eq_true, ↓reduceIte, hm2, hs2']
    · refine ⟨by rw [hbin], hp, hpaths, pq₁', hInv', by omega, hklr', hcore', ?_⟩
      rw [hs1']
      refine ⟨rfl, fun hPB => ?_⟩
      cases hs0 : pq₁.session with
      | none => unfold pqSendModel at hm1; rw [hs0] at hm1; cases hm1
      | some xg0 =>
          rcases xg0 with ⟨x0, g0⟩
          rw [hs0] at hsess_inv
          obtain ⟨_, hB0⟩ := hsess_inv
          obtain ⟨hep0, habk0⟩ := hB0 hPB
          have hxeq : x' = x0 := hx0 x0 g0 hs0
          subst hxeq
          refine ⟨?_, habk0⟩
          unfold CryptoVerification.E2E.EpochGhost.send
          dsimp only
          split_ifs <;> omega

private theorem cliKeygenReceivePure_eq_kgModReceive {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} {n : Nat} (hn : n ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {l : Nat} {regIdA : BitVec 32} {hdr : SignalPqxdh.HandshakeHdr}
    (hkpk1 : hdr.pqspkId = 1)
    {P : Party} {s₁ : KeygenCliPartyState} {s₂ : KgModPartyState}
    (hRel : KgPartyRel n hdr P s₁ s₂)
    (c : List (BitVec 8)) (rc : BitVec 256) :
    (cliKeygenReceivePure run₀ l regIdA hdr s₁ c rc = none ∧
      kgModReceive X realPEParams l regIdA hdr s₂ c rc = none) ∨
    (∃ (s₁' : KeygenCliPartyState) (s₂' : KgModPartyState) (t idx : Nat) (pt : Plain l),
      cliKeygenReceivePure run₀ l regIdA hdr s₁ c rc = some (s₁', t, idx, pt) ∧
      kgModReceive X realPEParams l regIdA hdr s₂ c rc = some (s₂', t, idx, pt) ∧
      KgPartyRel n hdr P s₁' s₂') := by
  obtain ⟨hbin, hp, hpaths, pq₁, hInv, hlr, hklr, hcore, hsess_inv⟩ := hRel
  have hpq_p : pq₁.party = P := hInv.1.1
  have hrun_step :
      (hdom : ∃ st₀ : PqParty, PqxdhPartyInSpecDomain realPEParams st₀ ∧
        ((st₀.session = none ∧
            ∃ (b' : PreKeyBundleFields) (t' : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen),
              pqRecvInputs realPEParams pq₁ c rc = pqInitInputs realPEParams st₀ b' t') ∨
          (∃ (m' : List (BitVec 8)) (r' : List.Vector (BitVec 8) 64),
            m'.length < 2 ^ 32 ∧ pqRecvInputs realPEParams pq₁ c rc = pqSendInputs realPEParams st₀ m' r') ∨
          (∃ (c' : List (BitVec 8)) (rc' : BitVec 256),
            c'.length < 2 ^ 32 ∧ pqRecvInputs realPEParams pq₁ c rc = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wireWhisper :: c') rc') ∨
          (∃ (m' : CryptoVerification.E2E.PreKeyMessageFields) (rc' : BitVec 256),
            m'.inner.length + 2048 < 2 ^ 32 ∧
            (∀ x g, st₀.session = some (x, g) → CryptoVerification.SignalSession.PqSessionMatches x g m') ∧
            pqRecvInputs realPEParams pq₁ c rc = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wirePrekey :: m'.bytes) rc') ∨
          (∃ (c' : List (BitVec 8)) (rc' : BitVec 256),
            c'.length < 2 ^ 32 ∧ c'.head? ≠ some CryptoVerification.E2E.wireWhisper ∧
            c'.head? ≠ some CryptoVerification.E2E.wirePrekey ∧
            pqRecvInputs realPEParams pq₁ c rc = pqRecvInputs realPEParams st₀ c' rc') ∨
          (∃ (body' : List (BitVec 8)) (rc' : BitVec 256),
            body'.length < 2 ^ 32 ∧ CryptoVerification.SignalSession.PksmRejectedAt st₀ body' ∧
            pqRecvInputs realPEParams pq₁ c rc = pqRecvInputs realPEParams st₀ (CryptoVerification.E2E.wirePrekey :: body') rc'))) →
      ∃ o₁ o₂, run₀ (pqRecvInputs realPEParams pq₁ c rc) = some o₁ ∧
        run₀ (cliKeygenRecvInp s₁ c rc) = some o₂ ∧
        OutcomeDirReadEquiv (filesOf (pqRecvInputs realPEParams pq₁ c rc).files)
          (filesOf (cliKeygenRecvInp s₁ c rc).files) o₁ o₂ := by
    intro hdom
    have hvia := keygenRun_via_hDir hDir hInv hdom
      (cmd := .recv (keygenPartyAddress P.other)) (extra := []) (coins := keyToBytes32 rc) (stdin := c)
      (by unfold pqRecvInputs CryptoVerification.SignalSession.pqInputs; rw [hpq_p]; rfl)
      rfl rfl (fun _ _ h => by cases h) rfl (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (by simp [keyToBytes32, fileCapBytes])
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hvia
    exact ⟨o₁, o₂, ho₁, by unfold cliKeygenRecvInp; rw [hp]; exact ho₂, by unfold cliKeygenRecvInp; rw [hp]; exact hODRE⟩
  have hi₁_keys : ∀ f ∈ (pqRecvInputs realPEParams pq₁ c rc).files,
      IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    unfold pqRecvInputs CryptoVerification.SignalSession.pqInputs at hf
    simp only [List.append_nil, List.mem_append, List.mem_singleton] at hf
    rcases hf with h1 | rfl
    · exact isKeygenFsKey_encodeDir realPEParams pq₁ f h1
    · exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩
  have hi₂_pub : ∀ p, isPublicPath p = true →
      filesOf (cliKeygenRecvInp s₁ c rc).files p = filesOf s₁.dir p := by
    intro p hpub
    change filesOf (s₁.dir ++ [] ++ [(coinsFile, keyToBytes32 rc)]) p = _
    rw [List.append_nil]
    exact filesOf_append_nonPub_right
      (fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hInv.2.2.1 f hf).1)
      (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact Or.inl ⟨"coins", norm_coinsFile, by decide⟩)
      (fun f hf => by rw [List.mem_singleton] at hf; subst hf; unfold isPublicPath; rw [norm_coinsFile]; rfl)
      hpub
  have hcall_from_none :
      (run₀ (cliKeygenRecvInp s₁ c rc) |> cliKeygenAfter P (cliKeygenPartyPaths P n)) = none →
      kgModRecv X realPEParams s₂ c rc = none →
      (((cliKeygenRecvPure run₀ s₁ c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) = none ∧
       ((kgModRecv X realPEParams s₂ c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) = none) := by
    intro h1 h2
    refine ⟨?_, by rw [h2]; rfl⟩
    unfold cliKeygenRecvPure
    rw [hp, hpaths, h1]; rfl
  have hcall_whisper :
      ∀ (body : List (BitVec 8)), c = CryptoVerification.E2E.wireWhisper :: body →
      c.length < 2 ^ 32 →
      ((cliKeygenRecvPure run₀ s₁ c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) = none ∧
        ((kgModRecv X realPEParams s₂ c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) = none ∨
      ∃ s₁' s₂' t idx pt,
        ((cliKeygenRecvPure run₀ s₁ c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) = some (s₁', t, idx, pt) ∧
        ((kgModRecv X realPEParams s₂ c rc).map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) = some (s₂', t, idx, pt) ∧
        KgPartyRel n hdr P s₁' s₂' := by
    intro body hcb hclen
    have hblen : body.length < 2 ^ 32 := by rw [hcb] at hclen; simp at hclen; omega
    have hdec_none : bhDecodePreKeyMsgE c = none :=
      bhDecodePreKeyMsgE_head_ne_kg (by rw [hcb]; simp [CryptoVerification.E2E.wireWhisper, CryptoVerification.E2E.wirePrekey])
    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step ⟨pq₁, hInv.2.1,
      Or.inr (Or.inr (Or.inl ⟨body, rc, hblen, by rw [hcb]⟩))⟩
    have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.1 body rc hblen
    rw [← hcb, ho₁] at hspec₁
    by_cases hcap : c.length > CryptoVerification.SignalSession.stdinCapBytes
    · simp only [hcap, ↓reduceIte] at hspec₁
      injection hspec₁ with ho₁_eq; subst ho₁_eq
      have haft := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE (fun _ _ h => by cases h)
      left
      refine hcall_from_none (by rw [ho₂]; exact haft) ?_
      unfold kgModRecv kgModRecvModel; simp [hcap]
    · simp only [hcap, ↓reduceIte] at hspec₁
      injection hspec₁ with ho₁_eq; subst ho₁_eq
      rcases pqRecvWhisperModel_coreEq (W := realPEParams) hcore body rc with
        ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨pq₁', pq₂', x, g', pt, hm1, hm2, hs1', hs2', hcore', hx0, hlr'⟩
      · have haft := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE
          (by rw [hm1]; intro _ _ h; cases h)
        left
        refine hcall_from_none (by rw [ho₂]; exact haft) ?_
        unfold kgModRecv kgModRecvModel
        simp only [hcap, ↓reduceIte, hdec_none]; rw [hcb]; simp [hm2]
      · have haft := cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) hODRE
          (by rw [hm1]; intro _ _ h; cases h)
        left
        refine hcall_from_none (by rw [ho₂]; exact haft) ?_
        unfold kgModRecv kgModRecvModel
        simp only [hcap, ↓reduceIte, hdec_none]; rw [hcb]; simp [hm2]
      · have hstep : PqStep X realPEParams pq₁ pq₁' := PqStep.recvWhisper body rc pq₁' pt hblen hm1
        have hklr' : pq₁'.kyberLastResort.length ≤ 1 := by
          have hsh := (CryptoVerification.SignalSession.pqStep_preserves_shape hstep).2.2.2.2.2.1
          have hlen := congrArg List.length hsh; simp only [List.length_map] at hlen; omega
        rw [hm1] at hODRE
        obtain ⟨dir', x', g'', hs1'', haft, hInv'⟩ := cliKeygenAfter_of_pqStep hn hInv hstep (by omega)
          hi₁_keys hi₂_pub hODRE
        have hxgeq : x' = x ∧ g'' = g' := by rw [hs1'] at hs1''; injection hs1'' with h; exact Prod.mk.inj h.symm
        rcases hxgeq with ⟨rfl, rfl⟩
        right
        have hrec_eq : kgModRecvModel X realPEParams s₂.pq c rc = some (some (pq₂', pt)) := by
          unfold kgModRecvModel
          simp only [hcap, ↓reduceIte, hdec_none]; rw [hcb]; simp [hm2]
        have hrel_post : ∀ ep',
            (P = .B → 0 < ep'.epoch) →
            KgPartyRel n hdr P
              { bin := { party := P, bytes := encodeRecordUnderExtras (fun _ => x') g'', epochs := ep' },
                paths := cliKeygenPartyPaths P n, dir := dir' }
              { bin := { party := s₂.bin.party, bytes := encodeRecordUnderExtras (fun _ => x') g'', epochs := ep' },
                pq := pq₂' } := by
          intro ep' hep'
          refine ⟨by rw [← hbin, hp], rfl, rfl, pq₁', hInv', by omega, hklr', hcore', ?_⟩
          rw [hs1']
          refine ⟨rfl, fun hPB => ?_⟩
          cases hs0 : pq₁.session with
          | none => unfold pqRecvWhisperModel at hm1; rw [hs0] at hm1; cases hm1
          | some xg0 =>
              rcases xg0 with ⟨x0, g0⟩
              rw [hs0] at hsess_inv
              obtain ⟨_, hB0⟩ := hsess_inv
              exact ⟨hep' hPB, (hx0 x0 g0 hs0) ▸ (hB0 hPB).2⟩
        have hep_pos : P = .B → 0 < s₁.bin.epochs.epoch := fun hPB => by
          cases hs0 : pq₁.session with
          | none => unfold pqRecvWhisperModel at hm1; rw [hs0] at hm1; cases hm1
          | some xg0 => rw [hs0] at hsess_inv; exact (hsess_inv.2 hPB).1
        unfold cliKeygenRecvPure kgModRecv
        rw [hp, hpaths, ho₂, haft, hrec_eq]; dsimp only; rw [hs2', hbin]
        cases hmsg : (CryptoVerification.E2E.bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
        | none =>
            exact ⟨_, _, _, _, _, rfl, rfl, hrel_post s₂.bin.epochs (fun hPB => by rw [← hbin]; exact hep_pos hPB)⟩
        | some res =>
            cases res with
            | error _ =>
                exact ⟨_, _, _, _, _, rfl, rfl, hrel_post s₂.bin.epochs (fun hPB => by rw [← hbin]; exact hep_pos hPB)⟩
            | ok msg =>
                refine ⟨_, _, _, _, _, rfl, rfl, hrel_post (s₂.bin.epochs.recv msg.senderRatchetKey).2 fun hPB => ?_⟩
                have hep0 : 0 < s₂.bin.epochs.epoch := by rw [← hbin]; exact hep_pos hPB
                unfold CryptoVerification.E2E.EpochGhost.recv
                cases s₂.bin.epochs.chains.find? (·.1 == msg.senderRatchetKey) <;> dsimp only <;> omega
  unfold cliKeygenReceivePure kgModReceive
  by_cases hlen : (!cliKeygenLenOk c) = true
  · simp only [hlen, ↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
  · have hlen_ok : cliKeygenLenOk c = true := by cases h : cliKeygenLenOk c <;> simp_all
    have hclen_lt : c.length < 2 ^ 32 := by
      unfold cliKeygenLenOk CryptoVerification.E2E.shortCiphertext at hlen_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen_ok
      exact hlen_ok.1
    simp only [Bool.not_eq_true] at hlen
    rw [hlen]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hp2 : s₂.bin.party = P := by rw [← hbin]; exact hp
    rw [hp, hp2]
    cases P with
    | A =>
        by_cases hpk : (c.head? == some msgTypePreKey) = true
        · simp only [hpk, ↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
        · simp only [Bool.not_eq_true] at hpk
          rw [hpk]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hne_pk : c.head? ≠ some CryptoVerification.E2E.wirePrekey := fun h => by
            have : (c.head? == some msgTypePreKey) = true := beq_iff_eq.mpr h
            rw [this] at hpk; cases hpk
          cases hc : c with
          | nil =>
              have hdec_none : bhDecodePreKeyMsgE [] = none := rfl
              obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step ⟨pq₁, hInv.2.1,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨[], rc, by decide, by decide, by decide, by rw [hc]⟩))))⟩
              have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.2.1 [] rc (by decide) (by decide) (by decide)
              rw [← hc, ho₁] at hspec₁
              have hnz : ∀ out fs, o₁ ≠ .exited 0 out fs := by
                split_ifs at hspec₁ <;> (injection hspec₁ with h; subst h; intro _ _ hc0; cases hc0)
              have haft := cliKeygenAfter_of_nonZero_outcome (P := .A) (n := n) hODRE hnz
              have hkg_none : kgModRecv X realPEParams s₂ [] rc = none := by
                unfold kgModRecv kgModRecvModel; split_ifs <;> simp [hdec_none]
              rw [← hc]
              exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft) (by rw [hc]; exact hkg_none))
          | cons b0 body =>
              by_cases hw : (b0 == CryptoVerification.E2E.wireWhisper) = true
              · have hb0 : b0 = CryptoVerification.E2E.wireWhisper := eq_of_beq hw
                subst hb0
                rw [← hc]
                exact hcall_whisper body hc hclen_lt
              · simp only [Bool.not_eq_true] at hw
                have hne_w : c.head? ≠ some CryptoVerification.E2E.wireWhisper := by
                  rw [hc]; intro h; injection h with h0; rw [h0] at hw; cases hw
                have hdec_none : bhDecodePreKeyMsgE c = none := bhDecodePreKeyMsgE_head_ne_kg hne_pk
                obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step ⟨pq₁, hInv.2.1,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rc, hclen_lt, hne_w, hne_pk, rfl⟩))))⟩
                have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.2.1 c rc hclen_lt hne_w hne_pk
                rw [ho₁] at hspec₁
                have hnz : ∀ out fs, o₁ ≠ .exited 0 out fs := by
                  split_ifs at hspec₁ <;> (injection hspec₁ with h; subst h; intro _ _ hc0; cases hc0)
                have haft := cliKeygenAfter_of_nonZero_outcome (P := .A) (n := n) hODRE hnz
                have hkg_none : kgModRecv X realPEParams s₂ c rc = none := by
                  unfold kgModRecv kgModRecvModel
                  split_ifs
                  · rfl
                  · rw [hdec_none, hc]; simp [hw]
                rw [← hc]
                exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft) hkg_none)
    | B =>
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
            have hbe_eq : s₁.bin.bytes.isEmpty = s₂.bin.bytes.isEmpty := by rw [hbin]
            have hep_eq : s₁.bin.epochs.epoch = s₂.bin.epochs.epoch := by rw [hbin]
            rw [hbe_eq, hep_eq]
            by_cases hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob (!s₂.bin.bytes.isEmpty) hdr c = true
            · simp only [hmal, ↓reduceIte]
              have hpre : (!s₂.bin.bytes.isEmpty) = false → pq₁.session = none := by
                intro he
                cases hs0 : pq₁.session with
                | none => rfl
                | some xg0 =>
                    rcases xg0 with ⟨x0, g0⟩
                    rw [hs0] at hsess_inv
                    rw [← hbin, hsess_inv.1, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at he
                    cases he
              have hpost : (!s₂.bin.bytes.isEmpty) = true → ∀ x g, pq₁.session = some (x, g) →
                  x.aliceBaseKey = djbKey (u8Vec 32 hdr.ekAPk) ∧ g.session.sessionVersion = 4#32 := by
                intro _ x g hs0
                rw [hs0] at hsess_inv
                obtain ⟨⟨g₀, hR, _, hgs⟩, _, _⟩ := hInv.2.1.1 x g hs0
                exact ⟨(hsess_inv.2 rfl).2,
                  by rw [← hgs, (CryptoVerification.LibsignalCli.Entry.reachPq_invCli hR).sessionVersion_eq]; rfl⟩
              obtain ⟨body, hc_eq, hrej⟩ :=
                CryptoVerification.E2E.pksmRejectedAt_of_bhMalformedPreKeyForBob (st := pq₁) hmal hpre hpost
              have hblen : body.length < 2 ^ 32 := by rw [hc_eq] at hclen_lt; simp at hclen_lt; omega
              obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step ⟨pq₁, hInv.2.1,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨body, rc, hblen, hrej, by rw [hc_eq]⟩))))⟩
              have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.2.2 body rc hblen hrej
              rw [← hc_eq, ho₁] at hspec₁
              have hnz : ∀ out fs, o₁ ≠ .exited 0 out fs := by
                split_ifs at hspec₁ <;> (injection hspec₁ with h; subst h; intro _ _ hc0; cases hc0)
              have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE hnz
              have hkg_none : kgModRecv X realPEParams s₂ c rc = none := by
                unfold kgModRecv kgModRecvModel
                split_ifs
                · rfl
                · rw [hdec, hc_eq]; simp [CryptoVerification.E2E.wirePrekey, CryptoVerification.E2E.wireWhisper]
              exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft) hkg_none)
            simp only [Bool.not_eq_true] at hmal
            rw [hmal]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hempty : (s₂.bin.bytes.isEmpty || s₂.bin.epochs.epoch == 0) = true
            · simp only [hempty, ↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
            · simp only [Bool.not_eq_true] at hempty
              rw [hempty]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hw : (c.head? == some msgTypeWhisper) = true
              · simp only [hw, ↓reduceIte]
                cases hc : c with
                | nil => rw [hc] at hw; cases hw
                | cons b0 body =>
                    rw [hc] at hw
                    have hb0 : b0 = CryptoVerification.E2E.wireWhisper := by
                      have h := eq_of_beq hw; injection h
                    subst hb0
                    rw [← hc]
                    exact hcall_whisper body hc hclen_lt
              · simp only [Bool.not_eq_true] at hw
                rw [hw]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl ⟨trivial, trivial⟩
        | some m =>
            have hinner_lt : m.inner.length + 2048 < 2 ^ 32 := by
              unfold cliKeygenLenOk at hlen_ok
              rw [hdec] at hlen_ok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen_ok
              exact hlen_ok.2
            have hc_eq : c = CryptoVerification.E2E.wirePrekey :: m.bytes :=
              (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1
            have hbi_eq : (s₁.bin.bytes.isEmpty || s₁.bin.epochs.epoch == 0) =
                (s₂.bin.bytes.isEmpty || s₂.bin.epochs.epoch == 0) := by rw [hbin]
            rw [hbi_eq]
            by_cases hempty : (s₂.bin.bytes.isEmpty || s₂.bin.epochs.epoch == 0) = true
            · simp only [hempty, ↓reduceIte]
              by_cases hexp : (c == msgTypePreKey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes) = true
              · simp only [hexp, ↓reduceIte]
                have hs_none : pq₁.session = none := by
                  cases hs0 : pq₁.session with
                  | none => rfl
                  | some xg0 =>
                      rcases xg0 with ⟨x0, g0⟩
                      rw [hs0] at hsess_inv
                      obtain ⟨hbytes0, hB0⟩ := hsess_inv
                      obtain ⟨hep0, _⟩ := hB0 rfl
                      rw [← hbin, hbytes0, CryptoVerification.SignalSession.encodeRecordX_isEmpty_eq_false] at hempty
                      simp only [Bool.false_or, beq_iff_eq] at hempty
                      omega
                have hm_eq : m = bhExpectedPreKeyMsg regIdA hdr m.inner := by
                  have hc2 : c = CryptoVerification.E2E.wirePrekey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes :=
                    eq_of_beq hexp
                  have h1 := hdec
                  rw [hc2, bhDecodePreKeyMsgE_wirePrekey_kg] at h1
                  exact (Option.some.inj h1).symm
                have hkpk_m : m.kpkId = 1#32 := by
                  rw [hm_eq]; unfold bhExpectedPreKeyMsg; rw [hkpk1]; rfl
                have hopk_m : m.opkId = hdr.opkId?.map UInt32.toBitVec := by
                  rw [hm_eq]; unfold bhExpectedPreKeyMsg
                  cases hdr.opkId? with
                  | none => rfl
                  | some v =>
                      dsimp only [Option.map_some]
                      congr 1
                      apply BitVec.eq_of_toNat_eq
                      simp
                have hbase_m : m.baseKey = u8Vec 32 hdr.ekAPk := by
                  rw [hm_eq]; rfl
                have hmatch_none : ∀ x g, pq₁.session = some (x, g) →
                    CryptoVerification.SignalSession.PqSessionMatches x g m :=
                  fun _ _ h => by rw [hs_none] at h; cases h
                obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step ⟨pq₁, hInv.2.1,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hinner_lt, hmatch_none, by rw [hc_eq]⟩)))⟩
                have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.1 m rc hinner_lt hmatch_none
                rw [← hc_eq, ho₁] at hspec₁
                by_cases hcap : c.length > CryptoVerification.SignalSession.stdinCapBytes
                · simp only [hcap, ↓reduceIte] at hspec₁
                  injection hspec₁ with ho₁_eq; subst ho₁_eq
                  have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE (fun _ _ h => by cases h)
                  exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft)
                    (by unfold kgModRecv kgModRecvModel; simp [hcap]))
                · simp only [hcap, ↓reduceIte] at hspec₁
                  injection hspec₁ with ho₁_eq; subst ho₁_eq
                  rcases pqRecvPrekeyModel_coreEq_none (X := X) (W := realPEParams) hcore
                      hpq_p hs_none hklr m hkpk_m hopk_m rc with
                    ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨pq₁', pq₂', x', g', pt, hm1, hm2, hs1', hs2', hcore', habk', htry_ok, hlr_add⟩
                  · have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE
                      (by rw [hm1]; intro _ _ h; cases h)
                    exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft)
                      (by unfold kgModRecv kgModRecvModel; simp only [hcap, ↓reduceIte, hdec, hm2]))
                  · have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE
                      (by rw [hm1]; intro _ _ h; cases h)
                    exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft)
                      (by unfold kgModRecv kgModRecvModel; simp only [hcap, ↓reduceIte, hdec, hm2]))
                  · have hstep : PqStep X realPEParams pq₁ pq₁' :=
                      PqStep.recvPrekey m rc pq₁' pt hinner_lt hmatch_none hm1
                    rw [hs_none] at hsess_inv
                    obtain ⟨_, _, hep0_eq, hlr0⟩ := hsess_inv
                    have hlr' : CryptoVerification.SignalSession.lastResortUses pq₁' ≤ 1 := by omega
                    have hklr' : pq₁'.kyberLastResort.length ≤ 1 := by
                      have hsh := (CryptoVerification.SignalSession.pqStep_preserves_shape hstep).2.2.2.2.2.1
                      have hlen := congrArg List.length hsh; simp only [List.length_map] at hlen; omega
                    rw [hm1] at hODRE
                    obtain ⟨dir', x'', g'', hs1'', haft, hInv'⟩ := cliKeygenAfter_of_pqStep hn hInv hstep (by omega)
                      hi₁_keys hi₂_pub hODRE
                    have hxgeq : x'' = x' ∧ g'' = g' := by
                      rw [hs1'] at hs1''; injection hs1'' with h; exact Prod.mk.inj h.symm
                    rcases hxgeq with ⟨rfl, rfl⟩
                    have hrec_eq : kgModRecvModel X realPEParams s₂.pq c rc = some (some (pq₂', pt)) := by
                      unfold kgModRecvModel; simp only [hcap, ↓reduceIte, hdec, hm2]
                    have hinner_eq : CryptoVerification.E2E.bhWireInnerBytes c = some m.inner := by
                      unfold CryptoVerification.E2E.bhWireInnerBytes; rw [hdec]
                    cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
                    | error _ => rw [htry] at htry_ok; cases htry_ok
                    | ok msg =>
                        have hep_new : (s₂.bin.epochs.recv msg.senderRatchetKey).2.epoch = 1 := by
                          rw [← hbin, hep0_eq]
                          unfold CryptoVerification.E2E.EpochGhost.recv
                          rfl
                        unfold cliKeygenRecvPure kgModRecv
                        rw [hp, hpaths, ho₂, haft, hrec_eq]; dsimp only; rw [hs2', hbin, hinner_eq]
                        simp only [Option.map_some, htry]
                        refine Or.inr ⟨_, _, _, _, _, rfl, rfl, ?_⟩
                        refine ⟨by rw [hp2], rfl, rfl, pq₁', hInv', hlr', hklr', hcore', ?_⟩
                        rw [hs1']
                        exact ⟨rfl, fun _ => ⟨by rw [hep_new]; omega, by rw [habk', hbase_m]⟩⟩
              · simp only [Bool.not_eq_true] at hexp
                rw [hexp]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl ⟨trivial, trivial⟩
            · simp only [Bool.not_eq_true] at hempty
              rw [hempty]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hhdr : (bhHdrOfPreKeyMsg m == hdr) = true
              · simp only [hhdr, ↓reduceIte]
                cases hs0 : pq₁.session with
                | none =>
                    rw [hs0] at hsess_inv
                    obtain ⟨_, hbytes0, _, _⟩ := hsess_inv
                    rw [← hbin, hbytes0] at hempty
                    simp at hempty
                | some xg0 =>
                    rcases xg0 with ⟨x0, g0⟩
                    rw [hs0] at hsess_inv
                    obtain ⟨hbytes0, hB0⟩ := hsess_inv
                    obtain ⟨hep0, habk0⟩ := hB0 rfl
                    have hbk_m : m.baseKey = u8Vec 32 hdr.ekAPk := by
                      have heq : bhHdrOfPreKeyMsg m = hdr := eq_of_beq hhdr
                      have h1 := congrArg SignalPqxdh.HandshakeHdr.ekAPk heq
                      dsimp only [bhHdrOfPreKeyMsg] at h1
                      rw [← h1, u8Vec_vecU8]
                    have hmatch : ∀ x g, pq₁.session = some (x, g) →
                        CryptoVerification.SignalSession.PqSessionMatches x g m := by
                      intro x g hsg
                      rw [hs0] at hsg; injection hsg with h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                      obtain ⟨⟨g_r, hR, _, hgs⟩, _, _⟩ := hInv.2.1.1 x0 g0 hs0
                      exact ⟨by rw [habk0, hbk_m],
                        by rw [← hgs, (CryptoVerification.LibsignalCli.Entry.reachPq_invCli hR).sessionVersion_eq]⟩
                    obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := hrun_step ⟨pq₁, hInv.2.1,
                      Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hinner_lt, hmatch, by rw [hc_eq]⟩)))⟩
                    have hspec₁ := (hSpec pq₁ hInv.2.1).2.2.2.1 m rc hinner_lt hmatch
                    rw [← hc_eq, ho₁] at hspec₁
                    by_cases hcap : c.length > CryptoVerification.SignalSession.stdinCapBytes
                    · simp only [hcap, ↓reduceIte] at hspec₁
                      injection hspec₁ with ho₁_eq; subst ho₁_eq
                      have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE (fun _ _ h => by cases h)
                      exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft)
                        (by unfold kgModRecv kgModRecvModel; simp [hcap]))
                    · simp only [hcap, ↓reduceIte] at hspec₁
                      injection hspec₁ with ho₁_eq; subst ho₁_eq
                      rcases pqRecvPrekeyModel_coreEq_some (X := X) (W := realPEParams) hcore hs0 m rc with
                        ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨pq₁', pq₂', g', pt, hm1, hm2, hs1', hs2', hcore', hlr'⟩
                      · have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE
                          (by rw [hm1]; intro _ _ h; cases h)
                        exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft)
                          (by unfold kgModRecv kgModRecvModel; simp only [hcap, ↓reduceIte, hdec, hm2]))
                      · have haft := cliKeygenAfter_of_nonZero_outcome (P := .B) (n := n) hODRE
                          (by rw [hm1]; intro _ _ h; cases h)
                        exact Or.inl (hcall_from_none (by rw [ho₂]; exact haft)
                          (by unfold kgModRecv kgModRecvModel; simp only [hcap, ↓reduceIte, hdec, hm2]))
                      · have hstep : PqStep X realPEParams pq₁ pq₁' :=
                          PqStep.recvPrekey m rc pq₁' pt hinner_lt hmatch hm1
                        have hklr' : pq₁'.kyberLastResort.length ≤ 1 := by
                          have hsh := (CryptoVerification.SignalSession.pqStep_preserves_shape hstep).2.2.2.2.2.1
                          have hlen := congrArg List.length hsh; simp only [List.length_map] at hlen; omega
                        rw [hm1] at hODRE
                        obtain ⟨dir', x', g'', hs1'', haft, hInv'⟩ := cliKeygenAfter_of_pqStep hn hInv hstep (by omega)
                          hi₁_keys hi₂_pub hODRE
                        have hxgeq : x' = x0 ∧ g'' = g' := by
                          rw [hs1'] at hs1''; injection hs1'' with h; exact Prod.mk.inj h.symm
                        rcases hxgeq with ⟨rfl, rfl⟩
                        right
                        have hrec_eq : kgModRecvModel X realPEParams s₂.pq c rc = some (some (pq₂', pt)) := by
                          unfold kgModRecvModel; simp only [hcap, ↓reduceIte, hdec, hm2]
                        have hrel_post : ∀ ep', 0 < ep'.epoch →
                            KgPartyRel n hdr .B
                              { bin := { party := .B, bytes := encodeRecordUnderExtras (fun _ => x') g'', epochs := ep' },
                                paths := cliKeygenPartyPaths .B n, dir := dir' }
                              { bin := { party := s₂.bin.party, bytes := encodeRecordUnderExtras (fun _ => x') g'', epochs := ep' },
                                pq := pq₂' } := by
                          intro ep' hep'
                          refine ⟨by rw [hp2], rfl, rfl, pq₁', hInv', by omega, hklr', hcore', ?_⟩
                          rw [hs1']; exact ⟨rfl, fun _ => ⟨hep', habk0⟩⟩
                        unfold cliKeygenRecvPure kgModRecv
                        rw [hp, hpaths, ho₂, haft, hrec_eq]; dsimp only; rw [hs2', hbin]
                        cases hmsg : (CryptoVerification.E2E.bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
                        | none =>
                            refine ⟨_, _, _, _, _, rfl, rfl, hrel_post s₂.bin.epochs (by rw [← hbin]; exact hep0)⟩
                        | some res =>
                            cases res with
                            | error _ =>
                                refine ⟨_, _, _, _, _, rfl, rfl, hrel_post s₂.bin.epochs (by rw [← hbin]; exact hep0)⟩
                            | ok msg =>
                                refine ⟨_, _, _, _, _, rfl, rfl, hrel_post (s₂.bin.epochs.recv msg.senderRatchetKey).2 ?_⟩
                                have hep2 : 0 < s₂.bin.epochs.epoch := by rw [← hbin]; exact hep0
                                unfold CryptoVerification.E2E.EpochGhost.recv
                                cases s₂.bin.epochs.chains.find? (·.1 == msg.senderRatchetKey) <;> dsimp only <;> omega
              · simp only [Bool.not_eq_true] at hhdr
                rw [hhdr]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl ⟨trivial, trivial⟩

/-! ### `GameState` relation and `cliOracleImplRM` step bridge for Hop A1 -/

private def KgGameStateRel {ℓ : ℕ} (n : Nat) (hdr : SignalPqxdh.HandshakeHdr)
    (gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes)
    (gs₂ : GameState KgModPartyState (Plain ℓ) Bytes) : Prop :=
  cliKeygenMapGameState KeygenCliPartyState.bin gs₁ =
    cliKeygenMapGameState KgModPartyState.bin gs₂ ∧
  ∀ P : Party, KgPartyRel n hdr P (gs₁.st P) (gs₂.st P)

private theorem kgGameStateRel_fields {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) :
    gs₁.epoch = gs₂.epoch ∧ gs₁.idx = gs₂.idx ∧ gs₁.tL = gs₂.tL ∧ gs₁.trans = gs₂.trans ∧
    gs₁.chall = gs₂.chall ∧ gs₁.comp = gs₂.comp ∧ gs₁.maxAcc = gs₂.maxAcc ∧
    gs₁.b = gs₂.b ∧ gs₁.win = gs₂.win ∧ gs₁.leaks = gs₂.leaks := by
  have hm := h.1
  unfold cliKeygenMapGameState at hm
  cases gs₁; cases gs₂
  simp only [GameState.mk.injEq] at hm
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := hm
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private theorem kgGameStateRel_toBin_const {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) :
    cliKeygenMapGameState (fun _ => (⟨.A, [], ⟨0, []⟩⟩ : BinState)) gs₁ =
      cliKeygenMapGameState (fun _ => (⟨.A, [], ⟨0, []⟩⟩ : BinState)) gs₂ := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields h
  unfold cliKeygenMapGameState
  cases gs₁; cases gs₂
  simp_all

private theorem kgGameStateRel_epMgmt {ℓ : ℕ} {n Δ qep : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (P : Party) (bad : Bool) :
    (gs₁.epMgmt Δ qep P bad = none ∧ gs₂.epMgmt Δ qep P bad = none) ∨
    (∃ gs₁' gs₂', gs₁.epMgmt Δ qep P bad = some gs₁' ∧ gs₂.epMgmt Δ qep P bad = some gs₂' ∧
      KgGameStateRel n hdr gs₁' gs₂') := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields h
  have hsafe : gs₁.safeCh Δ P = gs₂.safeCh Δ P := by
    unfold CryptoGames.SM.GameState.safeCh; simp [h2, h4]
  unfold CryptoGames.SM.GameState.epMgmt
  rw [h2, hsafe]
  split_ifs with h1 h2' h3' h4'
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨_, _, rfl, rfl, ?_, h.2⟩
    unfold cliKeygenMapGameState CryptoGames.SM.GameState.leak
    have hst : (fun Q => (gs₁.st Q).bin) = (fun Q => (gs₂.st Q).bin) := funext fun Q => (h.2 Q).1
    simp [hst, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · refine Or.inr ⟨_, _, rfl, rfl, ?_, h.2⟩
    unfold cliKeygenMapGameState
    have hst : (fun Q => (gs₁.st Q).bin) = (fun Q => (gs₂.st Q).bin) := funext fun Q => (h.2 Q).1
    simp [hst, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨gs₁, gs₂, rfl, rfl, h⟩

private theorem kgGameStateRel_record {ℓ : ℕ} {n Δ : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (P : Party)
    {s₁' : KeygenCliPartyState} {s₂' : KgModPartyState} (hs : KgPartyRel n hdr P s₁' s₂')
    (r : CryptoGames.SM.Record (Plain ℓ) Bytes) (isChall : Bool) :
    KgGameStateRel n hdr (gs₁.record Δ P s₁' r isChall) (gs₂.record Δ P s₂' r isChall) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields h
  have hsafe : gs₁.safeCh Δ P = gs₂.safeCh Δ P := by
    unfold CryptoGames.SM.GameState.safeCh; simp [h2, h4]
  refine ⟨?_, fun Q => ?_⟩
  · unfold cliKeygenMapGameState CryptoGames.SM.GameState.record
    have hst : (fun Q => (Function.update gs₁.st P s₁' Q).bin) =
        (fun Q => (Function.update gs₂.st P s₂' Q).bin) := by
      funext Q; by_cases hQP : Q = P
      · subst hQP; simp [hs.1]
      · simp [hQP, (h.2 Q).1]
    simp [hst, hsafe, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · unfold CryptoGames.SM.GameState.record
    dsimp only
    by_cases hQP : Q = P
    · subst hQP; simp [hs]
    · simp [hQP, h.2 Q]

private theorem kgGameStateRel_accept {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (P : Party)
    {s₁' : KeygenCliPartyState} {s₂' : KgModPartyState} (hs : KgPartyRel n hdr P s₁' s₂')
    (pos : CryptoGames.SM.Pos) :
    KgGameStateRel n hdr (gs₁.accept P s₁' pos) (gs₂.accept P s₂' pos) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields h
  refine ⟨?_, fun Q => ?_⟩
  · unfold cliKeygenMapGameState CryptoGames.SM.GameState.accept CryptoGames.SM.GameState.delete
    have hst : (fun Q => (Function.update gs₁.st P s₁' Q).bin) =
        (fun Q => (Function.update gs₂.st P s₂' Q).bin) := by
      funext Q; by_cases hQP : Q = P
      · subst hQP; simp [hs.1]
      · simp [hQP, (h.2 Q).1]
    simp [hst, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · unfold CryptoGames.SM.GameState.accept CryptoGames.SM.GameState.delete
    dsimp only
    by_cases hQP : Q = P
    · subst hQP; simp [hs]
    · simp [hQP, h.2 Q]

private theorem kgGameStateRel_win {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) :
    KgGameStateRel n hdr { gs₁ with win := true } { gs₂ with win := true } := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, _, h11⟩ := kgGameStateRel_fields h
  refine ⟨?_, h.2⟩
  unfold cliKeygenMapGameState
  have hst : (fun Q => (gs₁.st Q).bin) = (fun Q => (gs₂.st Q).bin) := funext fun Q => (h.2 Q).1
  simp [hst, h2, h3, h4, h5, h6, h7, h8, h9, h11]

private theorem kgGameStateRel_withTrans {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (tr : List (CryptoGames.SM.Record (Plain ℓ) Bytes)) :
    KgGameStateRel n hdr { gs₁ with trans := tr } { gs₂ with trans := tr } := by
  obtain ⟨h2, h3, h4, _, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields h
  refine ⟨?_, h.2⟩
  unfold cliKeygenMapGameState
  have hst : (fun Q => (gs₁.st Q).bin) = (fun Q => (gs₂.st Q).bin) := funext fun Q => (h.2 Q).1
  simp [hst, h2, h3, h4, h6, h7, h8, h9, h10, h11]

private theorem kgGameStateRel_afterCorr {ℓ : ℕ} {n : Nat} {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (P : Party) :
    KgGameStateRel n hdr (gs₁.afterCorr P) (gs₂.afterCorr P) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields h
  refine ⟨?_, h.2⟩
  unfold cliKeygenMapGameState CryptoGames.SM.GameState.afterCorr CryptoGames.SM.GameState.leak
  have hst : (fun Q => (gs₁.st Q).bin) = (fun Q => (gs₂.st Q).bin) := funext fun Q => (h.2 Q).1
  simp [hst, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem kgGameStateRel_bhAlignTransForBob {ℓ : ℕ} {n : Nat}
    {hdr : SignalPqxdh.HandshakeHdr}
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (h : KgGameStateRel n hdr gs₁ gs₂) (bobAcc : Bool) (regIdA : BitVec 32) (c : Bytes) :
    KgGameStateRel n hdr
      (bhAlignTransForBob bobAcc regIdA hdr c gs₁)
      (bhAlignTransForBob bobAcc regIdA hdr c gs₂) := by
  obtain ⟨_, _, _, h5, _, _, _, _, _, _⟩ := kgGameStateRel_fields h
  unfold bhAlignTransForBob
  rw [h5]
  split_ifs
  · exact h
  · cases bhPartneredInnerBytes true regIdA hdr c with
    | none => exact h
    | some inner => exact kgGameStateRel_withTrans h _

theorem stateT_run_lift_bind_kg {m : Type → Type} [Monad m] [LawfulMonad m]
    {σ α β : Type} (x : m α) (f : α → StateT σ m β) (s : σ) :
    ((StateT.lift x >>= f).run s) = x >>= fun a => (f a).run s := by
  simp [StateT.run_bind, StateT.run_lift]

theorem kgWriterT_run_liftM {α : Type} (p : ProbComp α) :
    (liftM p : CoinLogM α).run = (fun a => (a, [])) <$> p := rfl

theorem kgWriterT_run_liftM_bind {α β : Type} (p : ProbComp α) (f : α → CoinLogM β) :
    ((liftM p : CoinLogM α) >>= f).run = p >>= fun a => (f a).run := by
  rw [kgWriterT_run_bind, kgWriterT_run_liftM, bind_map_left]
  simp only [List.nil_append, id_map']

theorem kgWriterT_run_tell_bind {α : Type} (w : List (BitVec 512)) (f : PUnit → CoinLogM α) :
    ((MonadWriter.tell w : CoinLogM PUnit) >>= f).run =
      (fun (a, w') => (a, w ++ w')) <$> (f ()).run := by
  rw [kgWriterT_run_bind]
  change (pure ((), w) : ProbComp _) >>= _ = _
  rw [pure_bind]

private theorem cliOracleImplRM_hopA1_step {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives} {n ℓ qep : Nat} {Pt : Type}
    (hn : n ≤ 100) (hℓ : ℓ < 10 ^ 6)
    (hSpec : CliSpecPqxdh run₀ X realPEParams) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {regIdA : BitVec 32} {hdr : SignalPqxdh.HandshakeHdr} (hkpk1 : hdr.pqspkId = 1)
    {gs₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes}
    {gs₂ : GameState KgModPartyState (Plain ℓ) Bytes}
    (hRel : KgGameStateRel n hdr gs₁ gs₂)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    {β : Type}
    (cont₁ : ((cliGameSmSpec ℓ (BitVec 512)).Range q × GameState KeygenCliPartyState (Plain ℓ) Bytes) ×
      List (BitVec 512) → ProbComp β)
    (cont₂ : ((cliGameSmSpec ℓ (BitVec 512)).Range q × GameState KgModPartyState (Plain ℓ) Bytes) ×
      List (BitVec 512) → ProbComp β)
    (hcont : ∀ r gs₁' gs₂' w, KgGameStateRel n hdr gs₁' gs₂' →
      cont₁ ((r, gs₁'), w) =ᵈ cont₂ ((r, gs₂'), w)) :
    let sc₁ := smSchemeCoinLogged (cliKeygenSchemePure run₀ ℓ regIdA hdr (gs₁.st .A) (gs₁.st .B))
    let sc₂ := smSchemeCoinLogged (kgModScheme X realPEParams ℓ regIdA hdr (gs₂.st .A) (gs₂.st .B))
    let cfg₁ := cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT
    let cfg₂ := kgModConfigSpkS (Msg := Plain ℓ) decT encT
    (((cliOracleImplRM KeygenCliPartyState.bin sc₁ (2 + 1) qep cfg₁ q).run gs₁).run >>= cont₁) =ᵈ
      (((cliOracleImplRM KgModPartyState.bin sc₂ (2 + 1) qep cfg₂ q).run gs₂).run >>= cont₂) := by
  intro sc₁ sc₂ cfg₁ cfg₂
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kgGameStateRel_fields hRel
  have htb := kgGameStateRel_toBin_const hRel
  rcases q with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · -- transmit
    change (((transmitRM sc₁ (2 + 1) qep cfg₁ (P, m, r)).run gs₁).run >>= cont₁) =ᵈ
      (((transmitRM sc₂ (2 + 1) qep cfg₂ (P, m, r)).run gs₂).run >>= cont₂)
    unfold transmitRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, htb, h10]
    split_ifs
    · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none gs₁ gs₂ [] hRel
    · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none gs₁ gs₂ [] hRel
    · rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc,
        stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc]
      refine EvalDistEq.bind_right _ fun ⟨coins, bad⟩ => ?_
      rcases kgGameStateRel_epMgmt (Δ := 2 + 1) (qep := qep) hRel P bad with
        ⟨hnone₁, hnone₂⟩ | ⟨s₁, s₂, hs₁, hs₂, hRel1⟩
      · rw [hnone₁, hnone₂]
        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont none gs₁ gs₂ [] hRel
      · rw [hs₁, hs₂]
        obtain ⟨h2', h3', _, _, _, _, _, _, _, _⟩ := kgGameStateRel_fields hRel1
        have hmlen : m.toList.length < 10 ^ 6 := by rw [m.toList_length]; exact hℓ
        obtain ⟨st₁', st₂', wire, hsend₁, hsend₂, hRelP⟩ :=
          cliKeygenSendPure_eq_kgModSend (X := X) hn hSpec hDir (hRel1.2 P) hmlen coins
        rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
        simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, hsend₁, hsend₂,
          bind_assoc, kgWriterT_run_tell_bind, StateT.run_bind, StateT.run_set, StateT.run_pure,
          kgWriterT_run_pure, pure_bind, map_pure, List.append_nil, h2', h3']
        exact hcont (some wire) _ _ [coins] (kgGameStateRel_record hRel1 P hRelP _ false)
  · -- chall
    change (((challRM sc₁ (2 + 1) qep cfg₁ (P, m₀, m₁, r)).run gs₁).run >>= cont₁) =ᵈ
      (((challRM sc₂ (2 + 1) qep cfg₂ (P, m₀, m₁, r)).run gs₂).run >>= cont₂)
    unfold challRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, htb, h10]
    cases hguard1 : (!(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK
        (cliKeygenMapGameState (fun _ => { party := .A, bytes := [], epochs := { epoch := 0, chains := [] } }) gs₂) P) with
    | true =>
        simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont none gs₁ gs₂ [] hRel
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hwin : gs₂.win with
        | true =>
            simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont none gs₁ gs₂ [] hRel
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc,
              stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc]
            refine EvalDistEq.bind_right _ fun ⟨coins, bad⟩ => ?_
            rcases kgGameStateRel_epMgmt (Δ := 2 + 1) (qep := qep) hRel P bad with
              ⟨hnone₁, hnone₂⟩ | ⟨s₁, s₂, hs₁, hs₂, hRel1⟩
            · rw [hnone₁, hnone₂]
              simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont none gs₁ gs₂ [] hRel
            · rw [hs₁, hs₂]
              dsimp only
              obtain ⟨h2', h3', h4', _, _, _, _, _, _, _⟩ := kgGameStateRel_fields hRel1
              have hsafe : s₁.safeCh (2 + 1) P = s₂.safeCh (2 + 1) P := by
                unfold CryptoGames.SM.GameState.safeCh; simp [h2', h4']
              rw [hsafe, h2', h9]
              cases hch : (!s₂.safeCh (2 + 1) P ||
                  !(CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base.challAllowedIn
                    (s₂.epoch P)) with
              | true =>
                  simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                  exact hcont none gs₁ gs₂ [] hRel
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  let m : Plain ℓ :=
                    ((CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base.challMsg
                      (s₂.epoch P)).getD (if gs₂.b then m₁ else m₀)
                  have hmlen : m.toList.length < 10 ^ 6 := by rw [m.toList_length]; exact hℓ
                  obtain ⟨st₁', st₂', wire, hsend₁, hsend₂, hRelP⟩ :=
                    cliKeygenSendPure_eq_kgModSend (X := X) hn hSpec hDir (hRel1.2 P) hmlen coins
                  rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
                  simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme,
                    bind_assoc, kgWriterT_run_tell_bind, StateT.run_bind, StateT.run_set, StateT.run_pure,
                    kgWriterT_run_pure, pure_bind, map_pure, List.append_nil, h3']
                  change cont₁ ((some (cliKeygenSendPure run₀ (s₁.st P) m.toList coins).2, _), [coins]) =ᵈ
                    cont₂ ((some (kgModSend realPEParams (s₂.st P) m.toList coins).2, _), [coins])
                  rw [hsend₁, hsend₂]
                  exact hcont (some wire) _ _ [coins] (kgGameStateRel_record hRel1 P hRelP _ true)
  · -- deliver
    change (((deliverRM sc₁ cfg₁ (P, c)).run gs₁).run >>= cont₁) =ᵈ
      (((deliverRM sc₂ cfg₂ (P, c)).run gs₂).run >>= cont₂)
    unfold deliverRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, h10]
    split_ifs
    · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none gs₁ gs₂ [] hRel
    · have hin : gs₁.inTransit P.other c = gs₂.inTransit P.other c := by
        unfold CryptoGames.SM.GameState.inTransit; rw [h5]
      rw [hin]
      cases htr : gs₂.inTransit P.other c with
      | none =>
          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none gs₁ gs₂ [] hRel
      | some rec =>
          rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc,
            stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc]
          refine EvalDistEq.bind_right _ fun rc => ?_
          rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
          rcases cliKeygenReceivePure_eq_kgModReceive (X := X) (l := ℓ) hn hSpec hDir hkpk1 (hRel.2 P) c rc with
            ⟨hnone₁, hnone₂⟩ | ⟨st₁', st₂', t', i', pt', hsome₁, hsome₂, hRelP⟩
          · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
            rw [hnone₁, hnone₂]
            dsimp only
            rw [htb]
            split_ifs
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                kgWriterT_run_pure, pure_bind]
              exact hcont (some .rejected) _ _ [] (kgGameStateRel_win hRel)
            · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont (some .rejected) gs₁ gs₂ [] hRel
          · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
            rw [hsome₁, hsome₂]
            dsimp only
            rw [htb, h6]
            cases hdw : ((CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).base.deliverWin &&
                (CryptoVerification.E2E.bhConfigSpkS (Msg := Plain ℓ) decT encT).must
                  (cliKeygenMapGameState (fun _ => { party := .A, bytes := [], epochs := { epoch := 0, chains := [] } }) gs₂)
                  P rec &&
                !decide ((t', i', pt') = (rec.pos.epoch, rec.pos.idx, rec.msg))) with
            | true =>
                simp only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                  kgWriterT_run_pure, pure_bind]
                exact hcont _ _ _ [] (kgGameStateRel_win (kgGameStateRel_accept hRel P hRelP rec.pos))
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                  kgWriterT_run_pure, pure_bind]
                exact hcont _ _ _ [] (kgGameStateRel_accept hRel P hRelP rec.pos)
  · -- inject
    change (((injectRM sc₁ (2 + 1) qep cfg₁ (P, c)).run gs₁).run >>= cont₁) =ᵈ
      (((injectRM sc₂ (2 + 1) qep cfg₂ (P, c)).run gs₂).run >>= cont₂)
    unfold injectRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hin : gs₁.inTransit P.other c = gs₂.inTransit P.other c := by
      unfold CryptoGames.SM.GameState.inTransit; rw [h5]
    have hsi : gs₁.safeInj (2 + 1) = gs₂.safeInj (2 + 1) := by
      unfold CryptoGames.SM.GameState.safeInj; simp [h2, h4]
    simp only [cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, h10, hin, hsi]
    split_ifs
    · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none gs₁ gs₂ [] hRel
    · rw [stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc,
        stateT_run_lift_bind_kg, kgWriterT_run_liftM_bind, bind_assoc]
      refine EvalDistEq.bind_right _ fun rc => ?_
      rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
      rcases cliKeygenReceivePure_eq_kgModReceive (X := X) (l := ℓ) hn hSpec hDir hkpk1 (hRel.2 P) c rc with
        ⟨hnone₁, hnone₂⟩ | ⟨st₁', st₂', t', i', pt', hsome₁, hsome₂, hRelP⟩
      · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
        rw [hnone₁, hnone₂]
        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont (some .rejected) gs₁ gs₂ [] hRel
      · simp only [sc₁, sc₂, smSchemeCoinLogged, cliKeygenSchemePure, kgModScheme, pure_bind]
        rw [hsome₁, hsome₂]
        dsimp only
        by_cases hq : qep + 1 < t'
        · simp only [hq, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont (some .rejected) gs₁ gs₂ [] hRel
        · simp only [hq, ↓reduceIte]
          have htriv : gs₁.trivial (2 + 1) ⟨P.other, t', i'⟩ = gs₂.trivial (2 + 1) ⟨P.other, t', i'⟩ := by
            unfold CryptoGames.SM.GameState.trivial; simp [h4, h5, h7]
          rw [htriv]
          split_ifs
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
              kgWriterT_run_pure, pure_bind]
            exact hcont (some (.accepted t' i' (some pt'))) _ _ []
              (kgGameStateRel_accept hRel P hRelP ⟨P.other, t', i'⟩)
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
              kgWriterT_run_pure, pure_bind]
            exact hcont (some .rejected) _ _ [] (kgGameStateRel_win hRel)
          · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont (some .rejected) gs₁ gs₂ [] hRel
  · -- corr
    change ((liftM ((Option.map KeygenCliPartyState.bin <$> CryptoGames.SM.corrR cfg₁ P).run gs₁) : CoinLogM _).run >>= cont₁) =ᵈ
      ((liftM ((Option.map KgModPartyState.bin <$> CryptoGames.SM.corrR cfg₂ P).run gs₂) : CoinLogM _).run >>= cont₂)
    rw [kgWriterT_run_liftM, kgWriterT_run_liftM]
    unfold CryptoGames.SM.corrR
    simp only [StateT.run_map, StateT.run_bind, StateT.run_get, pure_bind]
    have hca : gs₁.corrAllowed P = gs₂.corrAllowed P := by
      unfold CryptoGames.SM.GameState.corrAllowed; simp [h5, h6, h7]
    have hwinw : CryptoGames.SM.inWindow gs₁ P = CryptoGames.SM.inWindow gs₂ P := by
      unfold CryptoGames.SM.inWindow; simp [h2]
    simp only [cfg₁, cfg₂, cliKeygenConfigSpkS, kgModConfigSpkS, h10, hca, hwinw, htb]
    split_ifs
    · simp only [StateT.run_pure, map_pure, pure_bind]
      exact hcont none gs₁ gs₂ [] hRel
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure,
        Option.map_some, (hRel.2 P).1]
      exact hcont (some (gs₂.st P).bin) _ _ [] (kgGameStateRel_afterCorr hRel P)

/-! ### `pqKeygenModel` lookup helpers for Hop A1 `.startDR` -/

private theorem lookup_kyberOneTime_one_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    List.lookup 1#32 (pqKeygenModel W xeddsaSign P n t).1.kyberOneTime = none := by
  rw [List.lookup_eq_none_iff]
  unfold pqKeygenModel
  simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range]
  rintro ⟨k0, v0⟩ ⟨a, ha, hpair⟩
  have h1 : BitVec.ofNat 32 (a + 2) = k0 := (Prod.mk.inj hpair).1
  subst h1
  refine bne_iff_ne.mpr fun heq => ?_
  have hto := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hto
  omega

private theorem lookup_oneTime_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (o : Fin n) :
    List.lookup (BitVec.ofNat 32 (o.val + 1)) (pqKeygenModel W xeddsaSign P n t).1.oneTime =
      some (some (CryptoGames.Ratchet.clampScalar
        (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)))) := by
  have hmem : (BitVec.ofNat 32 (o.val + 1),
      some (CryptoGames.Ratchet.clampScalar
        (CryptoGames.MLKEM.toByteVec 32 ((t.toList.drop (452 + 352 * o.val)).take 32)))) ∈
      (pqKeygenModel W xeddsaSign P n t).1.oneTime := by
    unfold pqKeygenModel
    simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range]
    exact ⟨o.val, o.isLt, rfl⟩
  have hnd : ((pqKeygenModel W xeddsaSign P n t).1.oneTime.map Prod.fst).Nodup :=
    (pqKeygenModel_inSpecDomain W xeddsaSign P n hn t).2.2.2.1
  have hgo : ∀ {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k0 : α) (v : β),
      (l.map Prod.fst).Nodup → (k0, v) ∈ l → List.lookup k0 l = some v := by
    intro α β _ _ l k0 v hnd_l hmem_l
    induction l with
    | nil => cases hmem_l
    | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd_l
        rcases List.mem_cons.mp hmem_l with rfl | htl
        · simp [List.lookup]
        · have hne : (k0 == hd.1) = false := by
            refine beq_eq_false_iff_ne.mpr fun h => ?_
            rcases h with rfl
            exact hnd_l.1 (List.mem_map.mpr ⟨(hd.1, v), htl, rfl⟩)
          simp only [List.lookup, hne]
          exact ih hnd_l.2 htl
  exact hgo _ _ _ hnd hmem

private theorem lastResortUses_pqKeygenModel (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    CryptoVerification.SignalSession.lastResortUses (pqKeygenModel W xeddsaSign P n t).1 = 0 := by
  unfold CryptoVerification.SignalSession.lastResortUses pqKeygenModel
  rfl

private theorem keygenDirLookup_pubId_keygen (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) → List.Vector (BitVec 8) 64 →
      List.Vector (BitVec 8) 64)
    (P : Party) {n : Nat} (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel W xeddsaSign P n t
    let dir := cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut W r.1 r.2 t.toList))
    keygenDirLookup dir publicIdentityKeyFile =
      some (djbKey (keyPairOf W.C r.1.me.idPriv).publicKey.bytes) := by
  dsimp only
  exact keygenDirLookup_readBack_encodeKeygenOut W xeddsaSign P hn t
    (by unfold cliKeygenAllPaths; simp) (pqKeygenModel_pubIdentityKey_mem W xeddsaSign P n t)

/-! ### Hop A1 state relation and full driver simulation (`keygenCliExpCoinLogged =ᵈ keygenModelExpCoinLogged`) -/

private theorem list_find?_map_if_val {α β : Type} [BEq α] (l : List (α × β))
    (k q : α) (g : β → β) :
    (l.map fun x => if x.1 == k then (x.1, g x.2) else (x.1, x.2)).find? (fun x => x.1 == q) =
      (l.find? (fun x => x.1 == q)).map fun x =>
        if x.1 == k then (x.1, g x.2) else (x.1, x.2) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨idx, e⟩
      simp only [List.map_cons]
      cases hk : (idx == k) <;> cases hp : (idx == q) <;> simp [ih, hk, hp]

theorem st2_run_get_bind {σ τ α : Type} (f : σ → StateT σ (StateT τ CoinLogM) α)
    (s : σ) (k : τ) :
    (((get >>= f).run s).run k) = ((f s).run s).run k := by
  simp [StateT.run_bind, StateT.run_get]

theorem st2_run_lift_get_bind {σ τ α : Type} (f : τ → StateT σ (StateT τ CoinLogM) α)
    (s : σ) (k : τ) :
    (((StateT.lift get >>= f).run s).run k) = ((f k).run s).run k := by
  simp [StateT.run_bind, StateT.run_lift, StateT.run_get]

theorem st2_run_lift_prob_bind {σ τ α β : Type} (p : ProbComp α)
    (f : α → StateT σ (StateT τ CoinLogM) β) (s : σ) (k : τ) :
    ((((StateT.lift (liftM p) >>= f).run s).run k).run) =
      p >>= fun a => (((f a).run s).run k).run := by
  rw [stateT_run_lift_bind_kg]
  change (((StateT.lift (liftM p : CoinLogM α) >>= fun a => (f a).run s).run k).run) = _
  rw [stateT_run_lift_bind_kg]
  exact kgWriterT_run_liftM_bind p fun a => ((f a).run s).run k

theorem st2_run_lift_prob {σ τ α : Type} (p : ProbComp α) (s : σ) (k : τ) :
    ((((StateT.lift (liftM p) : StateT σ (StateT τ CoinLogM) α).run s).run k).run) =
      (fun a => (((a, s), k), [])) <$> p := by
  have h := st2_run_lift_prob_bind p (fun a => (pure a : StateT σ (StateT τ CoinLogM) α)) s k
  simp only [bind_pure, StateT.run_pure, kgWriterT_run_pure] at h
  rw [map_eq_bind_pure_comp]
  exact h

theorem st2_run_lift_set_bind {σ τ α : Type} (k' : τ)
    (f : PUnit → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((StateT.lift (set k') >>= f).run s).run k) = ((f ()).run s).run k' := by
  simp [StateT.run_bind, StateT.run_lift, StateT.run_set]

theorem st2_run_set_bind {σ τ α : Type} (s' : σ)
    (f : PUnit → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((set s' >>= f).run s).run k) = ((f ()).run s').run k := by
  simp [StateT.run_bind, StateT.run_set]

theorem st2_run_modify_bind {σ τ α : Type} (g : σ → σ)
    (f : PUnit → StateT σ (StateT τ CoinLogM) α) (s : σ) (k : τ) :
    (((modify g >>= f).run s).run k) = ((f ()).run (g s)).run k := by
  simp [StateT.run_bind, StateT.run_modify]

theorem st2_run_lift_liftStateT_bind {σ τ α β : Type}
    (m : StateT τ ProbComp α) (f : α → StateT σ (StateT τ CoinLogM) β)
    (s : σ) (k : τ) :
    ((((StateT.lift (liftStateT m) >>= f).run s).run k).run) =
      (m.run k) >>= fun (a, k') => (((f a).run s).run k').run := by
  rw [stateT_run_lift_bind_kg]
  unfold liftStateT
  rw [StateT.run_bind]
  dsimp only [StateT.run]
  exact kgWriterT_run_liftM_bind (m.run k) fun x => ((f x.1).run s).run x.2

theorem st2_run_bind {σ τ α β : Type}
    (m : StateT σ (StateT τ CoinLogM) α) (f : α → StateT σ (StateT τ CoinLogM) β)
    (s : σ) (k : τ) :
    ((((m >>= f).run s).run k).run) =
      (((m.run s).run k).run) >>= fun (((a, s'), k'), w₁) =>
        (fun (x, w₂) => (x, w₁ ++ w₂)) <$> (((f a).run s').run k').run := by
  simp only [StateT.run_bind, kgWriterT_run_bind]

theorem st2_run_liftQueryImplStateT2_bhNoExt_bind {S : SignalPqxdh.Setup} {ℓ : Nat} {α : Type}
    (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (f : (cliGameSmSpec ℓ (BitVec 512)).Range sq → KeygenCliDrvMT S ℓ CoinLogM α)
    (ds : KeygenCliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) :
    ((((liftQueryImplStateT2 (n := CoinLogM) (CryptoVerification.E2E.bhNoExtWithSpqr (M := KeygenCliDrvM S ℓ)) sq >>= f).run ds).run kst).run) =
      (((f (bhSmDefaultWithSpqr sq)).run ds).run kst).run := by
  rw [st2_run_bind]
  change ((((liftM (pure ((bhSmDefaultWithSpqr sq, ds), kst)) : CoinLogM _)).run) >>= _) = _
  rw [kgWriterT_run_liftM]
  simp only [map_pure, pure_bind, List.nil_append, Prod.mk.eta,
    show (fun x : ((α × KeygenCliDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512) => x) = id from rfl,
    id_map]

private theorem list_forall₂_find?_key {α β γ : Type} {R : α × β → α × γ → Prop}
    (hkey : ∀ x y, R x y → x.1 = y.1)
    {l₁ : List (α × β)} {l₂ : List (α × γ)} (h : List.Forall₂ R l₁ l₂) (p : α → Bool) :
    (l₁.find? (fun x => p x.1) = none ∧ l₂.find? (fun y => p y.1) = none) ∨
    (∃ x y, l₁.find? (fun x => p x.1) = some x ∧ l₂.find? (fun y => p y.1) = some y ∧ R x y) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hxy htl ih =>
      rename_i x y xs ys
      have hk := hkey x y hxy
      simp only [List.find?_cons, hk]
      cases p y.1
      · exact ih
      · exact Or.inr ⟨x, y, rfl, rfl, hxy⟩

private theorem list_forall₂_any {α β : Type} {R : α → β → Prop} {p₁ : α → Bool} {p₂ : β → Bool}
    (hp : ∀ x y, R x y → p₁ x = p₂ y) {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    l₁.any p₁ = l₂.any p₂ := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [List.any_cons, hp _ _ hxy, ih]

private theorem list_forall₂_getElem? {α β : Type} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (i : Nat) :
    (l₁[i]? = none ∧ l₂[i]? = none) ∨
    (∃ x y, l₁[i]? = some x ∧ l₂[i]? = some y ∧ R x y) := by
  induction h generalizing i with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hxy _ ih =>
      cases i with
      | zero => exact Or.inr ⟨_, _, rfl, rfl, hxy⟩
      | succ j => exact ih j

private theorem list_forall₂_set {α β : Type} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (i : Nat) {x : α} {y : β} (hxy : R x y) :
    List.Forall₂ R (l₁.set i x) (l₂.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons hab htl ih =>
      cases i with
      | zero => exact .cons hxy htl
      | succ j => exact .cons hab (ih j)

private def KgPrinPairRel {S : SignalPqxdh.Setup}
    (e₁ : Fin S.N_id × List (String × List (BitVec 8)))
    (e₂ : Fin S.N_id × Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.KeygenTapeParts S.N_opk) :
    Prop :=
  e₁.1 = e₂.1 ∧
  ∃ (t : List.Vector (BitVec 8) (keygenTapeLen S.N_opk)),
    Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitKeygenTape S.N_opk t = e₂.2 ∧
    e₁.2 = cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
      (filesOf (encodeKeygenOut realPEParams
        (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t).1
        (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t).2 t.toList))

private def KgInstRel {S : SignalPqxdh.Setup} {l : Nat} (n : Nat)
    (bi₁ : KeygenCliInst S l) (bi₂ : KgModInst S l) : Prop :=
  bi₁.sid = bi₂.sid ∧
  bi₁.hdr = bi₂.hdr ∧
  bi₁.hdr.pqspkId = 1 ∧
  bi₁.idBBytes = bi₂.idBBytes ∧
  bi₁.respSlot = bi₂.respSlot ∧
  bi₁.regIdA = bi₂.regIdA ∧
  bi₁.regIdB = bi₂.regIdB ∧
  match bi₁.gs, bi₂.gs with
  | none, none => True
  | some gs₁, some gs₂ => KgGameStateRel n bi₁.hdr gs₁ gs₂
  | _, _ => False

private theorem toU8_toList_eq_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) :
    toU8 v.toList = CryptoVerification.E2E.vecU8 v := rfl

theorem kgWriterT_run_map_liftM_pure_bind {α β γ : Type} (f : α → β) (a : α)
    (g : β → CoinLogM γ) :
    ((f <$> (liftM (pure a : ProbComp α) : CoinLogM α)) >>= g).run = (g (f a)).run := by
  rw [map_eq_bind_pure_comp, bind_assoc, kgWriterT_run_liftM_bind, pure_bind]
  simp only [Function.comp_apply, pure_bind]

private theorem modelPrimsWithKeygen_kemKeyGen :
    (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).kemKeyGen =
      CryptoGames.MLKEM.kyber1024KemKeyGen := rfl

theorem modelPrimsWithKeygen_sigSign :
    (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen).sigSign =
      CryptoGames.XEdDSA.realXeddsaSign := rfl

private noncomputable def KgHopA1Rel (S : SignalPqxdh.Setup) (l : Nat)
    (ds₁ : KeygenCliDriverState S l) (kst₁ : SignalPqxdh.KeyIndState S)
    (ds₂ : KgModDriverState S l) (kst₂ : SignalPqxdh.KeyIndState S) : Prop :=
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  kst₁ = kst₂ ∧
  ds₁.toModelDriverBase = ds₂.toModelDriverBase ∧
  ds₁.prinRegIds = ds₂.prinRegIds ∧
  ds₁.instMeta = ds₂.instMeta ∧
  ds₁.initTapes = ds₂.initTapes ∧
  ds₁.corrPrins = ds₂.corrPrins ∧
  ds₁.revealedSpks = ds₂.revealedSpks ∧
  ds₁.consumedOpks = ds₂.consumedOpks ∧
  List.Forall₂ (KgInstRel S.N_opk) ds₁.insts ds₂.insts ∧
  List.Forall₂ KgPrinPairRel ds₁.prinDirs ds₂.prinTapes ∧
  -- Principal consistency between `kst₂.principals`, `ds₂.prinTapes`, `ds₂.prinRegIds`
  (∀ (u : Fin S.N_id) parts,
    ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts) →
    (∃ e, kst₂.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) ∧
      e.secIKA0 = CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw) ∧
      e.secIKAsign = e.secIKA0 ∧
      e.ikAPk = P.x25519Base e.secIKA0 ∧
      e.ikSignPk = e.ikAPk) ∧
    ds₂.prinRegIds.find? (fun (u', _) => u' == u) =
      some (u, CryptoVerification.SignalSession.le32Val parts.regIdBytes.toList)) ∧
  (∀ (u : Fin S.N_id) e,
    kst₂.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e) →
    ∃ parts, ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts)) ∧
  -- SPK consistency between `kst₂.spkBundles` and `ds₂.prinTapes`
  (∀ (u : Fin S.N_id) (j : Fin S.N_recv) bEntry,
    kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) = some ((u.val, j.val), bEntry) →
    ∃ parts, ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts) ∧
      bEntry.spkSk = CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.spkSkRaw) ∧
      bEntry.spkPk = P.x25519Base bEntry.spkSk ∧
      bEntry.spkSig = P.sigSign
        (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw))
        (SignalPqxdh.encodeEC bEntry.spkPk) (CryptoVerification.E2E.vecU8 parts.rSpk) ∧
      (bEntry.pqspkPk, bEntry.pqspkSk) = P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed) ∧
      bEntry.pqspkSig = P.sigSign
        (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw))
        (SignalPqxdh.encodeKEM bEntry.pqspkPk) (CryptoVerification.E2E.vecU8 parts.rLr)) ∧
  -- OPK consistency between `kst₂.opkEntries` and `ds₂.prinTapes`
  (∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) oEntry,
    kst₂.opkEntries.find? (fun (idx, _) => idx == (u.val, j.val, o.val)) =
      some ((u.val, j.val, o.val), oEntry) →
    ∃ parts, ds₂.prinTapes.find? (fun (u', _) => u' == u) = some (u, parts) ∧
      oEntry.opkSk =
        CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (parts.opkSkRaws.get o)) ∧
      oEntry.opkPk = P.x25519Base oEntry.opkSk) ∧
  -- Mirror consistency for `.startDR` lookups
  (∀ (u : Fin S.N_id) (j : Fin S.N_recv) pk,
    ((u, j), pk) ∈ ds₂.bundles →
    (kst₂.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val))).isSome) ∧
  (∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) pk,
    ((u, j, o), pk) ∈ ds₂.opks →
    (kst₂.opkEntries.find? (fun (idx, _) => idx == (u.val, j.val, o.val))).isSome) ∧
  (∀ sid (u : Fin S.N_id) bnd t_init,
    (sid, u, bnd, t_init) ∈ ds₂.initTapes →
    (kst₂.principals.find? (fun (idx, _) => idx == u.val)).isSome) ∧
  (∀ sid bnd hdr, (sid, bnd, hdr) ∈ ds₂.sends → hdr.opkId? = bnd.opkB?.map Prod.fst)

private theorem kgHopA1Rel_empty (S : SignalPqxdh.Setup) (l : Nat) :
    KgHopA1Rel S l {} (SignalPqxdh.KeyIndState.empty S true) {} (SignalPqxdh.KeyIndState.empty S true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .nil, .nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SignalPqxdh.KeyIndState.empty]

private theorem kgHopA1Rel_guard_eq {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂) (sid : SignalPqxdh.SessionId S) :
    keygenDrvGuard ds₁ sid = kgModDrvGuard ds₂ sid := by
  obtain ⟨_, hBase, _, hMeta, _, hCorr, _, hCons, hInsts, _⟩ := h
  unfold keygenDrvGuard kgModDrvGuard
  have hany1 : ds₁.insts.any (fun bi => bi.sid == sid) = ds₂.insts.any (fun bi => bi.sid == sid) :=
    list_forall₂_any (fun _ _ hr => by rw [hr.1]) hInsts
  have hany2 : ∀ hdr : SignalPqxdh.HandshakeHdr,
      ds₁.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) =
      ds₂.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) := fun hdr =>
    list_forall₂_any (fun _ _ hr => by rw [hr.2.1]) hInsts
  rw [hany1, hBase]
  split_ifs
  · rfl
  · cases ds₂.sends.find? (fun (s, _, _) => s == sid) with
    | none => rfl
    | some x =>
        rcases x with ⟨_, bnd, hdr⟩
        dsimp only
        rw [hany2 hdr, hMeta, hCons, hCorr]
        split_ifs
        · rfl
        · cases ds₂.bundles.find? (fun x =>
              x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
              hdr.spkId == UInt32.ofNat (x.1.2.val + 1) &&
              hdr.pqspkId == UInt32.ofNat (x.1.2.val + 1)) with
          | none => rfl
          | some p => rcases p with ⟨⟨u, j⟩, _⟩; rfl

private theorem kgHopA1Rel_instIkACorrupted_eq {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂)
    {bi₁ : KeygenCliInst S l} {bi₂ : KgModInst S l} (hbi : KgInstRel S.N_opk bi₁ bi₂) :
    keygenInstIkACorrupted ds₁ bi₁ = kgModInstIkACorrupted ds₂ bi₂ := by
  obtain ⟨_, hBase, _, _, _, hCorr, _, _⟩ := h
  unfold keygenInstIkACorrupted kgModInstIkACorrupted
  rw [hbi.1, hbi.2.1, hCorr, hBase]
  cases CryptoVerification.E2E.bhDrvSessionInitPrin? bi₂.sid <;> rfl

private theorem kgHopA1Rel_instClean_eq {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂) (i : Nat) :
    keygenDrvInstClean ds₁ i = kgModDrvInstClean ds₂ i := by
  obtain ⟨_, _, _, hMeta, _, _, hRev, _, hInsts, _⟩ := h
  unfold keygenDrvInstClean kgModDrvInstClean
  rw [hMeta, hRev]
  rcases list_forall₂_getElem? hInsts i with ⟨h1, h2⟩ | ⟨bi₁, bi₂, h1, h2, hbi⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases ds₂.instMeta[i]? with
    | none => rfl
    | some im => dsimp only; rw [hbi.1, hbi.2.2.2.2.1]

private theorem kgHopA1Rel_someInstanceWon_eq {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂) (b : Bool) :
    keygenDriverSomeInstanceWon ds₁ b = kgModDriverSomeInstanceWon ds₂ b := by
  obtain ⟨_, _, _, _, _, _, _, _, hInsts, _⟩ := h
  unfold keygenDriverSomeInstanceWon kgModDriverSomeInstanceWon
  refine list_forall₂_any (fun bi₁ bi₂ hbi => ?_) hInsts
  have hgs := hbi.2.2.2.2.2.2.2
  cases hg1 : bi₁.gs with
  | none =>
      cases hg2 : bi₂.gs with
      | none => rfl
      | some _ => rw [hg1, hg2] at hgs; cases hgs
  | some gs₁ =>
      cases hg2 : bi₂.gs with
      | none => rw [hg1, hg2] at hgs; cases hgs
      | some gs₂ =>
          rw [hg1, hg2] at hgs
          obtain ⟨_, _, _, _, _, _, _, h9, h10, _⟩ := kgGameStateRel_fields hgs
          dsimp only; rw [h9, h10]

private theorem kgHopA1Rel_with_nonKeyKst {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    {kst kst' : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst ds₂ kst)
    (hp : kst'.principals = kst.principals)
    (hs : kst'.spkBundles = kst.spkBundles)
    (ho : kst'.opkEntries = kst.opkEntries) :
    KgHopA1Rel S l ds₁ kst' ds₂ kst' := by
  obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
    hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := h
  refine ⟨rfl, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
    by rw [hp]; exact hPS1, by rw [hp]; exact hPS2,
    by rw [hs]; exact hSS, by rw [ho]; exact hOS,
    by rw [hs]; exact hM1, by rw [ho]; exact hM2,
    by rw [hp]; exact hM3, hM4⟩

private theorem kgHopA1Rel_mirror_other {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    {kst : SignalPqxdh.KeyIndState S}
    (h : KgHopA1Rel S l ds₁ kst ds₂ kst)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse)
    (hnb : ∀ u j bnd, q = .genSPK u j → r ≠ .bundleResp bnd)
    (hno : ∀ u j o pk, q = .genOPK u j o → r ≠ .pkResp pk)
    (hns₁ : ∀ u i bnd hdr, q = .initiateOPK u i bnd → r = .hdrResp hdr →
      hdr.opkId? = bnd.opkB?.map Prod.fst)
    (hns₂ : ∀ u i bnd hdr, q = .initiateNoOPK u i bnd → r = .hdrResp hdr →
      hdr.opkId? = bnd.opkB?.map Prod.fst) :
    KgHopA1Rel S l (CryptoVerification.E2E.keygenDrvMirror ds₁ q r) kst (kgModDrvMirror ds₂ q r) kst := by
  obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
    hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := h
  refine ⟨rfl, ?_, hReg, hMeta, hInit, ?_, ?_, ?_, hInsts, hDirs, hPS1, hPS2, hSS, hOS, ?_, ?_, hM3, ?_⟩
  · unfold CryptoVerification.E2E.keygenDrvMirror kgModDrvMirror; dsimp only; rw [hBase]
  · unfold CryptoVerification.E2E.keygenDrvMirror kgModDrvMirror; dsimp only; rw [hCorr]
    cases q <;> cases r <;> rfl
  · unfold CryptoVerification.E2E.keygenDrvMirror kgModDrvMirror; dsimp only; rw [hRev]
    cases q <;> cases r <;> rfl
  · unfold CryptoVerification.E2E.keygenDrvMirror kgModDrvMirror; dsimp only; rw [hCons]
    cases q <;> cases r <;> rfl
  · intro u j pk hmem
    unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
    cases q <;> cases r <;> try exact hM1 u j pk hmem
    exact absurd rfl (hnb _ _ _ rfl)
  · intro u j o pk hmem
    unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
    cases q <;> cases r <;> try exact hM2 u j o pk hmem
    exact absurd rfl (hno _ _ _ _ rfl)
  · intro sid bnd hdr hmem
    unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
    cases q <;> cases r <;> try exact hM4 sid bnd hdr hmem
    · simp only [List.mem_cons] at hmem
      rcases hmem with heq | htl
      · rcases Prod.mk.inj heq with ⟨_, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hns₁ _ _ _ _ rfl rfl
      · exact hM4 sid bnd hdr htl
    · simp only [List.mem_cons] at hmem
      rcases hmem with heq | htl
      · rcases Prod.mk.inj heq with ⟨_, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hns₂ _ _ _ _ rfl rfl
      · exact hM4 sid bnd hdr htl

private theorem hopA1_initiate_step {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bnd : SignalPqxdh.PreKeyBundleInput)
    {β : Type}
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      (∀ hdr, r = .hdrResp hdr → hdr.opkId? = bnd.opkB?.map Prod.fst) →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((CryptoVerification.E2E.cliDrvKeygenInitiateM (M := CoinLogM) S (l := l) P sid u bnd).run ds₁).run kst).run >>= cont₁) =ᵈ
      ((((kgModInitiateM S (l := l) P sid u bnd).run ds₂).run kst).run >>= cont₂) := by
  intro P
  unfold CryptoVerification.E2E.cliDrvKeygenInitiateM kgModInitiateM
  rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
  cases h1 : kst.sessions.any (fun e => e.sid == sid) with
  | true =>
      simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hu : kst.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
      | some pe =>
          rcases pe with ⟨idx, uEntry⟩
          dsimp only
          cases hfh : SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB
          rotate_left
          rename_i peB
          rcases peB with ⟨_, eB⟩
          dsimp only
          by_cases hpeB : (eB.ikAPk == bnd.ikB) = true
          swap
          · simp only [Bool.not_eq_true] at hpeB
            simp only [hpeB, Bool.not_false, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
          all_goals
            (try simp only [hpeB]
             simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
             cases hg2 : !SignalPqxdh.koskBundleOk P kst.principals kst.spkBundles kst.opkEntries kst.advKeys bnd with
            | true =>
                simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
                refine EvalDistEq.bind_right _ fun t_init => ?_
                cases hg3 : !(P.sigVerify (SignalPqxdh.resolveSigPk P kst.principals bnd.ikB)
                      (SignalPqxdh.encodeEC bnd.spkB) bnd.spkSig &&
                    P.sigVerify (SignalPqxdh.resolveSigPk P kst.principals bnd.ikB)
                      (SignalPqxdh.encodeKEM bnd.pqspkB) bnd.pqspkSig) with
                | true =>
                    simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                    exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hkem : P.kemEncaps bnd.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
                    | none =>
                        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hcont .noneResp ds₁ kst ds₂ kst [] hRel (fun _ h => by cases h)
                    | some skct =>
                        rcases skct with ⟨ss, kemCt⟩
                        dsimp only
                        rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
                        refine EvalDistEq.bind_right _ fun ⟨drKeyReal, roCache'⟩ => ?_
                        have hafter : ∀ drKeyRand,
                            let hdr : SignalPqxdh.HandshakeHdr :=
                              { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (CryptoVerification.E2E.tapeEkASk t_init),
                                spkId := bnd.spkId, opkId? := bnd.opkB?.map Prod.fst, pqspkId := bnd.pqspkId,
                                kemCt := kemCt }
                            let honestPeer := SignalPqxdh.isHonestUncorruptedPeer P kst.principals bnd.ikB
                            let prov := SignalPqxdh.checkBundleProvenance P kst.principals kst.spkBundles kst.opkEntries bnd
                            let entry : SignalPqxdh.KeyIndInitiatorEntry S :=
                              { sid := sid, honestPeer := honestPeer, peerIkPk := bnd.ikB,
                                peerSpkPk := bnd.spkB, peerOpkPk? := bnd.opkB?.map Prod.snd,
                                peerPqspkPk := bnd.pqspkB, spkHonest := prov.1, opkHonest := prov.2.1,
                                pqspkHonest := prov.2.2, ekASk := CryptoVerification.E2E.tapeEkASk t_init,
                                fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyRand,
                                hdr := hdr, tested := false }
                            let kst' := { kst with sessions := entry :: kst.sessions, roCache := roCache' }
                            let ds₁' := { ds₁ with initTapes := (sid, u, bnd, t_init) :: ds₁.initTapes }
                            let ds₂' := { ds₂ with initTapes := (sid, u, bnd, t_init) :: ds₂.initTapes }
                            KgHopA1Rel S l ds₁' kst' ds₂' kst' := by
                          intro drKeyRand
                          obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                            hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
                          refine ⟨rfl, hBase, hReg, hMeta, by simp [hInit], hCorr, hRev, hCons, hInsts, hDirs,
                            hPS1, hPS2, hSS, hOS, hM1, hM2, ?_, hM4⟩
                          intro sid' u' bnd' t' hmem
                          simp only [List.mem_cons] at hmem
                          rcases hmem with heq | htl
                          · rcases Prod.mk.inj heq with ⟨_, h2⟩
                            rcases Prod.mk.inj h2 with ⟨rfl, _⟩
                            simp [hu]
                          · exact hM3 sid' u' bnd' t' htl
                        cases hprk : SignalPqxdh.keyIndPartnerRandKey? P kst.respSessions _ with
                        | some dk =>
                            simp only [pure_bind, st2_run_lift_set_bind, st2_run_modify_bind]
                            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont _ _ _ _ _ [] (hafter dk) (fun _ h => by first | (cases h; rfl) | cases h)
                        | none =>
                            rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
                            refine EvalDistEq.bind_right _ fun dk => ?_
                            simp only [st2_run_lift_set_bind, st2_run_modify_bind]
                            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont _ _ _ _ _ [] (hafter dk) (fun _ h => by first | (cases h; rfl) | cases h))

private theorem st2_recordKeyIndResp_hopA1 {S : SignalPqxdh.Setup} {l : Nat}
    (P : SignalPqxdh.Primitives) (rEntry : SignalPqxdh.KeyIndRespEntry S)
    (ret : SignalPqxdh.KeyIndResponse)
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst)
    {β : Type}
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    ((((StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P rEntry)) >>= fun _ =>
        (pure ret : KeygenCliDrvMT S l CoinLogM _)).run ds₁).run kst).run >>= cont₁) =ᵈ
      ((((StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P rEntry)) >>= fun _ =>
        (pure ret : KgModDrvM S l _)).run ds₂).run kst).run >>= cont₂) := by
  rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, bind_assoc, bind_assoc]
  unfold SignalPqxdh.recordKeyIndResp
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases kst.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s rEntry) with
  | some s =>
      dsimp only
      simp only [StateT.run_set, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont ret ds₁ _ ds₂ _ [] (kgHopA1Rel_with_nonKeyKst hRel rfl rfl rfl)
  | none =>
      dsimp only
      change (((StateT.lift SignalPqxdh.sampleDRKey96 >>= _).run kst) >>= _) =ᵈ
        (((StateT.lift SignalPqxdh.sampleDRKey96 >>= _).run kst) >>= _)
      rw [stateT_run_lift_bind_kg, bind_assoc, bind_assoc]
      refine EvalDistEq.bind_right _ fun dk => ?_
      simp only [StateT.run_set, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont ret ds₁ _ ds₂ _ [] (kgHopA1Rel_with_nonKeyKst hRel rfl rfl rfl)

private theorem hopA1_acceptOpk_step {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr)
    {β : Type}
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((CryptoVerification.E2E.cliDrvKeygenAcceptOpkM (M := CoinLogM) S (l := l) P k j o hdr).run ds₁).run kst).run >>= cont₁) =ᵈ
      ((((kgModAcceptOpkM S (l := l) P k j o hdr).run ds₂).run kst).run >>= cont₂) := by
  intro P
  unfold CryptoVerification.E2E.cliDrvKeygenAcceptOpkM kgModAcceptOpkM
  rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
  split_ifs
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
  · cases kst.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
    | some pe =>
        cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
        | some be =>
            cases kst.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
            | some oe =>
                dsimp only
                split_ifs
                · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
                · cases SignalPqxdh.Model.acceptKeys P _ with
                  | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
                  | some _ =>
                      cases P.kemDecaps be.2.pqspkSk hdr.kemCt with
                      | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
                      | some ss =>
                          dsimp only
                          rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
                          refine EvalDistEq.bind_right _ fun ⟨drKey, roCache'⟩ => ?_
                          rw [st2_run_lift_set_bind, st2_run_lift_set_bind]
                          have hrel_mid : KgHopA1Rel S l ds₁
                              { kst with
                                opkEntries := kst.opkEntries.map (fun (idx, e) =>
                                  if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                                usedRecvOPK := (k.val, j.val, o.val) :: kst.usedRecvOPK,
                                seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
                                roCache := roCache' }
                              ds₂
                              { kst with
                                opkEntries := kst.opkEntries.map (fun (idx, e) =>
                                  if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                                usedRecvOPK := (k.val, j.val, o.val) :: kst.usedRecvOPK,
                                seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
                                roCache := roCache' } := by
                            obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                              hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
                            refine ⟨rfl, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                              hPS1, hPS2, hSS, ?_, hM1, ?_, hM3, hM4⟩
                            · intro u' j' o' oEntry' hfind
                              dsimp only at hfind
                              rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.OpkEntry) => { e with consumed := true })] at hfind
                              cases hprev : kst.opkEntries.find? (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) with
                              | none => rw [hprev] at hfind; cases hfind
                              | some x =>
                                  rcases x with ⟨idx, e⟩
                                  rw [hprev] at hfind
                                  simp only [Option.map_some, Option.some.injEq] at hfind
                                  by_cases hk : (idx == (k.val, j.val, o.val)) = true
                                  · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hfind
                                    obtain ⟨rfl, hEq⟩ := hfind
                                    subst oEntry'
                                    obtain ⟨parts, hpt, hsk, hpk⟩ := hOS u' j' o' e hprev
                                    exact ⟨parts, hpt, hsk, hpk⟩
                                  · simp only [Bool.not_eq_true] at hk; simp only [hk, Bool.false_eq_true, ↓reduceIte] at hfind
                                    obtain ⟨rfl, hEq⟩ := Prod.mk.inj hfind
                                    subst oEntry'
                                    exact hOS u' j' o' e hprev
                            · intro u' j' o' pk hmem
                              dsimp only
                              rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.OpkEntry) => { e with consumed := true }), Option.isSome_map]
                              exact hM2 u' j' o' pk hmem
                          cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk with
                          | some _ => exact st2_recordKeyIndResp_hopA1 P _ .acceptFreshResp hrel_mid cont₁ cont₂ hcont
                          | none => exact st2_recordKeyIndResp_hopA1 P _ (.drKeyResp drKey) hrel_mid cont₁ cont₂ hcont

private theorem hopA1_acceptNoOpk_step {S : SignalPqxdh.Setup} {l : Nat}
    {ds₁ : KeygenCliDriverState S l} {ds₂ : KgModDriverState S l}
    {kst : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst ds₂ kst)
    (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk) (hdr : SignalPqxdh.HandshakeHdr)
    {β : Type}
    (cont₁ : (((SignalPqxdh.KeyIndResponse × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((CryptoVerification.E2E.cliDrvKeygenAcceptNoOpkM (M := CoinLogM) S (l := l) P k j rIdx hdr).run ds₁).run kst).run >>= cont₁) =ᵈ
      ((((kgModAcceptNoOpkM S (l := l) P k j rIdx hdr).run ds₂).run kst).run >>= cont₂) := by
  intro P
  unfold CryptoVerification.E2E.cliDrvKeygenAcceptNoOpkM kgModAcceptNoOpkM
  rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
  split_ifs
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
  · cases kst.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
    | some pe =>
        cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
        | some be =>
            dsimp only
            cases SignalPqxdh.Model.acceptKeys P _ with
            | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
            | some _ =>
                cases P.kemDecaps be.2.pqspkSk hdr.kemCt with
                | none => simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont _ ds₁ kst ds₂ kst [] hRel
                | some ss =>
                    dsimp only
                    rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
                    refine EvalDistEq.bind_right _ fun ⟨drKey, roCache'⟩ => ?_
                    rw [st2_run_lift_set_bind, st2_run_lift_set_bind]
                    have hrel_mid := kgHopA1Rel_with_nonKeyKst hRel (kst' :=
                      { kst with
                        usedRecvNoOPK := (k.val, j.val, rIdx.val) :: kst.usedRecvNoOPK,
                        seenKyberBaseKeys := (SignalPqxdh.checkAndMarkKyberBaseKeySeen kst.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
                        roCache := roCache' }) rfl rfl rfl
                    cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk with
                    | some _ => exact st2_recordKeyIndResp_hopA1 P _ .acceptFreshResp hrel_mid cont₁ cont₂ hcont
                    | none => exact st2_recordKeyIndResp_hopA1 P _ (.drKeyResp drKey) hrel_mid cont₁ cont₂ hcont

private theorem hopA1_ki_step {S : SignalPqxdh.Setup} {l : Nat}
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    {run₀ : CliRun}
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂)
    (q : (SignalPqxdh.keyIndSpec S).Domain)
    {β : Type}
    (cont₁ : ((((SignalPqxdh.keyIndSpec S).Range q × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : ((((SignalPqxdh.keyIndSpec S).Range q × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((cliDrvKeygenKiM S l P (cliKeygenRunCoinLogged run₀) q).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((kgModDrvKeygenKiM S l P q).run ds₂).run kst₂).run >>= cont₂) := by
  intro P
  have hKstEq : kst₁ = kst₂ := hRel.1
  subst hKstEq
  have hn : S.N_opk ≤ 100 := hSetup.2.2
  cases q with
  | testSession _ | revealDhSecrets =>
      simp only [cliDrvKeygenKiM, kgModDrvKeygenKiM, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
  | initPrin u =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      cases hany : kst₁.principals.any (fun (idx, _) => idx == u.val) with
      | true =>
          simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
          refine EvalDistEq.bind_right _ fun tape => ?_
          have hrun : run₀ (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape) =
              some (CryptoVerification.SignalSession.pqKeygenExpectedOutcome realPEParams .B S.N_opk tape) :=
            hKg .B S.N_opk hn tape
          have hparts := pqKeygenModel_fields_from_parts .B S.N_opk tape
          dsimp only at hparts
          obtain ⟨hid, hreg, _, _, _⟩ := hparts
          let tape' : List.Vector (BitVec 8) (keygenTapeLen S.N_opk) := tape
          let parts := Computational.Proofs.LibsignalCli.Keygen.TapeCoupling.splitKeygenTape S.N_opk tape
          let r := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tape'
          let dir_u := cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
            (filesOf (encodeKeygenOut realPEParams r.1 r.2 tape'.toList))
          have hik_pk : keygenPubIdentityKey? dir_u =
              some (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw))) := by
            have hk := keygenPubIdentityKey?_keygen realPEParams realXeddsaSignVec .B hn tape'
            exact hk.trans (by
              rw [hid]
              exact congrArg some (realPEParams_keyPairOf_pub _))
          have hreg_id : keygenPubRegId? dir_u =
              some (CryptoVerification.SignalSession.le32Val parts.regIdBytes.toList) := by
            have hk := keygenPubRegId?_keygen realPEParams realXeddsaSignVec .B hn tape'
            exact hk.trans (by rw [hreg])
          have hik_sk : keygenPrivIdentitySk? dir_u =
              some (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw)) := by
            have hk := keygenPrivIdentitySk?_keygen realPEParams realXeddsaSignVec .B hn tape'
            exact hk.trans (by rw [hid]; rfl)
          have hrun' : run₀ (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape) =
              some (.exited 0 [] (filesOf (encodeKeygenOut realPEParams r.1 r.2 tape'.toList))) := hrun
          rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
          simp only [cliKeygenRunCoinLogged, hrun']
          rw [kgWriterT_run_liftM_bind, pure_bind]
          simp only
          have hdir_id : cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
              (filesOf (encodeKeygenOut realPEParams r.1 r.2 tape'.toList)) = dir_u := rfl
          rw [hdir_id, hik_pk, hreg_id, hik_sk]
          dsimp only
          rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_modify_bind, st2_run_modify_bind]
          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
          obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
            hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
          have hnotmem_p : ∀ v, (u.val, v) ∉ kst₁.principals := fun v hv => by
            have : kst₁.principals.any (fun (idx, _) => idx == u.val) = true :=
              List.any_eq_true.mpr ⟨(u.val, v), hv, beq_self_eq_true u.val⟩
            rw [hany] at this; cases this
          have hfind_p_none : kst₁.principals.find? (fun (idx, _) => idx == u.val) = none := by
            rw [List.find?_eq_none]
            intro x hx heq
            have hxu : x.1 = u.val := eq_of_beq heq
            exact hnotmem_p x.2 (hxu ▸ hx)
          refine hcont _ _ _ _ _ [] ⟨rfl, ?_, ?_, hMeta, hInit, hCorr, hRev, hCons, hInsts, ?_, ?_, ?_, ?_, ?_, hM1, hM2, ?_, hM4⟩
          · dsimp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, parts]; rw [hBase]
          · dsimp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, parts]; rw [hReg]
          · exact .cons ⟨rfl, tape, rfl, rfl⟩ hDirs
          · intro u' parts' hfind
            simp only [List.find?_cons] at hfind ⊢
            by_cases hu' : u == u'
            · have heq : u = u' := eq_of_beq hu'; subst heq
              simp only [beq_self_eq_true] at hfind ⊢
              injection hfind with hp; rcases Prod.mk.inj hp with ⟨_, rfl⟩
              exact ⟨⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
            · simp only [hu'] at hfind ⊢
              have hne_val : (u.val == u'.val) = false := by
                refine beq_eq_false_iff_ne.mpr fun hv => hu' (beq_iff_eq.mpr (Fin.ext hv))
              simp only [hne_val]
              exact hPS1 u' parts' hfind
          · intro u' e' hfind
            simp only [List.find?_cons] at hfind ⊢
            by_cases hu' : u.val == u'.val
            · have heq : u = u' := Fin.ext (eq_of_beq hu'); subst heq
              simp only [beq_self_eq_true]; exact ⟨parts, rfl⟩
            · have hne : (u == u') = false := by
                refine beq_eq_false_iff_ne.mpr fun h => hu' (beq_iff_eq.mpr (congrArg Fin.val h))
              simp only [hu'] at hfind; simp only [hne]
              exact hPS2 u' e' hfind
          · intro u' j' bEntry hfind
            obtain ⟨parts', hpt, h1, h2, h3, h4, h5⟩ := hSS u' j' bEntry hfind
            have hne : (u == u') = false := by
              refine beq_eq_false_iff_ne.mpr fun h => ?_
              subst h
              obtain ⟨⟨e, hfe, _⟩, _⟩ := hPS1 u parts' hpt
              rw [hfind_p_none] at hfe; cases hfe
            refine ⟨parts', ?_, h1, h2, h3, h4, h5⟩
            simp only [List.find?_cons, hne]; exact hpt
          · intro u' j' o' oEntry hfind
            obtain ⟨parts', hpt, h1, h2⟩ := hOS u' j' o' oEntry hfind
            have hne : (u == u') = false := by
              refine beq_eq_false_iff_ne.mpr fun h => ?_
              subst h
              obtain ⟨⟨e, hfe, _⟩, _⟩ := hPS1 u parts' hpt
              rw [hfind_p_none] at hfe; cases hfe
            refine ⟨parts', ?_, h1, h2⟩
            simp only [List.find?_cons, hne]; exact hpt
          · intro sid' u' bnd' t' hmem
            simp only [List.find?_cons]
            cases u.val == u'.val
            · exact hM3 sid' u' bnd' t' hmem
            · rfl
  | genSPK u j =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      cases hany : kst₁.spkBundles.any (fun (k, _) => k == (u.val, j.val)) with
      | true =>
          simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hu : kst₁.principals.find? (fun (idx, _) => idx == u.val) with
          | none =>
              simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
          | some pe =>
              rcases pe with ⟨idx, uEntry⟩
              have hidx : idx = u.val := by simpa using List.find?_some hu
              subst hidx
              dsimp only
              rw [st2_run_get_bind, st2_run_get_bind]
              have ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
              rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hDirs (fun u' => u' == u) with
                ⟨h1, h2⟩ | ⟨⟨u₁, dir_u⟩, ⟨u₂, parts⟩, h1, h2, hpair⟩
              · simp only [h1, h2, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
              · have hu2 : u₂ = u := by simpa using List.find?_some h2
                subst u₂
                dsimp only [KgPrinPairRel] at hpair
                obtain ⟨hu1, tape, hsplit, hdir_eq⟩ := hpair
                subst u₁
                obtain ⟨⟨e_u, hfe_u, hsk_u, hsign_u, _, _⟩, _⟩ := hPS1 u parts h2
                rw [hu] at hfe_u; injection hfe_u with hfe_u; rcases Prod.mk.inj hfe_u with ⟨_, rfl⟩
                obtain ⟨hid, _, hspk_eq, hklr_eq, _⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tape
                have hspk_r := keygenPubSignedPreKey?_keygen realPEParams realXeddsaSignVec .B hn tape hspk_eq
                have hklr_r := keygenPubLastResortKyber?_keygen realPEParams realXeddsaSignVec .B hn tape hklr_eq
                have hspk_sk_r := keygenPrivSignedPreKeySk?_keygen realPEParams realXeddsaSignVec .B hn tape hspk_eq
                have hklr_sk_r := keygenPrivLastResortKyberSk?_keygen realPEParams realXeddsaSignVec .B hn tape hklr_eq
                dsimp only at hspk_r hklr_r hspk_sk_r hklr_sk_r
                rw [← hdir_eq] at hspk_r hklr_r hspk_sk_r hklr_sk_r
                have hspk_pk : toU8 (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar parts.spkSkRaw)).publicKey.bytes.toList =
                    P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.spkSkRaw)) := by
                  rw [← hsplit]; exact realPEParams_keyPairOf_pub _
                have hspk_sig : toU8 (realXeddsaSignVec (CryptoGames.Ratchet.clampScalar parts.idSkRaw)
                      (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar parts.spkSkRaw)).publicKey.bytes) parts.rSpk).toList =
                    P.sigSign uEntry.secIKAsign
                      (SignalPqxdh.encodeEC (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.spkSkRaw))))
                      (CryptoVerification.E2E.vecU8 parts.rSpk) := by
                  have hmsg : toU8 (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar parts.spkSkRaw)).publicKey.bytes) =
                      SignalPqxdh.encodeEC (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.spkSkRaw))) := by
                    unfold djbKey SignalPqxdh.encodeEC
                    simp only [toU8, List.map_cons]
                    exact congrArg (_ :: ·) (realPEParams_keyPairOf_pub _)
                  rw [hsign_u, hsk_u]
                  dsimp only [P]; rw [modelPrimsWithKeygen_sigSign]
                  have hv := vecU8_realXeddsaSignVec hP (CryptoGames.Ratchet.clampScalar parts.idSkRaw)
                    (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar parts.spkSkRaw)).publicKey.bytes) parts.rSpk
                  exact hv.trans (by rw [hmsg])
                have hkem_pair :
                    (CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).1),
                     CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).2)) =
                    P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed) := by
                  dsimp only [P]
                  rw [modelPrimsWithKeygen_kemKeyGen]
                  exact (kyber1024KemKeyGen_vecU8 parts.lrSeed).symm
                have hkem_pk : toU8 (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).1).toList =
                    (P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed)).1 := by
                  rw [← hkem_pair]; dsimp only; exact toU8_toList_eq_vecU8 _
                have hkem_sk : toU8 (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).2).toList =
                    (P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed)).2 := by
                  rw [← hkem_pair]; dsimp only; exact toU8_toList_eq_vecU8 _
                have hklr_sig : toU8 (realXeddsaSignVec (CryptoGames.Ratchet.clampScalar parts.idSkRaw)
                      (kyberKey (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).1)) parts.rLr).toList =
                    P.sigSign uEntry.secIKAsign
                      (SignalPqxdh.encodeKEM (P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed)).1)
                      (CryptoVerification.E2E.vecU8 parts.rLr) := by
                  have hmsg : toU8 (kyberKey (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).1)) =
                      SignalPqxdh.encodeKEM (P.kemKeyGen (CryptoVerification.E2E.vecU8 parts.lrSeed)).1 := by
                    unfold kyberKey SignalPqxdh.encodeKEM
                    simp only [toU8, List.map_cons]
                    exact congrArg (_ :: ·) hkem_pk
                  rw [hsign_u, hsk_u]
                  dsimp only [P]; rw [modelPrimsWithKeygen_sigSign]
                  have hv := vecU8_realXeddsaSignVec hP (CryptoGames.Ratchet.clampScalar parts.idSkRaw)
                    (kyberKey (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair parts.lrSeed.toList).1)) parts.rLr
                  exact hv.trans (by rw [hmsg])
                rw [hsplit] at hspk_r hklr_r hspk_sk_r hklr_sk_r
                rw [hspk_pk, hspk_sig] at hspk_r
                rw [hkem_pk, hklr_sig] at hklr_r
                rw [hkem_sk] at hklr_sk_r
                rw [h1, h2]; dsimp only
                rw [hspk_r, hklr_r, hspk_sk_r, hklr_sk_r]; dsimp only
                rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_modify_bind, st2_run_modify_bind]
                simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                refine hcont _ _ _ _ _ [] ⟨rfl, ?_, hReg, hMeta, hInit, ?_, ?_, ?_, hInsts, hDirs,
                  hPS1, hPS2, ?_, hOS, ?_, hM2, hM3, hM4⟩
                · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hBase]
                · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hCorr]
                · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hRev]
                · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hCons]
                · intro u' j' bEntry' hfind
                  simp only [List.find?_cons] at hfind
                  by_cases hkey : ((u.val, j.val) == (u'.val, j'.val)) = true
                  · have hpeq := eq_of_beq hkey
                    rcases Prod.mk.inj hpeq with ⟨hu', hj'⟩
                    have huf : u = u' := Fin.ext hu'; subst huf
                    have hjf : j = j' := Fin.ext hj'; subst hjf
                    simp only [beq_self_eq_true] at hfind
                    injection hfind with hf; rcases Prod.mk.inj hf with ⟨_, rfl⟩
                    refine ⟨parts, h2, rfl, rfl, by rw [hsign_u, hsk_u],
                      by dsimp only [P],
                      by rw [hsign_u, hsk_u]⟩
                  · simp only [Bool.not_eq_true] at hkey
                    rw [hkey] at hfind
                    exact hSS u' j' bEntry' hfind
                · intro u' j' pk hmem
                  unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
                  simp only [List.mem_cons] at hmem
                  simp only [List.find?_cons]
                  rcases hmem with heq | htl
                  · rcases Prod.mk.inj heq with ⟨hp1, _⟩
                    rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
                    simp
                  · cases ((u.val, j.val) == (u'.val, j'.val))
                    · exact hM1 u' j' pk htl
                    · rfl
  | genOPK u j o =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      cases hany : kst₁.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) with
      | true =>
          simp only [↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [st2_run_get_bind, st2_run_get_bind]
          have ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
            hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
          rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hDirs (fun u' => u' == u) with
            ⟨h1, h2⟩ | ⟨⟨u₁, dir_u⟩, ⟨u₂, parts⟩, h1, h2, hpair⟩
          · simp only [h1, h2, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
          · have hu2 : u₂ = u := by simpa using List.find?_some h2
            subst u₂
            dsimp only [KgPrinPairRel] at hpair
            obtain ⟨hu1, tape, hsplit, hdir_eq⟩ := hpair
            subst u₁
            obtain ⟨_, _, _, _, hopk_eq⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tape
            have hopk_pub := keygenPubOneTimePreKey?_keygen realPEParams realXeddsaSignVec .B hn tape o.isLt
            have hopk_sk := keygenPrivOneTimePreKeySk?_keygen realPEParams realXeddsaSignVec .B hn tape o.isLt
            dsimp only at hopk_pub hopk_sk
            rw [← hdir_eq, hopk_eq o, hsplit] at hopk_pub hopk_sk
            have hopk_pub' : keygenPubOneTimePreKey? dir_u (o.val + 1) =
                some (UInt32.ofNat (o.val + 1),
                  P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (parts.opkSkRaws.get o)))) :=
              hopk_pub.trans (congrArg (fun pk => some (UInt32.ofNat (o.val + 1), pk)) (realPEParams_keyPairOf_pub _))
            rw [h1, h2]; dsimp only
            rw [hopk_pub', hopk_sk]; dsimp only
            rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_modify_bind, st2_run_modify_bind]
            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
            refine hcont _ _ _ _ _ [] ⟨rfl, ?_, hReg, hMeta, hInit, ?_, ?_, ?_, hInsts, hDirs,
              hPS1, hPS2, hSS, ?_, hM1, ?_, hM3, hM4⟩
            · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hBase]
            · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hCorr]
            · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hRev]
            · simp only [CryptoVerification.E2E.keygenDrvMirror, kgModDrvMirror, hCons]
            · intro u' j' o' oEntry' hfind
              simp only [List.find?_cons] at hfind
              by_cases hkey : ((u.val, j.val, o.val) == (u'.val, j'.val, o'.val)) = true
              · have hpeq := eq_of_beq hkey
                rcases Prod.mk.inj hpeq with ⟨hu', hjo⟩
                rcases Prod.mk.inj hjo with ⟨hj', ho'⟩
                have huf : u = u' := Fin.ext hu'; subst huf
                have hjf : j = j' := Fin.ext hj'; subst hjf
                have hof : o = o' := Fin.ext ho'; subst hof
                simp only [beq_self_eq_true] at hfind
                injection hfind with hf; rcases Prod.mk.inj hf with ⟨_, rfl⟩
                exact ⟨parts, h2, rfl, rfl⟩
              · simp only [Bool.not_eq_true] at hkey
                rw [hkey] at hfind
                exact hOS u' j' o' oEntry' hfind
            · intro u' j' o' pk hmem
              unfold kgModDrvMirror CryptoVerification.E2E.bhBaseMirror at hmem
              simp only [List.mem_cons] at hmem
              simp only [List.find?_cons]
              rcases hmem with heq | htl
              · rcases Prod.mk.inj heq with ⟨hp1, _⟩
                rcases Prod.mk.inj hp1 with ⟨rfl, hjo⟩
                rcases Prod.mk.inj hjo with ⟨rfl, rfl⟩
                simp
              · cases ((u.val, j.val, o.val) == (u'.val, j'.val, o'.val))
                · exact hM2 u' j' o' pk htl
                · rfl
  | initiateOPK u i bnd =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.2.1]
      split_ifs
      · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      · rw [st2_run_bind, st2_run_bind, bind_assoc, bind_assoc]
        refine hopA1_initiate_step hRel (.sendOPK u i) u bnd _ _ fun r ds₁' kst₁' ds₂' kst₂' w hRel' hhdr => ?_
        have hkeq := hRel'.1; subst hkeq
        dsimp only
        rw [st2_run_modify_bind, st2_run_modify_bind]
        simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
        exact hcont r _ kst₁' _ kst₁' w (kgHopA1Rel_mirror_other hRel' (.initiateOPK u i bnd) r
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ hdr hq hr => by injection hq with _ _ hb; subst hb; exact hhdr hdr hr)
          (fun _ _ _ _ h _ => by cases h))
  | initiateNoOPK u i bnd =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.2.1]
      split_ifs
      · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      · rw [st2_run_bind, st2_run_bind, bind_assoc, bind_assoc]
        refine hopA1_initiate_step hRel (.sendNoOPK u i) u bnd _ _ fun r ds₁' kst₁' ds₂' kst₂' w hRel' hhdr => ?_
        have hkeq := hRel'.1; subst hkeq
        dsimp only
        rw [st2_run_modify_bind, st2_run_modify_bind]
        simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
        exact hcont r _ kst₁' _ kst₁' w (kgHopA1Rel_mirror_other hRel' (.initiateNoOPK u i bnd) r
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ h _ => by cases h)
          (fun _ _ _ hdr hq hr => by injection hq with _ _ hb; subst hb; exact hhdr hdr hr))
  | acceptOPK k j o hdr =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.2.1, hRel.2.2.2.1]
      split_ifs
      · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      · rw [st2_run_bind, st2_run_bind, bind_assoc, bind_assoc]
        refine hopA1_acceptOpk_step hRel k j o hdr _ _ fun r ds₁' kst₁' ds₂' kst₂' w hRel' => ?_
        have hkeq := hRel'.1; subst hkeq
        dsimp only
        rw [st2_run_modify_bind, st2_run_modify_bind]
        simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
        exact hcont r _ kst₁' _ kst₁' w (kgHopA1Rel_mirror_other hRel' (.acceptOPK k j o hdr) r
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
  | acceptNoOPK k j rIdx hdr =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.2.1]
      split_ifs
      · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      · rw [st2_run_bind, st2_run_bind, bind_assoc, bind_assoc]
        refine hopA1_acceptNoOpk_step hRel k j rIdx hdr _ _ fun r ds₁' kst₁' ds₂' kst₂' w hRel' => ?_
        have hkeq := hRel'.1; subst hkeq
        dsimp only
        rw [st2_run_modify_bind, st2_run_modify_bind]
        simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
        exact hcont r _ kst₁' _ kst₁' w (kgHopA1Rel_mirror_other hRel' (.acceptNoOPK k j rIdx hdr) r
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
  | roQuery secrets =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind, st2_run_lift_prob_bind, st2_run_lift_prob_bind,
        bind_assoc, bind_assoc]
      refine EvalDistEq.bind_right _ fun ⟨dk, roCache'⟩ => ?_
      rw [st2_run_lift_set_bind, st2_run_lift_set_bind]
      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont (.drKeyResp dk) ds₁ _ ds₂ _ [] (kgHopA1Rel_with_nonKeyKst hRel rfl rfl rfl)
  | corruptIK u =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_get_bind, st2_run_get_bind, hRel.2.2.2.1]
      split_ifs
      · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont .noneResp ds₁ kst₁ ds₂ kst₁ [] hRel
      · rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, bind_assoc, bind_assoc]
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases hfp : kst₁.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
            simp only [StateT.run_modify, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont .noneResp _ kst₁ _ kst₁ [] (kgHopA1Rel_mirror_other hRel (.corruptIK u) .noneResp
              (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
              (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
        | some pe =>
            simp only [StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure,
              kgWriterT_run_pure, pure_bind]
            have hrel_p : KgHopA1Rel S l ds₁
                { kst₁ with principals := kst₁.principals.map (fun (idx, e) =>
                    if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) }
                ds₂
                { kst₁ with principals := kst₁.principals.map (fun (idx, e) =>
                    if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) } := by
              obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
              refine ⟨rfl, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                ?_, ?_, hSS, hOS, hM1, hM2, ?_, hM4⟩
              · intro u' parts' hpt
                obtain ⟨⟨e, hfe, h1, h2, h3, h4⟩, hreg⟩ := hPS1 u' parts' hpt
                refine ⟨⟨if u'.val == u.val then { e with corrupted := true } else e, ?_, ?_, ?_, ?_, ?_⟩, hreg⟩
                · dsimp only
                  rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.PrincipalEntry) => { e with corrupted := true }), hfe]
                  simp only [Option.map_some]
                  split_ifs <;> rfl
                · split_ifs <;> exact h1
                · split_ifs <;> exact h2
                · split_ifs <;> exact h3
                · split_ifs <;> exact h4
              · intro u' e' hfind
                dsimp only at hfind
                rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.PrincipalEntry) => { e with corrupted := true })] at hfind
                cases hprev : kst₁.principals.find? (fun (idx, _) => idx == u'.val) with
                | none => rw [hprev] at hfind; cases hfind
                | some x =>
                    rcases x with ⟨idx, e⟩
                    rw [hprev] at hfind
                    simp only [Option.map_some, Option.some.injEq] at hfind
                    by_cases hk : (idx == u.val) = true
                    · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hfind
                      exact hPS2 u' e (hfind.1 ▸ hprev)
                    · simp only [Bool.not_eq_true] at hk; simp only [hk, Bool.false_eq_true, ↓reduceIte] at hfind
                      exact hPS2 u' e ((Prod.mk.inj hfind).1 ▸ hprev)
              · intro sid' u' bnd' t' hmem
                dsimp only
                rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.PrincipalEntry) => { e with corrupted := true }), Option.isSome_map]
                exact hM3 sid' u' bnd' t' hmem
            exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hrel_p (.corruptIK u) _
              (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
              (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
  | revealSessionKey sid =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, bind_assoc, bind_assoc]
      unfold SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases kst₁.sessions.find? (fun e => e.sid == sid) with
      | some e =>
          dsimp only
          cases e.tested with
          | true =>
              simp only [↓reduceIte, StateT.run_modify, StateT.run_pure,
                kgWriterT_run_pure, pure_bind]
              exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hRel
                (.revealSessionKey sid) _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
                (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_modify, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              refine hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other ?_
                (.revealSessionKey sid) _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
                (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
              exact kgHopA1Rel_with_nonKeyKst hRel rfl rfl rfl
      | none =>
          dsimp only
          cases kst₁.respSessions.find? (fun r => r.sid == sid) with
          | none =>
              simp only [StateT.run_modify, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hRel (.revealSessionKey sid) _
                (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
                (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
          | some r =>
              dsimp only
              cases r.tested with
              | true =>
                  simp only [↓reduceIte, StateT.run_modify, StateT.run_pure,
                    kgWriterT_run_pure, pure_bind]
                  exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hRel
                    (.revealSessionKey sid) _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
                    (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                    StateT.run_modify, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                  refine hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other ?_
                    (.revealSessionKey sid) _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
                    (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
                  exact kgHopA1Rel_with_nonKeyKst hRel rfl rfl rfl
  | revealSpkSk u j =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, bind_assoc, bind_assoc]
      unfold SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases kst₁.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
      | none =>
          simp only [StateT.run_modify, StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hRel (.revealSpkSk u j) _
            (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
      | some be =>
          simp only [StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure,
            kgWriterT_run_pure, pure_bind]
          have hrel_s : KgHopA1Rel S l ds₁
              { kst₁ with spkBundles := kst₁.spkBundles.map (fun (idx, b) =>
                  if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) }
              ds₂
              { kst₁ with spkBundles := kst₁.spkBundles.map (fun (idx, b) =>
                  if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) } := by
            obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
              hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
            refine ⟨rfl, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
              hPS1, hPS2, ?_, hOS, ?_, hM2, hM3, hM4⟩
            · intro u' j' bEntry' hfind
              dsimp only at hfind
              rw [list_find?_map_if_val (g := fun (b : SignalPqxdh.SpkBundleEntry) => { b with revealed := true })] at hfind
              cases hprev : kst₁.spkBundles.find? (fun (idx, _) => idx == (u'.val, j'.val)) with
              | none => rw [hprev] at hfind; cases hfind
              | some x =>
                  rcases x with ⟨idx, b⟩
                  rw [hprev] at hfind
                  simp only [Option.map_some, Option.some.injEq] at hfind
                  by_cases hk : (idx == (u.val, j.val)) = true
                  · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hfind
                    obtain ⟨rfl, hEq⟩ := hfind
                    subst bEntry'
                    obtain ⟨parts, hpt, h1, h2, h3, h4, h5⟩ := hSS u' j' b hprev
                    exact ⟨parts, hpt, h1, h2, h3, h4, h5⟩
                  · simp only [Bool.not_eq_true] at hk; simp only [hk, Bool.false_eq_true, ↓reduceIte] at hfind
                    obtain ⟨rfl, hEq⟩ := Prod.mk.inj hfind
                    subst bEntry'
                    exact hSS u' j' b hprev
            · intro u' j' pk hmem
              dsimp only
              rw [list_find?_map_if_val (g := fun (b : SignalPqxdh.SpkBundleEntry) => { b with revealed := true }), Option.isSome_map]
              exact hM1 u' j' pk hmem
          exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hrel_s (.revealSpkSk u j) _
            (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
  | registerKey sk =>
      dsimp only [cliDrvKeygenKiM, kgModDrvKeygenKiM]
      rw [st2_run_lift_liftStateT_bind, st2_run_lift_liftStateT_bind, bind_assoc, bind_assoc]
      unfold SignalPqxdh.pqxdhKeyIndImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases SignalPqxdh.registerAdvKey P kst₁.advKeys sk with
      | none =>
          dsimp only
          simp only [StateT.run_modify, StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other hRel (.registerKey sk) _
            (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))
      | some pkAdv =>
          rcases pkAdv with ⟨pk, advKeys'⟩
          dsimp only
          simp only [StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure,
            kgWriterT_run_pure, pure_bind]
          exact hcont _ _ _ _ _ [] (kgHopA1Rel_mirror_other
            (kgHopA1Rel_with_nonKeyKst hRel (kst' := { kst₁ with advKeys := advKeys' }) rfl rfl rfl)
            (.registerKey sk) _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h _ => by cases h) (fun _ _ _ _ h _ => by cases h))

private theorem hopA1_start_step {S : SignalPqxdh.Setup} {l : Nat}
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    {run₀ : CliRun}
    {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (mode : BHDrvMode S)
    {ds₁ : KeygenCliDriverState S l} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S l} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S l ds₁ kst₁ ds₂ kst₂)
    (sid : SignalPqxdh.SessionId S)
    {β : Type}
    (cont₁ : (((Option Nat × KeygenCliDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : (((Option Nat × KgModDriverState S l) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S l ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((cliDrvKeygenStartM S l P (cliKeygenRunCoinLogged run₀) mode sid).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((kgModDrvKeygenStartM S l X realPEParams P mode sid).run ds₂).run kst₂).run >>= cont₂) := by
  intro P
  have hKstEq : kst₁ = kst₂ := hRel.1
  subst hKstEq
  have hn : S.N_opk ≤ 100 := hSetup.2.2
  have hNrecv : S.N_recv = 1 := hSetup.2.1
  unfold cliDrvKeygenStartM kgModDrvKeygenStartM
  rw [st2_run_get_bind, st2_run_get_bind, kgHopA1Rel_guard_eq hRel sid]
  cases hguard : kgModDrvGuard ds₂ sid with
  | none =>
      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
  | some gval =>
      rcases gval with ⟨hdr, bnd, u_resp, j_resp⟩
      dsimp only
      -- Extract guard facts from `kgModDrvGuard ds₂ sid = some (hdr, bnd, u_resp, j_resp)`
      have hguard_facts :
          hdr.pqspkId = 1 ∧
          hdr.opkId? = bnd.opkB?.map Prod.fst ∧
          (∃ pk, ((u_resp, j_resp), pk) ∈ ds₂.bundles) ∧
          CryptoVerification.E2E.keygenBaseOpkOk ds₂.toModelDriverBase u_resp j_resp bnd = true := by
        unfold kgModDrvGuard at hguard
        cases h1 : ds₂.insts.any (fun bi => bi.sid == sid)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hguard
          cases hsnd : ds₂.sends.find? (fun (s, _, _) => s == sid) with
          | none => rw [hsnd] at hguard; cases hguard
          | some se =>
              rcases se with ⟨s0, bnd0, hdr0⟩
              rw [hsnd] at hguard; dsimp only at hguard
              cases h2 : ds₂.insts.any (fun bi => bi.hdr.ekAPk == hdr0.ekAPk)
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hguard
                cases hbnd : ds₂.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
                    spkB == bnd0.spkB && pqspkB == bnd0.pqspkB &&
                    hdr0.spkId == UInt32.ofNat (j.val + 1) &&
                    hdr0.pqspkId == UInt32.ofNat (j.val + 1)) with
                | none => rw [hbnd] at hguard; cases hguard
                | some be =>
                    rcases be with ⟨⟨u0, j0⟩, pk0⟩
                    rw [hbnd] at hguard; dsimp only at hguard
                    cases h3 : (ds₂.prins.any (fun (u', pk) => u' == u0 && pk == bnd0.ikB) &&
                        CryptoVerification.E2E.keygenBaseOpkOk ds₂.toModelDriverBase u0 j0 bnd0 &&
                        CryptoVerification.E2E.keygenOpkAvailable ds₂.instMeta ds₂.consumedOpks u0 j0 bnd0 &&
                        (bnd0.opkB?.isSome || !ds₂.corrPrins.contains u0))
                    · rw [h3] at hguard; simp at hguard
                    · rw [h3] at hguard
                      simp only [↓reduceIte, Option.some.injEq] at hguard
                      rcases Prod.mk.inj hguard with ⟨rfl, hrest⟩
                      rcases Prod.mk.inj hrest with ⟨rfl, huj⟩
                      rcases Prod.mk.inj huj with ⟨rfl, rfl⟩
                      have hsat := List.find?_some hbnd
                      simp only [Bool.and_eq_true, beq_iff_eq] at hsat h3
                      have hj0 : j0.val = 0 := by omega
                      refine ⟨by rw [hsat.2, hj0]; rfl,
                        hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s0 bnd0 hdr0 (List.mem_of_find?_eq_some hsnd),
                        ⟨pk0, List.mem_of_find?_eq_some hbnd⟩, h3.1.1.2⟩
              · simp [h2] at hguard
        · simp [h1] at hguard
      obtain ⟨hkpk1, hhdr_opk, ⟨pk_b, hmem_bnd⟩, hopk_ok⟩ := hguard_facts
      -- Evaluate `testSession` (deterministic `StateT` step)
      have hts_pres : ∀ (st : SignalPqxdh.KeyIndState S),
          ∃ r₁ st₁, ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st) = pure (r₁, st₁) ∧
            st₁.principals = st.principals ∧ st₁.spkBundles = st.spkBundles ∧ st₁.opkEntries = st.opkEntries := by
        intro st
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases ht : (!SignalPqxdh.isKeyIndSessionTestable st sid)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases st.sessions.find? (fun e => e.sid == sid) with
          | some e =>
              exact ⟨.drKeyResp (if st.secb then e.drKeyReal else e.drKeyRand),
                { st with sessions := st.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) },
                by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                rfl, rfl, rfl⟩
          | none =>
              cases st.respSessions.find? (fun r => r.sid == sid) with
              | none => exact ⟨.noneResp, st, rfl, rfl, rfl, rfl⟩
              | some r =>
                  exact ⟨.drKeyResp (if st.secb then r.drKeyReal else r.drKeyRand),
                    { st with respSessions := st.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x) },
                    by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                    rfl, rfl, rfl⟩
        · simp only [↓reduceIte]; exact ⟨.noneResp, st, rfl, rfl, rfl, rfl⟩
      rw [st2_run_lift_get_bind, st2_run_lift_get_bind]
      obtain ⟨r₁, st1, hts_eq, hts_p, hts_s, hts_o⟩ := hts_pres kst₁
      rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, hts_eq, pure_bind, pure_bind]
      cases r₁
      all_goals
        try (simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel)
      ·
          dsimp only
          have hrspk_pres :
              ∃ r₂ st2, ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1) = pure (r₂, st2) ∧
                st2.principals = st1.principals ∧
                st2.spkBundles = (match st1.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
                  | none => st1.spkBundles
                  | some _ => st1.spkBundles.map (fun (idx, b) =>
                      if idx == (u_resp.val, j_resp.val) then (idx, { b with revealed := true }) else (idx, b))) ∧
                st2.opkEntries = st1.opkEntries := by
            unfold SignalPqxdh.pqxdhKeyIndImpl
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            cases hfb : st1.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
            | none => exact ⟨.noneResp, st1, rfl, rfl, rfl, rfl⟩
            | some be =>
                exact ⟨.spkSkResp be.2.spkSk,
                  { st1 with spkBundles := st1.spkBundles.map (fun (idx, b) =>
                      if idx == (u_resp.val, j_resp.val) then (idx, { b with revealed := true }) else (idx, b)) },
                  by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                  rfl, rfl, rfl⟩
          obtain ⟨r₂, st, hrspk_eq, hr_p, hr_s, hr_o⟩ := hrspk_pres
          rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, hrspk_eq, pure_bind, pure_bind]
          cases r₂
          all_goals
            try (simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel)
          ·
              rename_i spkSk
              dsimp only
              -- `KgHopA1Rel` holds at `st` (only `tested` and `revealed` flipped)
              have hRel_st : KgHopA1Rel S l ds₁ st ds₂ st := by
                have hRel1 := kgHopA1Rel_with_nonKeyKst hRel hts_p hts_s hts_o
                cases hfb : st1.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
                | none =>
                    rw [hfb] at hr_s
                    exact kgHopA1Rel_with_nonKeyKst hRel1 hr_p hr_s hr_o
                | some be =>
                    rw [hfb] at hr_s
                    obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                      hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel1
                    refine ⟨rfl, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                      by rw [hr_p]; exact hPS1, by rw [hr_p]; exact hPS2, ?_,
                      by rw [hr_o]; exact hOS, ?_, by rw [hr_o]; exact hM2,
                      by rw [hr_p]; exact hM3, hM4⟩
                    · intro u' j' bEntry' hfind
                      rw [hr_s] at hfind
                      rw [list_find?_map_if_val (g := fun (b : SignalPqxdh.SpkBundleEntry) => { b with revealed := true })] at hfind
                      cases hprev : st1.spkBundles.find? (fun (idx, _) => idx == (u'.val, j'.val)) with
                      | none => rw [hprev] at hfind; cases hfind
                      | some x =>
                          rcases x with ⟨idx, b⟩
                          rw [hprev] at hfind
                          simp only [Option.map_some, Option.some.injEq] at hfind
                          by_cases hk : (idx == (u_resp.val, j_resp.val)) = true
                          · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hfind
                            obtain ⟨rfl, hEq⟩ := hfind
                            subst bEntry'
                            obtain ⟨parts, hpt, h1, h2, h3, h4, h5⟩ := hSS u' j' b hprev
                            exact ⟨parts, hpt, h1, h2, h3, h4, h5⟩
                          · simp only [Bool.not_eq_true] at hk; simp only [hk, Bool.false_eq_true, ↓reduceIte] at hfind
                            obtain ⟨rfl, hEq⟩ := Prod.mk.inj hfind
                            subst bEntry'
                            exact hSS u' j' b hprev
                    · intro u' j' pk hmem
                      rw [hr_s, list_find?_map_if_val (g := fun (b : SignalPqxdh.SpkBundleEntry) => { b with revealed := true }), Option.isSome_map]
                      exact hM1 u' j' pk hmem
              rw [st2_run_lift_prob_bind, st2_run_lift_prob_bind, bind_assoc, bind_assoc]
              refine EvalDistEq.bind_right _ fun t_dr => ?_
              obtain ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel_st
              rw [hInit]
              cases hit : ds₂.initTapes.find? (fun (s, _, _, _) => s == sid) with
              | none =>
                  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                  exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
              | some it =>
                  rcases it with ⟨s_it, u_init, bnd_it, t_init⟩
                  dsimp only
                  -- All principal, SPK, regId, dir lookups succeed simultaneously!
                  have hInitP_isSome := hM3 s_it u_init bnd_it t_init (List.mem_of_find?_eq_some hit)
                  cases hInitP : st.principals.find? (fun (idx, _) => idx == u_init.val) with
                  | none => rw [hInitP] at hInitP_isSome; cases hInitP_isSome
                  | some peA =>
                      rcases peA with ⟨idxA, initPrinEntry⟩
                      have hidxA : idxA = u_init.val := by simpa using List.find?_some hInitP
                      subst hidxA
                      obtain ⟨partsA, hptA⟩ := hPS2 u_init initPrinEntry hInitP
                      obtain ⟨⟨eA', hfeA', hskA, hsignA, hpkA, _⟩, hregA⟩ := hPS1 u_init partsA hptA
                      rw [hInitP] at hfeA'; injection hfeA' with hfeA'; rcases Prod.mk.inj hfeA' with ⟨_, rfl⟩
                      have hRespSpk_isSome := hM1 u_resp j_resp pk_b hmem_bnd
                      cases hRespSpk : st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
                      | none => rw [hRespSpk] at hRespSpk_isSome; cases hRespSpk_isSome
                      | some beB =>
                          rcases beB with ⟨idxB, respSpkEntry⟩
                          have hidxB : idxB = (u_resp.val, j_resp.val) := by simpa using List.find?_some hRespSpk
                          subst hidxB
                          obtain ⟨partsB, hptB, hspkSkB, hspkPkB, hspkSigB, hkemB, hklrSigB⟩ :=
                            hSS u_resp j_resp respSpkEntry hRespSpk
                          obtain ⟨⟨respPrinEntry, hRespP, hskB, hsignB, hpkB, _⟩, hregB⟩ := hPS1 u_resp partsB hptB
                          -- Obtain paired `dirA_raw` and `dirB_raw` and tapes `tA`, `tB`
                          rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hDirs (fun u' => u' == u_init) with
                            ⟨_, h2⟩ | ⟨⟨uA1, dirA_raw⟩, ⟨uA2, partsA'⟩, hdirA_f, hptA', hpairA⟩
                          · rw [hptA] at h2; cases h2
                          · rw [hptA] at hptA'; injection hptA' with hptA'; rcases Prod.mk.inj hptA' with ⟨rfl, rfl⟩
                            dsimp only [KgPrinPairRel] at hpairA
                            obtain ⟨huA1, tA, hsplitA, hdirA_eq⟩ := hpairA; subst uA1
                            rcases list_forall₂_find?_key (fun _ _ hr => hr.1) hDirs (fun u' => u' == u_resp) with
                              ⟨_, h2⟩ | ⟨⟨uB1, dirB_raw⟩, ⟨uB2, partsB'⟩, hdirB_f, hptB', hpairB⟩
                            · rw [hptB] at h2; cases h2
                            · rw [hptB] at hptB'; injection hptB' with hptB'; rcases Prod.mk.inj hptB' with ⟨rfl, rfl⟩
                              dsimp only [KgPrinPairRel] at hpairB
                              obtain ⟨huB1, tB, hsplitB, hdirB_eq⟩ := hpairB; subst uB1
                              obtain ⟨hidA, hregA_m, _, _, _⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tA
                              obtain ⟨hidB, hregB_m, hspkB_m, hklrB_m, hopkB_m⟩ := pqKeygenModel_fields_from_parts .B S.N_opk tB
                              -- Resolve `ikA_pubFile`, `ikB_pubFile`, `spkPubU8`, `opkEntry?`, `bundleFiles`
                              have hikA_file : keygenDirLookup dirA_raw publicIdentityKeyFile =
                                  some (djbKey (u8Vec 32 initPrinEntry.ikAPk)) := by
                                rw [hdirA_eq, keygenDirLookup_pubId_keygen realPEParams realXeddsaSignVec .B hn tA, hidA, hsplitA]
                                congr 2
                                rw [hpkA, hskA, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]
                              have hikB_file : keygenDirLookup dirB_raw publicIdentityKeyFile =
                                  some (djbKey (u8Vec 32 respPrinEntry.ikAPk)) := by
                                rw [hdirB_eq, keygenDirLookup_pubId_keygen realPEParams realXeddsaSignVec .B hn tB, hidB, hsplitB]
                                congr 2
                                rw [hpkB, hskB, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]
                              have hspkB_read : keygenPubSignedPreKey? dirB_raw =
                                  some (1, respSpkEntry.spkPk, respSpkEntry.spkSig) := by
                                have hsp_r := keygenPubSignedPreKey?_keygen realPEParams realXeddsaSignVec .B hn tB hspkB_m
                                dsimp only at hsp_r
                                rw [hdirB_eq, hsp_r, hsplitB]
                                have hpk_eq : toU8 (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw)).publicKey.bytes.toList =
                                    respSpkEntry.spkPk := by
                                  rw [hspkPkB, hspkSkB]; exact realPEParams_keyPairOf_pub _
                                rw [hpk_eq]
                                refine congrArg (fun sig => some (1, respSpkEntry.spkPk, sig)) ?_
                                have hmsg : toU8 (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw)).publicKey.bytes) =
                                    SignalPqxdh.encodeEC (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw))) := by
                                  unfold djbKey SignalPqxdh.encodeEC; simp only [toU8, List.map_cons]
                                  exact congrArg (_ :: ·) (realPEParams_keyPairOf_pub _)
                                rw [hspkSigB, hspkPkB, hspkSkB, modelPrimsWithKeygen_sigSign]
                                have hv := vecU8_realXeddsaSignVec hP (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                  (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw)).publicKey.bytes) partsB.rSpk
                                exact hv.trans (by rw [hmsg])
                              -- Resolve `opkIdx? : Option (Fin S.N_opk)` matching BOTH `copyPublicBundle` and `opkEntry?`
                              have hopk_resolved :
                                  ∃ (opkIdx? : Option (Fin S.N_opk)) (opkOpt : Option (UInt32 × SignalPqxdh.OpkEntry)),
                                    hdr.opkId? = opkIdx?.map (fun o => UInt32.ofNat (o.val + 1)) ∧
                                    (∀ id, hdr.opkId? = some id → (id.toNat == 0) = false) ∧
                                    (match hdr.opkId? with
                                     | none => some none
                                     | some opkId =>
                                         match st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
                                         | some (_, oe) => some (some (opkId, oe))
                                         | none => none) = some opkOpt ∧
                                    opkIdx?.map (fun o =>
                                      let opkSk := CryptoGames.Ratchet.clampScalar
                                        (CryptoGames.MLKEM.toByteVec 32 ((tB.toList.drop (452 + 352 * o.val)).take 32))
                                      (BitVec.ofNat 32 (o.val + 1), (keyPairOf realPEParams.C opkSk).publicKey.bytes)) =
                                    opkOpt.map (fun (id, oe) => (id.toBitVec, u8Vec 32 oe.opkPk)) ∧
                                    (∀ id, hdr.opkId? = some id →
                                      List.lookup id.toBitVec (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB).1.oneTime =
                                      List.lookup id.toBitVec (match opkOpt with
                                        | some (id', oe) => [(id'.toBitVec, some (u8Vec 32 oe.opkSk))]
                                        | none => [])) := by
                                cases hbo : bnd.opkB? with
                                | none =>
                                    rw [hbo] at hhdr_opk
                                    refine ⟨none, none, by simpa using hhdr_opk,
                                      (fun _ h => by rw [hhdr_opk] at h; cases h),
                                      by simp [hhdr_opk], rfl,
                                      (fun _ h => by rw [hhdr_opk] at h; cases h)⟩
                                | some ik =>
                                    rcases ik with ⟨opkId, opkPk⟩
                                    rw [hbo] at hhdr_opk
                                    unfold CryptoVerification.E2E.keygenBaseOpkOk at hopk_ok
                                    simp only [hbo, List.any_eq_true] at hopk_ok
                                    rcases hopk_ok with ⟨⟨⟨u', j', o⟩, pk'⟩, hmem_o, hcond⟩
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                    obtain ⟨⟨⟨⟨hu', hj'⟩, hid_eq⟩, htonat⟩, _⟩ := hcond
                                    subst u'; subst j'
                                    have ho_isSome := hM2 u_resp j_resp o pk' hmem_o
                                    cases hfo : st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, o.val)) with
                                    | none => rw [hfo] at ho_isSome; cases ho_isSome
                                    | some oePair =>
                                        rcases oePair with ⟨idxO, oe⟩
                                        have hidxO : idxO = (u_resp.val, j_resp.val, o.val) := by simpa using List.find?_some hfo
                                        subst hidxO
                                        obtain ⟨partsO, hptO, hosk, hopk⟩ := hOS u_resp j_resp o oe hfo
                                        rw [hptB] at hptO; injection hptO with hptO; rcases Prod.mk.inj hptO with ⟨_, rfl⟩
                                        have hsub : opkId.toNat - 1 = o.val := by omega
                                        have hbv : opkId.toBitVec = BitVec.ofNat 32 (o.val + 1) := by
                                          rw [← hid_eq]; rfl
                                        refine ⟨some o, some (opkId, oe), ?_, ?_, ?_, ?_, ?_⟩
                                        · rw [hhdr_opk, ← hid_eq]; rfl
                                        · intro id' hid'
                                          rw [hhdr_opk] at hid'; injection hid' with hid'; subst hid'
                                          exact beq_eq_false_iff_ne.mpr (by rw [← htonat]; exact Nat.succ_ne_zero o.val)
                                        · simp only [hhdr_opk, Option.map_some, hsub, hfo]
                                        · simp only [Option.map_some, hbv]
                                          congr 2
                                          rw [hopkB_m o, hsplitB, hopk, hosk, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]
                                        · intro id' hid'
                                          rw [hhdr_opk] at hid'; injection hid' with hid'; subst hid'
                                          dsimp only
                                          rw [hbv, lookup_oneTime_keygen realPEParams realXeddsaSignVec .B hn tB o,
                                            hopkB_m o, hsplitB]
                                          have hlu : List.lookup (BitVec.ofNat 32 (o.val + 1))
                                              [(BitVec.ofNat 32 (o.val + 1), some (u8Vec 32 oe.opkSk))] =
                                              some (some (u8Vec 32 oe.opkSk)) := by
                                            simp only [List.lookup, beq_self_eq_true]
                                          rw [hlu, hosk, u8Vec_vecU8]
                              obtain ⟨opkIdx?, opkOpt, hhdr_map, hhdr_nz, hopk_match, hopk_bundle, hopk_lookup⟩ := hopk_resolved
                              -- Helper facts for Bob's KEM pair & XEdDSA signatures
                              have hkpB :
                                  (CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).1),
                                   CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).2)) =
                                  (respSpkEntry.pqspkPk, respSpkEntry.pqspkSk) := by
                                rw [hkemB]
                                rw [modelPrimsWithKeygen_kemKeyGen]
                                exact (kyber1024KemKeyGen_vecU8 partsB.lrSeed).symm
                              have hspkSigB_vec :
                                  realXeddsaSignVec (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                    (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw)).publicKey.bytes) partsB.rSpk =
                                  u8Vec 64 respSpkEntry.spkSig := by
                                rw [hspkSigB, hspkPkB, hspkSkB]
                                have hv := vecU8_realXeddsaSignVec hP (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                  (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw)).publicKey.bytes) partsB.rSpk
                                have hsig_m : P.sigSign (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar partsB.idSkRaw))
                                    (SignalPqxdh.encodeEC (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw))))
                                    (CryptoVerification.E2E.vecU8 partsB.rSpk) =
                                    CryptoVerification.E2E.vecU8 (realXeddsaSignVec (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                      (djbKey (keyPairOf realPEParams.C (CryptoGames.Ratchet.clampScalar partsB.spkSkRaw)).publicKey.bytes) partsB.rSpk) := by
                                  dsimp only [P]; rw [modelPrimsWithKeygen_sigSign, hv]
                                  exact congrArg (fun m => CryptoGames.XEdDSA.realXeddsaSign _ m _) (by
                                    unfold djbKey SignalPqxdh.encodeEC; simp only [toU8, List.map_cons]
                                    exact congrArg (_ :: ·) (realPEParams_keyPairOf_pub _).symm)
                                rw [hsig_m, u8Vec_vecU8]
                              have hklrSigB_vec :
                                  realXeddsaSignVec (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                    (kyberKey (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).1)) partsB.rLr =
                                  u8Vec 64 respSpkEntry.pqspkSig := by
                                rw [hklrSigB, ← (Prod.mk.inj hkpB).1]
                                have hv := vecU8_realXeddsaSignVec hP (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                  (kyberKey (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).1)) partsB.rLr
                                have hsig_m : P.sigSign (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar partsB.idSkRaw))
                                    (SignalPqxdh.encodeKEM (CryptoVerification.E2E.vecU8 (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).1)))
                                    (CryptoVerification.E2E.vecU8 partsB.rLr) =
                                    CryptoVerification.E2E.vecU8 (realXeddsaSignVec (CryptoGames.Ratchet.clampScalar partsB.idSkRaw)
                                      (kyberKey (CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).1)) partsB.rLr) := by
                                  dsimp only [P]; rw [modelPrimsWithKeygen_sigSign, hv]; rfl
                                rw [hsig_m, u8Vec_vecU8]
                              -- Build `b_copy` and match `copyPublicBundle`
                              let b_copy : PreKeyBundleFields :=
                                { idPub := u8Vec 32 respPrinEntry.ikAPk
                                  regId := CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList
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
                                have hcp := copyPublicBundle_keygen_eq_publicBundleOf realPEParams realXeddsaSignVec
                                  .B hn tB hspkB_m hklrB_m opkIdx?
                                dsimp only at hcp
                                rw [hcp]
                                congr 2; congr 1
                                dsimp only [b_copy]
                                simp only [PreKeyBundleFields.mk.injEq]
                                refine ⟨?_, hopk_bundle, trivial, ?_, ?_, trivial, ?_, ?_, ?_⟩
                                · rw [hregB_m, hsplitB]
                                · rw [hsplitB, hspkPkB, hspkSkB, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]
                                · rw [hsplitB]; exact hspkSigB_vec
                                · rw [hsplitB, ← (Prod.mk.inj hkpB).1, u8Vec_vecU8]
                                · rw [hsplitB]; exact hklrSigB_vec
                                · rw [hidB, hsplitB, hpkB, hskB, ← realPEParams_keyPairOf_pub, u8Vec_vecU8]
                              -- Build `KeygenDirInv` for `dirA_init` and `dirB_init`
                              let rA := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tA
                              let rB := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB
                              have hInvA0 := keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hn tA
                              have hInvB0 := keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hn tB
                              dsimp only at hInvA0 hInvB0
                              rw [← hdirA_eq] at hInvA0
                              rw [← hdirB_eq] at hInvB0
                              have hdirA_all : ∀ f ∈ dirA_raw, f.1 ∈ cliKeygenAllPaths S.N_opk := by
                                intro f hf; rw [hdirA_eq] at hf
                                unfold cliKeygenReadBack at hf
                                rcases List.mem_filterMap.mp hf with ⟨p, hp, hmap⟩
                                cases hfs : filesOf _ p <;> rw [hfs] at hmap
                                · cases hmap
                                · injection hmap with hmap; subst hmap; exact hp
                              have hInvA := keygenDirInv_dirA_init hInvA0 rfl rfl hdirA_all
                                (u8Vec 32 respPrinEntry.ikAPk)
                              have hInvB := keygenDirInv_dirB_init hInvB0 rfl rfl
                                (u8Vec 32 initPrinEntry.ikAPk)
                              let stA_pre : PqParty := { rA.1 with party := .A, peerId := some ⟨⟨u8Vec 32 respPrinEntry.ikAPk⟩⟩ }
                              let stA_min : PqParty :=
                                { party := .A
                                  me := ⟨u8Vec 32 initPrinEntry.secIKA0, CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList⟩
                                  peerId := some ⟨⟨u8Vec 32 respPrinEntry.ikAPk⟩⟩
                                  session := none, signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }
                              have hmeA : stA_pre.me = stA_min.me := by
                                have h1 : rA.1.me.idPriv = u8Vec 32 initPrinEntry.secIKA0 := by
                                  rw [hidA, hsplitA, hskA, u8Vec_vecU8]
                                have h2 : rA.1.me.regId = CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList := by
                                  rw [hregA_m, hsplitA]
                                dsimp only [stA_pre, stA_min]
                                cases hme : rA.1.me
                                rw [hme] at h1 h2
                                cases h1; cases h2; rfl
                              have hinit_eq := cliKeygenInitM_eq_kgModInit (X := X) (hdr := hdr) hn hSpec hDir hInvA rfl
                                (by change CryptoVerification.SignalSession.lastResortUses rA.1 ≤ 1; rw [lastResortUses_pqKeygenModel]; omega)
                                (by change rA.1.kyberLastResort.length ≤ 1; unfold rA pqKeygenModel; simp)
                                rfl hmeA rfl b_copy (appendInitiateTape t_init t_dr)
                              -- Build `KgPartyRel` for Bob's initial state `stB0`
                              let stB_pre : PqParty := { rB.1 with peerId := some ⟨⟨u8Vec 32 initPrinEntry.ikAPk⟩⟩ }
                              let stB_min : PqParty :=
                                { party := .B
                                  me := ⟨u8Vec 32 respPrinEntry.secIKA0, CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList⟩
                                  peerId := some ⟨⟨u8Vec 32 initPrinEntry.ikAPk⟩⟩
                                  session := none
                                  signed := [(1#32, ⟨u8Vec 32 respSpkEntry.spkSk, u8Vec 64 respSpkEntry.spkSig, 0#64⟩)]
                                  oneTime := match opkOpt with
                                    | some (id, oe) => [(id.toBitVec, some (u8Vec 32 oe.opkSk))]
                                    | none => []
                                  kyberOneTime := []
                                  kyberLastResort := [(1#32, ⟨u8Vec 1568 respSpkEntry.pqspkPk, u8Vec 3168 respSpkEntry.pqspkSk,
                                    u8Vec 64 respSpkEntry.pqspkSig, 0#64⟩, [])] }
                              have hcoreB : PqPartyCoreEq hdr stB_pre stB_min := by
                                refine ⟨rfl, ?_, rfl, rfl, fun _ _ => ⟨?_, ?_, lookup_kyberOneTime_one_keygen realPEParams realXeddsaSignVec .B hn tB, rfl, fun id hid => by cases opkOpt <;> exact hopk_lookup id hid⟩⟩
                                · have h1 : rB.1.me.idPriv = u8Vec 32 respPrinEntry.secIKA0 := by
                                    rw [hidB, hsplitB, hskB, u8Vec_vecU8]
                                  have h2 : rB.1.me.regId = CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList := by
                                    rw [hregB_m, hsplitB]
                                  dsimp only [stB_pre, stB_min]
                                  cases hme : rB.1.me
                                  rw [hme] at h1 h2
                                  cases h1; cases h2; rfl
                                · dsimp only [stB_pre, stB_min, rB]
                                  rw [hspkB_m, hsplitB]
                                  have hsk' : CryptoGames.Ratchet.clampScalar partsB.spkSkRaw = u8Vec 32 respSpkEntry.spkSk := by
                                    rw [hspkSkB, u8Vec_vecU8]
                                  rw [hspkSigB_vec, hsk']
                                · dsimp only [stB_pre, stB_min, rB]
                                  rw [hklrB_m, hsplitB]
                                  have hpk' : CryptoGames.MLKEM.toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).1 =
                                      u8Vec 1568 respSpkEntry.pqspkPk := by
                                    rw [← (Prod.mk.inj hkpB).1, u8Vec_vecU8]
                                  have hsk' : CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair partsB.lrSeed.toList).2 =
                                      u8Vec 3168 respSpkEntry.pqspkSk := by
                                    rw [← (Prod.mk.inj hkpB).2, u8Vec_vecU8]
                                  rw [hklrSigB_vec, hpk', hsk']
                              have hRelB : KgPartyRel S.N_opk hdr .B
                                  { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                    paths := cliKeygenPartyPaths .B S.N_opk
                                    dir := dirB_raw ++ [(identityFile (partyAddressName .A), djbKey (u8Vec 32 initPrinEntry.ikAPk))] }
                                  { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                    pq := stB_min } :=
                                ⟨rfl, rfl, rfl, stB_pre, hInvB,
                                  by change CryptoVerification.SignalSession.lastResortUses rB.1 ≤ 1; rw [lastResortUses_pqKeygenModel]; omega,
                                  by change rB.1.kyberLastResort.length ≤ 1; rw [hklrB_m]; simp,
                                  hcoreB, ⟨rfl, rfl, rfl, lastResortUses_pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB⟩⟩
                              -- Substitute all lookups into LHS and RHS
                              rw [hReg]
                              simp only [hdirA_f, hdirB_f, hregA, hregB, hikA_file, hikB_file,
                                hspkB_read, hcopy_eq, hRespP]
                              have hRel_st_after : ∀ (opkId : UInt32),
                                  (opkId.toNat == 0) = false →
                                  let st' : SignalPqxdh.KeyIndState S :=
                                    { st with opkEntries := st.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
                                        if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                                          (idx, { e with consumed := true })
                                        else (idx, e)) }
                                  (∀ (u' : Fin S.N_id) (j' : Fin S.N_recv) (o' : Fin S.N_opk) oEntry',
                                    st'.opkEntries.find? (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) =
                                      some ((u'.val, j'.val, o'.val), oEntry') →
                                    ∃ parts, ds₂.prinTapes.find? (fun (u'', _) => u'' == u') = some (u', parts) ∧
                                      oEntry'.opkSk =
                                        CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (parts.opkSkRaws.get o')) ∧
                                      oEntry'.opkPk = P.x25519Base oEntry'.opkSk) ∧
                                  (∀ (u' : Fin S.N_id) (j' : Fin S.N_recv) (o' : Fin S.N_opk) pk,
                                    ((u', j', o'), pk) ∈ ds₂.opks →
                                    (st'.opkEntries.find? (fun (idx, _) => idx == (u'.val, j'.val, o'.val))).isSome) := by
                                intro opkId _
                                refine ⟨?_, ?_⟩
                                · intro u' j' o' oEntry' hfind
                                  dsimp only at hfind
                                  rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.OpkEntry) => { e with consumed := true })] at hfind
                                  cases hprev : st.opkEntries.find? (fun (idx, _) => idx == (u'.val, j'.val, o'.val)) with
                                  | none => rw [hprev] at hfind; cases hfind
                                  | some x =>
                                      rcases x with ⟨idx, e⟩
                                      rw [hprev] at hfind
                                      simp only [Option.map_some, Option.some.injEq] at hfind
                                      by_cases hk : (idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) = true
                                      · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hfind
                                        obtain ⟨rfl, hEq⟩ := hfind
                                        subst oEntry'
                                        obtain ⟨parts, hpt, hsk, hpk⟩ := hOS u' j' o' e hprev
                                        exact ⟨parts, hpt, hsk, hpk⟩
                                      · simp only [Bool.not_eq_true] at hk
                                        simp only [hk, Bool.false_eq_true, ↓reduceIte] at hfind
                                        obtain ⟨rfl, hEq⟩ := Prod.mk.inj hfind
                                        subst oEntry'
                                        exact hOS u' j' o' e hprev
                                · intro u' j' o' pk hmem
                                  dsimp only
                                  rw [list_find?_map_if_val (g := fun (e : SignalPqxdh.OpkEntry) => { e with consumed := true }), Option.isSome_map]
                                  exact hM2 u' j' o' pk hmem
                              rcases (by
                                cases h : hdr.opkId? with
                                | none =>
                                    rw [h] at hopk_match; dsimp only at hopk_match; injection hopk_match with ho
                                    exact Or.inl ⟨rfl, ho.symm⟩
                                | some opkId =>
                                    rw [h] at hopk_match; dsimp only at hopk_match
                                    cases hf : st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
                                    | none => rw [hf] at hopk_match; cases hopk_match
                                    | some p =>
                                        rw [hf] at hopk_match; dsimp only at hopk_match; injection hopk_match with ho
                                        exact Or.inr ⟨opkId, p, rfl, hhdr_nz opkId h, hf, ho.symm⟩
                                : (hdr.opkId? = none ∧ opkOpt = none) ∨
                                  ∃ opkId p, hdr.opkId? = some opkId ∧ (opkId.toNat == 0) = false ∧
                                    st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) = some p ∧
                                    opkOpt = some (opkId, p.2)) with ⟨hhdr_eq, hopk_eq⟩ | ⟨opkId, p, hhdr_eq, hnz_eq, hfo_eq, hopk_eq⟩
                              · rw [hhdr_eq]
                                dsimp only
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
                                dsimp only [cliKeygenInitM, cliKeygenRunCoinLogged]
                                rw [kgWriterT_run_map_liftM_pure_bind]
                                simp only [pure_bind]
                                subst hopk_eq
                                rcases hinit_eq with ⟨hno1, hno2⟩ | ⟨stA1, stA2, hso1, hso2, hRelA⟩
                                · erw [hno1]
                                  dsimp only [stA_min, b_copy] at hno2
                                  rw [hno2]
                                  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                                  exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                                · erw [hso1]
                                  dsimp only [stA_min, b_copy] at hso2
                                  rw [hso2]
                                  dsimp only
                                  rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_set_bind, st2_run_set_bind]
                                  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, List.Forall₂.length_eq hInsts]
                                  have hbi : KgInstRel S.N_opk
                                      { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                                        regIdA := CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList,
                                        regIdB := CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList,
                                        gs := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b =>
                                          (cliKeygenSchemeM (cliKeygenRunCoinLogged run₀) l
                                            (CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList) hdr stA1
                                            { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                              paths := cliKeygenPartyPaths .B S.N_opk
                                              dir := dirB_raw ++ [(identityFile (partyAddressName .A), djbKey (u8Vec 32 initPrinEntry.ikAPk))] }).initState () b) }
                                      { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                                        regIdA := CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList,
                                        regIdB := CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList,
                                        gs := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b =>
                                          (smSchemeCoinLogged (kgModScheme X realPEParams l
                                            (CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList) hdr stA2
                                            { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                              pq := stB_min })).initState () b) } := by
                                    refine ⟨rfl, rfl, hkpk1, rfl, rfl, rfl, rfl, ?_⟩
                                    cases mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
                                    | none => trivial
                                    | some b =>
                                        refine ⟨by
                                          simp only [cliKeygenMapGameState, SMSchemeRM.initState,
                                            cliKeygenSchemeM, smSchemeCoinLogged, kgModScheme]
                                          congr 1
                                          funext P
                                          cases P
                                          · exact hRelA.1
                                          · rfl, fun P => ?_⟩
                                        cases P
                                        · exact hRelA
                                        · exact hRelB
                                  exact hcont (some ds₂.insts.length) _ st _ st []
                                    ⟨rfl, hBase, rfl, by simp [hMeta], rfl, hCorr, hRev, hCons,
                                      by
                                        clear * - hInsts hbi
                                        generalize ds₁.insts = l₁ at hInsts ⊢
                                        generalize ds₂.insts = l₂ at hInsts ⊢
                                        induction hInsts with
                                        | nil => exact .cons hbi .nil
                                        | cons ha _ ih => exact .cons ha ih,
                                      hDirs, hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩
                              · rw [hhdr_eq]
                                dsimp only
                                simp only [hnz_eq, hfo_eq, Bool.false_eq_true, ↓reduceIte]
                                cases hcons : p.2.consumed with
                                | true =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true,
                                      Bool.not_false, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                                    exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                                      Bool.not_true]
                                    rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg]
                                    dsimp only [cliKeygenInitM, cliKeygenRunCoinLogged]
                                    rw [kgWriterT_run_map_liftM_pure_bind]
                                    simp only [pure_bind]
                                    subst hopk_eq
                                    rcases hinit_eq with ⟨hno1, hno2⟩ | ⟨stA1, stA2, hso1, hso2, hRelA⟩
                                    · erw [hno1]
                                      dsimp only [stA_min, b_copy] at hno2
                                      rw [hno2]
                                      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                                      exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                                    · erw [hso1]
                                      dsimp only [stA_min, b_copy] at hso2
                                      rw [hso2]
                                      dsimp only
                                      rw [st2_run_lift_set_bind, st2_run_lift_set_bind, st2_run_set_bind, st2_run_set_bind]
                                      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind, List.Forall₂.length_eq hInsts]
                                      have hbi : KgInstRel S.N_opk
                                          { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                                            regIdA := CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList,
                                            regIdB := CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList,
                                            gs := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b =>
                                              (cliKeygenSchemeM (cliKeygenRunCoinLogged run₀) l
                                                (CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList) hdr stA1
                                                { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                                  paths := cliKeygenPartyPaths .B S.N_opk
                                                  dir := dirB_raw ++ [(identityFile (partyAddressName .A), djbKey (u8Vec 32 initPrinEntry.ikAPk))] }).initState () b) }
                                          { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                                            regIdA := CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList,
                                            regIdB := CryptoVerification.SignalSession.le32Val partsB.regIdBytes.toList,
                                            gs := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b =>
                                              (smSchemeCoinLogged (kgModScheme X realPEParams l
                                                (CryptoVerification.SignalSession.le32Val partsA.regIdBytes.toList) hdr stA2
                                                { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                                  pq := stB_min })).initState () b) } := by
                                        refine ⟨rfl, rfl, hkpk1, rfl, rfl, rfl, rfl, ?_⟩
                                        cases mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
                                        | none => trivial
                                        | some b =>
                                            refine ⟨by
                                              simp only [cliKeygenMapGameState, SMSchemeRM.initState,
                                                cliKeygenSchemeM, smSchemeCoinLogged, kgModScheme]
                                              congr 1
                                              funext P
                                              cases P
                                              · exact hRelA.1
                                              · rfl, fun P => ?_⟩
                                            cases P
                                            · exact hRelA
                                            · exact hRelB
                                      obtain ⟨hOS', hM2'⟩ := hRel_st_after opkId hnz_eq
                                      exact hcont (some ds₂.insts.length) _ _ _ _ []
                                        ⟨rfl, hBase, rfl, by simp [hMeta], rfl, hCorr, hRev, hCons,
                                          by
                                            clear * - hInsts hbi
                                            generalize ds₁.insts = l₁ at hInsts ⊢
                                            generalize ds₂.insts = l₂ at hInsts ⊢
                                            induction hInsts with
                                            | nil => exact .cons hbi .nil
                                            | cons ha _ ih => exact .cons ha ih,
                                          hDirs, hPS1, hPS2, hSS, hOS', hM1, hM2', hM3, hM4⟩

private theorem hopA1_sm_step {S : SignalPqxdh.Setup} {ℓ qep : Nat} {Pt : Type}
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {run₀ : CliRun} {X : CryptoVerification.E2E.UnreachedPqxdhPrimitives}
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ds₁ : KeygenCliDriverState S ℓ} {kst₁ : SignalPqxdh.KeyIndState S}
    {ds₂ : KgModDriverState S ℓ} {kst₂ : SignalPqxdh.KeyIndState S}
    (hRel : KgHopA1Rel S ℓ ds₁ kst₁ ds₂ kst₂)
    (q : (cliGameDrSpec ℓ (BitVec 512)).Domain)
    {β : Type}
    (cont₁ : ((((cliGameDrSpec ℓ (BitVec 512)).Range q × KeygenCliDriverState S ℓ) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (cont₂ : ((((cliGameDrSpec ℓ (BitVec 512)).Range q × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) ×
      List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S ℓ ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    ((((keygenDrvSMCoinLogged S ℓ run₀ qep decT encT
        (liftQueryImplStateT2 (n := CoinLogM) (bhNoExtWithSpqr (M := KeygenCliDrvM S ℓ))) q).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((kgModDrvSM S ℓ X realPEParams qep decT encT q).run ds₂).run kst₂).run >>= cont₂) := by
  have hKstEq : kst₁ = kst₂ := hRel.1
  subst hKstEq
  rcases q with ⟨i, sq⟩
  dsimp only [keygenDrvSMCoinLogged, kgModDrvSM]
  rw [st2_run_get_bind, st2_run_get_bind, kgHopA1Rel_instClean_eq hRel i]
  split_ifs
  · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact hcont _ ds₁ kst₁ ds₂ kst₁ [] hRel
  · have ⟨_, hBase, hReg, hMeta, hInit, hCorr, hRev, hCons, hInsts, hDirs,
      hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩ := hRel
    rw [hMeta]
    rcases list_forall₂_getElem? hInsts i with ⟨h1, h2⟩ | ⟨bi₁, bi₂, h1, h2, hbi⟩
    · rw [h1, h2]
      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont _ ds₁ kst₁ ds₂ kst₁ [] hRel
    · rw [h1, h2]
      cases ds₂.instMeta[i]? with
      | none =>
          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont _ ds₁ kst₁ ds₂ kst₁ [] hRel
      | some im =>
          dsimp only
          rw [kgHopA1Rel_instIkACorrupted_eq hRel hbi]
          split_ifs
          · rw [st2_run_set_bind, st2_run_set_bind]
            simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont _ _ kst₁ _ kst₁ [] ⟨rfl, hBase, hReg, rfl, hInit, hCorr, hRev, hCons, hInsts, hDirs,
              hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩
          · have hgs := hbi.2.2.2.2.2.2.2
            cases hg1 : bi₁.gs with
            | none =>
                cases hg2 : bi₂.gs with
                | some _ => rw [hg1, hg2] at hgs; cases hgs
                | none =>
                    dsimp only
                    rw [st2_run_liftQueryImplStateT2_bhNoExt_bind, st2_run_set_bind, st2_run_set_bind]
                    simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                    have hma : keygenMetaAfterSM ds₁ bi₁ im sq (bhSmDefaultWithSpqr sq) =
                        kgModMetaAfterSM ds₂ bi₂ im sq (bhSmDefaultWithSpqr sq) := by
                      unfold keygenMetaAfterSM kgModMetaAfterSM
                      rw [kgHopA1Rel_instIkACorrupted_eq hRel hbi]
                    rw [hma]
                    exact hcont _ _ kst₁ _ kst₁ [] ⟨rfl, hBase, hReg, rfl, hInit, hCorr, hRev, hCons, hInsts, hDirs,
                      hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩
            | some gs₁ =>
                cases hg2 : bi₂.gs with
                | none => rw [hg1, hg2] at hgs; cases hgs
                | some gs₂ =>
                    rw [hg1, hg2] at hgs
                    dsimp only
                    have hrun_std : ∀ sq' : (cliGameSmSpec ℓ (BitVec 512)).Domain,
                        ∀ (c₁ : (((cliGameSmSpec ℓ (BitVec 512)).Range sq' × KeygenCliDriverState S ℓ) × SignalPqxdh.KeyIndState S) ×
                            List (BitVec 512) → ProbComp β)
                          (c₂ : (((cliGameSmSpec ℓ (BitVec 512)).Range sq' × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) ×
                            List (BitVec 512) → ProbComp β),
                          (∀ r ds₁' ds₂' w, KgHopA1Rel S ℓ ds₁' kst₁ ds₂' kst₁ →
                            c₁ (((r, ds₁'), kst₁), w) =ᵈ c₂ (((r, ds₂'), kst₁), w)) →
                          ((((keygenRunStdSMCoinLogged S ℓ run₀ qep decT encT ds₁ i bi₁ im gs₁ sq').run ds₁).run kst₁).run >>= c₁) =ᵈ
                            ((((kgModRunStdSM S ℓ X realPEParams qep decT encT ds₂ i bi₂ im gs₂ sq').run ds₂).run kst₁).run >>= c₂) := by
                      intro sq' c₁ c₂ hc
                      unfold keygenRunStdSMCoinLogged kgModRunStdSM
                      rw [hbi.2.2.2.2.2.1, hbi.2.1]
                      let gsIn₁ := match sq' with
                        | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₁
                        | _ => gs₁
                      let gsIn₂ := match sq' with
                        | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₂
                        | _ => gs₂
                      have hst₁ : ∀ P, gsIn₁.st P = gs₁.st P := by
                        intro P
                        rcases sq' with (((_ | _) | ⟨P', _⟩) | _) | _ <;> try rfl
                        cases P'
                        · rfl
                        · dsimp only [gsIn₁]; unfold bhAlignTransForBob
                          split_ifs
                          · rfl
                          · cases bhPartneredInnerBytes true bi₂.regIdA bi₂.hdr _ <;> rfl
                      have hst₂ : ∀ P, gsIn₂.st P = gs₂.st P := by
                        intro P
                        rcases sq' with (((_ | _) | ⟨P', _⟩) | _) | _ <;> try rfl
                        cases P'
                        · rfl
                        · dsimp only [gsIn₂]; unfold bhAlignTransForBob
                          split_ifs
                          · rfl
                          · cases bhPartneredInnerBytes true bi₂.regIdA bi₂.hdr _ <;> rfl
                      have hgsIn : KgGameStateRel S.N_opk bi₂.hdr gsIn₁ gsIn₂ := by
                        rcases sq' with (((_ | _) | ⟨P, c⟩) | _) | _
                        · exact hbi.2.1 ▸ hgs
                        · exact hbi.2.1 ▸ hgs
                        · cases P
                          · exact hbi.2.1 ▸ hgs
                          · exact kgGameStateRel_bhAlignTransForBob (hbi.2.1 ▸ hgs) im.bobAccepted bi₂.regIdA c
                        · exact hbi.2.1 ▸ hgs
                        · exact hbi.2.1 ▸ hgs
                      rw [stateT_run_lift_bind_kg, stateT_run_lift_bind_kg,
                        stateT_run_lift_bind_kg, stateT_run_lift_bind_kg,
                        kgWriterT_run_bind, kgWriterT_run_bind, bind_assoc, bind_assoc]
                      rw [← hst₁ .A, ← hst₁ .B, ← hst₂ .A, ← hst₂ .B]
                      refine cliOracleImplRM_hopA1_step (X := X) hSetup.2.2 hℓ hSpec hDir decT encT
                        (hbi.2.1 ▸ hbi.2.2.1) hgsIn sq' _ _ fun r gs₁Out gs₂Out w hOut => ?_
                      dsimp only
                      rw [st2_run_set_bind, st2_run_set_bind]
                      simp only [StateT.run_pure, kgWriterT_run_pure, map_pure, pure_bind, List.append_nil]
                      have hma : keygenMetaAfterSM ds₁ bi₁ im sq' r = kgModMetaAfterSM ds₂ bi₂ im sq' r := by
                        unfold keygenMetaAfterSM kgModMetaAfterSM
                        rw [kgHopA1Rel_instIkACorrupted_eq hRel hbi]
                      rw [hma]
                      refine hc r _ _ w ⟨rfl, hBase, hReg, by simp [hMeta], hInit, hCorr, hRev, hCons, ?_,
                        hDirs, hPS1, hPS2, hSS, hOS, hM1, hM2, hM3, hM4⟩
                      refine list_forall₂_set hInsts i
                        ⟨hbi.1, rfl, hbi.2.1 ▸ hbi.2.2.1, hbi.2.2.2.1, hbi.2.2.2.2.1, rfl, hbi.2.2.2.2.2.2.1, ?_⟩
                      dsimp only
                      have htr_orig := (kgGameStateRel_fields hgs).2.2.2.1
                      rcases sq' with (((_ | _) | ⟨P, c⟩) | _) | _
                      · exact hOut
                      · exact hOut
                      · cases P
                        · exact hOut
                        · cases r with
                          | none => dsimp only; rw [htr_orig]; exact kgGameStateRel_withTrans hOut gs₂.trans
                          | some rr =>
                              cases rr with
                              | rejected => dsimp only; rw [htr_orig]; exact kgGameStateRel_withTrans hOut gs₂.trans
                              | accepted _ _ _ =>
                                  dsimp only
                                  have htr_al := (kgGameStateRel_fields (kgGameStateRel_bhAlignTransForBob (hbi.2.1 ▸ hgs) im.bobAccepted bi₂.regIdA c)).2.2.2.1
                                  have hin_al : (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₁).inTransit .A c =
                                      (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₂).inTransit .A c := by
                                    unfold CryptoGames.SM.GameState.inTransit; rw [htr_al]
                                  rw [hin_al, htr_orig]
                                  cases (bhAlignTransForBob im.bobAccepted bi₂.regIdA bi₂.hdr c gs₂).inTransit .A c with
                                  | none => exact kgGameStateRel_withTrans hOut gs₂.trans
                                  | some rM => exact kgGameStateRel_withTrans hOut _
                      · exact hOut
                      · exact hOut
                    -- Now dispatch on `sq` in `keygenStepLocalSMCoinLogged` / `kgModStepLocalSM`
                    rcases sq with (((_ | _) | ⟨P, c⟩) | ⟨P, c⟩) | _
                    · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                    · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                    · cases P with
                      | A =>
                          dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                          split_ifs
                          · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                          · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                      | B =>
                          dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                          rw [hbi.2.2.2.2.2.1, hbi.2.1]
                          split_ifs
                          · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                          · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                    · cases P with
                      | A =>
                          dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                          split_ifs
                          · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                          · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                      | B =>
                          dsimp only [keygenStepLocalSMCoinLogged, kgModStepLocalSM]
                          have htr_eq := (kgGameStateRel_fields hgs).2.2.2.1
                          have hpit : CryptoVerification.E2E.bhPartneredInTransitA true bi₁.regIdA bi₁.hdr c gs₁ =
                              CryptoVerification.E2E.bhPartneredInTransitA true bi₂.regIdA bi₂.hdr c gs₂ := by
                            unfold CryptoVerification.E2E.bhPartneredInTransitA
                            rw [hbi.2.2.2.2.2.1, hbi.2.1, htr_eq]
                          rw [hpit, hbi.2.2.2.2.2.1, hbi.2.1]
                          split_ifs
                          · simp only [StateT.run_bind, StateT.run_pure, kgWriterT_run_bind,
                              kgWriterT_run_pure, map_pure, bind_assoc, pure_bind, List.append_nil]
                            exact hrun_std (.inl (.inr (.B, c)))
                              (fun x => cont₁ (((match x.1.1.1 with | some .rejected => none | _ => x.1.1.1,
                                x.1.1.2), x.1.2), x.2))
                              (fun x => cont₂ (((match x.1.1.1 with | some .rejected => none | _ => x.1.1.1,
                                x.1.1.2), x.1.2), x.2))
                              (fun r _ _ w h' => hcont _ _ kst₁ _ kst₁ w h')
                          · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                          · simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont none ds₁ kst₁ ds₂ kst₁ [] hRel
                          · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')
                    · exact hrun_std _ cont₁ cont₂ (fun r _ _ w h' => hcont r _ kst₁ _ kst₁ w h')

private theorem hopA1_step {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S)
    (t : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (ds₁ : KeygenCliDriverState S ℓ) (kst₁ : SignalPqxdh.KeyIndState S)
    (ds₂ : KgModDriverState S ℓ) (kst₂ : SignalPqxdh.KeyIndState S)
    (hRel : KgHopA1Rel S ℓ ds₁ kst₁ ds₂ kst₂)
    {β : Type}
    (cont₁ : ((((cliGameSpec S ℓ (BitVec 512)).Range t × KeygenCliDriverState S ℓ) ×
      SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (cont₂ : ((((cliGameSpec S ℓ (BitVec 512)).Range t × KgModDriverState S ℓ) ×
      SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds₁' kst₁' ds₂' kst₂' w, KgHopA1Rel S ℓ ds₁' kst₁' ds₂' kst₂' →
      cont₁ (((r, ds₁'), kst₁'), w) =ᵈ cont₂ (((r, ds₂'), kst₂'), w)) :
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    ((((keygenDrvImplCoinLogged S ℓ P run₀ qep decT encT bhNoExtWithSpqr mode t).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((kgModDrvImpl S ℓ X realPEParams P qep decT encT mode t).run ds₂).run kst₂).run >>= cont₂) := by
  intro X P
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · change ((((StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp t_unif)) :
        KeygenCliDrvMT S ℓ CoinLogM _).run ds₁).run kst₁).run >>= cont₁) =ᵈ
      ((((StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp t_unif)) :
        KgModDrvM S ℓ _).run ds₂).run kst₂).run >>= cont₂)
    rw [st2_run_lift_prob, st2_run_lift_prob, map_eq_bind_pure_comp, map_eq_bind_pure_comp,
      bind_assoc, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    exact EvalDistEq.bind_right _ fun r => hcont r ds₁ kst₁ ds₂ kst₂ [] hRel
  · exact hopA1_ki_step hSetup hP hKg hRel t_ki cont₁ cont₂ hcont
  · cases t_ctl with
    | startDR sid => exact hopA1_start_step hSetup hP hSpec hDir mode hRel sid cont₁ cont₂ hcont
  · exact hopA1_sm_step hSetup hℓ hSpec hDir decT encT hRel t_sm cont₁ cont₂ hcont

theorem hopA1_cliCoinLogged_eq_modelCoinLogged {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    keygenCliExpCoinLogged S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A =ᵈ
      keygenModelExpCoinLogged S ℓ qep decT encT A := by
  unfold keygenCliExpCoinLogged keygenModelExpCoinLogged
  simp only [kgWriterT_run_bind, kgWriterT_run_liftM, bind_map_left, List.nil_append,
    Prod.mk.eta, show (fun x : Bool × List (BitVec 512) => x) = id from rfl, id_map]
  refine EvalDistEq.bind_right _ fun b => ?_
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  refine simulateQ_twoState_coinLogged_cps (β := Bool × List (BitVec 512))
    (keygenDrvImplCoinLogged S ℓ P run₀ qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b))
    (kgModDrvImpl S ℓ X realPEParams P qep decT encT (fun _ _ _ _ _ => some b))
    (KgHopA1Rel S ℓ)
    (fun t ds₁ kst₁ ds₂ kst₂ hRel cont₁ cont₂ hcont =>
      hopA1_step S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir decT encT (fun _ _ _ _ _ => some b)
        t ds₁ kst₁ ds₂ kst₂ hRel cont₁ cont₂ hcont)
    A.run {} (SignalPqxdh.KeyIndState.empty S true) {} (SignalPqxdh.KeyIndState.empty S true)
    (kgHopA1Rel_empty S ℓ) _ _ (fun b' ds₁ kst₁ ds₂ kst₂ w hRel => ?_)
  have hKstEq := hRel.1; subst hKstEq
  rw [kgHopA1Rel_someInstanceWon_eq hRel b]

/-! ## 3. Hop A2: Eager-to-Lazy Keygen Tape Commutation (`keygenModelExpCoinLogged =ᵈ keygenLazyModelExpCoinLogged`) -/

theorem probComp_bind_bind_swap {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ
      (my >>= fun b => mx >>= fun a => f a b) := by
  let _ : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

private theorem evalDistEq_splitKeygenTape_uniform (n : Nat) :
    (splitKeygenTape n <$>
      ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen n) :
        ProbComp (List.Vector (BitVec 8) (cliKeygenTapeLen n)))) =ᵈ
      sampleKeygenTapeParts n := by
  have _ : DiscreteMeasurableSpace (KeygenTapeParts n) := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (evalDist_splitKeygenTape_uniform n)

theorem clampScalar_get_a2 (sk : List.Vector (BitVec 8) 32) (i : Fin 32) :
    (CryptoGames.Ratchet.clampScalar sk).get i =
      if i = 0 then sk.get 0 &&& 248#8
      else if i = 31 then (sk.get 31 &&& 127#8) ||| 64#8
      else sk.get i := by
  have hset : ∀ (v : List.Vector (BitVec 8) 32) (j k : Fin 32) (a : BitVec 8),
      (v.set j a).get k = if k = j then a else v.get k := by
    intro v j k a
    rcases v with ⟨l, hl⟩
    simp only [List.Vector.set, List.Vector.get]
    by_cases h : k = j
    · subst h
      simp only [List.get_eq_getElem, ↓reduceIte]
      change (l.set k.val a)[k.val]'(by simp [hl]) = a
      exact List.getElem_set_self _
    · have hne : j.val ≠ k.val := fun heq => h (Fin.ext heq.symm)
      simp only [h, ↓reduceIte, List.get_eq_getElem]
      change (l.set j.val a)[k.val]'(by simp [hl]) = l[k.val]'(by simp [hl])
      exact List.getElem_set_ne hne _
  unfold CryptoGames.Ratchet.clampScalar
  rw [hset]
  split_ifs with h31 h0 h0'
  · subst h31; cases h0
  · subst h31; rfl
  · rw [hset]; simp [h0']
  · rw [hset]; simp [h0']

theorem clampScalar25519_vecU8_eq_a2 (v : List.Vector (BitVec 8) 32) :
    SignalPqxdh.clampScalar25519 (CryptoVerification.E2E.vecU8 v) =
      CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v) := by
  have hlen : (CryptoVerification.E2E.vecU8 v).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, toU8]
  have hfit : SignalPqxdh.fitBytesRef 32 (CryptoVerification.E2E.vecU8 v) =
      CryptoVerification.E2E.vecU8 v := by
    simp [SignalPqxdh.fitBytesRef, hlen]
  unfold SignalPqxdh.clampScalar25519
  rw [hfit]
  dsimp only
  apply List.ext_getElem
  · simp [CryptoVerification.E2E.vecU8, toU8]
  · intro i h1 h2
    have hi : i < 32 := by simpa [CryptoVerification.E2E.vecU8, toU8] using h2
    have hto : (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v))[i]'h2 =
        UInt8.ofBitVec ((CryptoGames.Ratchet.clampScalar v).get ⟨i, hi⟩) := by
      simp only [CryptoVerification.E2E.vecU8, toU8, List.getElem_map]; rfl
    rw [hto, clampScalar_get_a2]
    by_cases h0 : i = 0
    · subst h0
      have hfin0 : (⟨0, hi⟩ : Fin 32) = 0 := rfl
      simp only [hfin0, ↓reduceIte]
      have hlt31 : 0 < (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
          ((CryptoVerification.E2E.vecU8 v).drop 1).take 30).length := by simp [hlen]
      have hlt1 : 0 < (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8)).length := by
        simp [hlen]
      rw [List.getElem_append_left hlt31, List.getElem_append_left hlt1]
      simp only [List.getElem_map, List.getElem_take, CryptoVerification.E2E.vecU8, toU8]; rfl
    · by_cases h31 : i = 31
      · subst h31
        have hfin31 : (⟨31, hi⟩ : Fin 32) = 31 := rfl
        have h31_0 : ¬((31 : Fin 32) = 0) := by decide
        simp only [hfin31, h31_0, ↓reduceIte]
        have hge31 : (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((CryptoVerification.E2E.vecU8 v).drop 1).take 30).length ≤ 31 := by simp [hlen]
        rw [List.getElem_append_right hge31]
        have hidx : 31 - (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((CryptoVerification.E2E.vecU8 v).drop 1).take 30).length = 0 := by simp [hlen]
        have h31_idx : 31 + (31 - (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((CryptoVerification.E2E.vecU8 v).drop 1).take 30).length) = 31 := by omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
        have helem : (CryptoVerification.E2E.vecU8 v)[31 + (31 - (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((CryptoVerification.E2E.vecU8 v).drop 1).take 30).length)]'(by omega) =
            (CryptoVerification.E2E.vecU8 v)[31]'(by omega) := by
          congr 1
        rw [helem]
        simp only [CryptoVerification.E2E.vecU8, toU8, List.getElem_map]
        rfl
      · have hf0 : (⟨i, hi⟩ : Fin 32) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have hf31 : (⟨i, hi⟩ : Fin 32) ≠ 31 := fun h => h31 (congrArg Fin.val h)
        simp only [hf0, hf31, ↓reduceIte]
        have hlt31 : i < (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((CryptoVerification.E2E.vecU8 v).drop 1).take 30).length := by simp [hlen]; omega
        rw [List.getElem_append_left hlt31]
        have hge1 : (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8)).length ≤ i := by
          simp [hlen]; omega
        rw [List.getElem_append_right hge1]
        have hlen1 : (((CryptoVerification.E2E.vecU8 v).take 1).map (fun b => b &&& 0xF8)).length = 1 := by
          simp [hlen]
        simp only [List.getElem_take, List.getElem_drop, hlen1]
        have heq : 1 + (i - 1) = i := by omega
        simp only [heq, CryptoVerification.E2E.vecU8, toU8, List.getElem_map]; rfl

theorem clampScalar25519_32_vecU8 (v : List.Vector (BitVec 8) 32) :
    clampScalar25519_32 (CryptoVerification.E2E.vecU8 v) =
      CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v) := by
  unfold clampScalar25519_32
  have hlen : (CryptoVerification.E2E.vecU8 v).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, toU8]
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  exact clampScalar25519_vecU8_eq_a2 v

private def vec32ToWord256 (v : List.Vector (BitVec 8) 32) : BitVec 256 :=
  CryptoGames.HKDF.bytesToKey32 v.toList

private def word256ToVec32 (w : BitVec 256) : List.Vector (BitVec 8) 32 :=
  ⟨keyToBytes32 w, CryptoVerification.E2E.length_keyToBytes32 w⟩

private theorem bijective_vec32ToWord256 : Function.Bijective vec32ToWord256 := by
  refine Function.bijective_iff_has_inverse.mpr ⟨word256ToVec32, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    exact CryptoVerification.E2E.keyToBytes32_bytesToKey32 v.toList v.2
  · intro w
    exact CryptoVerification.E2E.bytesToKey32_keyToBytes32 w

private theorem vecU8_eq_word256ToBytes_vec32ToWord256 (v : List.Vector (BitVec 8) 32) :
    CryptoVerification.E2E.vecU8 v = SignalPqxdh.word256ToBytes (vec32ToWord256 v) := by
  rw [CryptoVerification.E2E.word256ToBytes_eq_toU8_keyToBytes32]
  unfold vec32ToWord256 CryptoVerification.E2E.vecU8
  rw [CryptoVerification.E2E.keyToBytes32_bytesToKey32 v.toList v.2]

theorem evalDistEq_vecU8_32_sampleScalar32 {β : Type}
    (f : SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 v)) =ᵈ
      (SignalPqxdh.sampleScalar32 >>= f) := by
  have h1 : (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 v)) =
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (SignalPqxdh.word256ToBytes (vec32ToWord256 v))) :=
    congrArg (Bind.bind _) (funext fun v => by rw [vecU8_eq_word256ToBytes_vec32ToWord256])
  rw [h1]
  have h2 := evalDistEq_uniformSample_bind_of_bijective bijective_vec32ToWord256
    (fun w => f (SignalPqxdh.word256ToBytes w))
  have h3 : (SignalPqxdh.sampleScalar32 >>= f) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w => f (SignalPqxdh.word256ToBytes w)) := by
    unfold SignalPqxdh.sampleScalar32 SignalPqxdh.sampleBytes32
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  rw [h3]
  exact h2

theorem evalDistEq_clampScalar_32_sampleScalar32 {β : Type}
    (f : SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v))) =ᵈ
      (SignalPqxdh.sampleScalar32 >>= fun sk => f (clampScalar25519_32 sk)) := by
  have h1 : (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v))) =
      (($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
        fun v => f (clampScalar25519_32 (CryptoVerification.E2E.vecU8 v))) :=
    congrArg (Bind.bind _) (funext fun v => by rw [clampScalar25519_32_vecU8])
  rw [h1]
  exact evalDistEq_vecU8_32_sampleScalar32 (fun sk => f (clampScalar25519_32 sk))

private def splitVec64 (v : List.Vector (BitVec 8) 64) :
    List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 32 :=
  (⟨v.toList.take 32, by simp⟩, ⟨v.toList.drop 32, by simp⟩)

private def joinVec64 (p : List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 32) :
    List.Vector (BitVec 8) 64 :=
  ⟨p.1.toList ++ p.2.toList, by simp⟩

private theorem bijective_splitVec64 : Function.Bijective splitVec64 := by
  refine Function.bijective_iff_has_inverse.mpr ⟨joinVec64, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    simp [joinVec64, splitVec64]
  · intro ⟨a, b⟩
    apply Prod.ext <;> apply Subtype.ext
    · simp [splitVec64, joinVec64]
    · simp [splitVec64, joinVec64]

theorem evalDistEq_vecU8_64_sampleRandom64 {β : Type}
    (f : SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 v)) =ᵈ
      (SignalPqxdh.sampleRandom64 >>= f) := by
  have h1 : (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 v)) =
      (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>=
        fun v => f (CryptoVerification.E2E.vecU8 (splitVec64 v).1 ++
          CryptoVerification.E2E.vecU8 (splitVec64 v).2)) := by
    refine congrArg (Bind.bind _) (funext fun v => ?_)
    have hv : CryptoVerification.E2E.vecU8 v =
        CryptoVerification.E2E.vecU8 (splitVec64 v).1 ++
          CryptoVerification.E2E.vecU8 (splitVec64 v).2 := by
      simp only [CryptoVerification.E2E.vecU8, toU8, splitVec64, List.Vector.toList,
        ← List.map_append, List.take_append_drop]
    rw [hv]
  rw [h1]
  have h2 := evalDistEq_uniformSample_bind_of_bijective bijective_splitVec64
    (fun p => f (CryptoVerification.E2E.vecU8 p.1 ++ CryptoVerification.E2E.vecU8 p.2))
  have h3 := EvalDistEq.bind_left (m := ProbComp)
    (evalDistEq_uniformSample_prod
      (α := List.Vector (BitVec 8) 32) (β := List.Vector (BitVec 8) 32))
    (fun p => f (CryptoVerification.E2E.vecU8 p.1 ++ CryptoVerification.E2E.vecU8 p.2))
  simp only [bind_assoc, pure_bind] at h3
  refine h2.trans (h3.trans ?_)
  unfold SignalPqxdh.sampleRandom64
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.trans (evalDistEq_vecU8_32_sampleScalar32 (fun b1 =>
    ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32)) >>=
      fun v2 => f (b1 ++ CryptoVerification.E2E.vecU8 v2))) ?_
  refine EvalDistEq.bind_right (m := ProbComp) SignalPqxdh.sampleScalar32 fun b1 => ?_
  exact evalDistEq_vecU8_32_sampleScalar32 (fun b2 => f (b1 ++ b2))

theorem evalDistEq_vecU8_64_sampleKemKeyGen {β : Type}
    (P : SignalPqxdh.Primitives) (f : SignalPqxdh.Bytes × SignalPqxdh.Bytes → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64)) >>=
        fun v => f (P.kemKeyGen (CryptoVerification.E2E.vecU8 v))) =ᵈ
      (SignalPqxdh.sampleKemKeyGen P >>= f) := by
  unfold SignalPqxdh.sampleKemKeyGen
  simp only [bind_assoc, pure_bind]
  exact evalDistEq_vecU8_64_sampleRandom64 (fun seed => f (P.kemKeyGen seed))

private theorem testBit_add_256_mul (a b i : ℕ) (ha : a < 256) :
    Nat.testBit (a + 256 * b) i = if i < 8 then Nat.testBit a i else Nat.testBit b (i - 8) := by
  split_ifs with hi
  · have h256 : 256 = 2 ^ i * 2 ^ (8 - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
    have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (8 - i) * b := by
      rw [h256, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpow]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have heven : (2 ^ (8 - i) * b) % 2 = 0 := by
      have h2 : 2 ^ (8 - i) = 2 * 2 ^ (7 - i) := by
        conv_lhs => rw [show 8 - i = 1 + (7 - i) by omega, Nat.pow_add, Nat.pow_one]
      rw [h2, Nat.mul_assoc, Nat.mul_mod_right]
    simp [Nat.add_mod, heven]
  · have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem bv256LowU32_bytes (b0 b1 b2 b3 : BitVec 8) :
    BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) =
      b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
        (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24) := by
  have hge8 : ∀ (b : BitVec 8) (k : ℕ), 8 ≤ k → b.toNat.testBit k = false := fun b k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  rw [testBit_add_256_mul _ _ _ b0.isLt]
  split_ifs with h8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h8, h16, h24, BitVec.getLsbD]
  · rw [testBit_add_256_mul _ _ _ b1.isLt]
    split_ifs with h16
    · have h0 : b0.toNat.testBit i = false := hge8 b0 i (by omega)
      have h1lt : i - 8 < 32 := by omega
      have h16' : i < 16 := by omega
      have h24 : i < 24 := by omega
      simp [h0, h8, h1lt, h16', h24, BitVec.getLsbD]
    · rw [testBit_add_256_mul _ _ _ b2.isLt]
      split_ifs with h24
      · have h0 : b0.toNat.testBit i = false := hge8 b0 i (by omega)
        have h1f : b1.toNat.testBit (i - 8) = false := hge8 b1 (i - 8) (by omega)
        have h16' : ¬ (i < 16) := by omega
        have h2lt : i - 16 < 32 := by omega
        have h24' : i < 24 := by omega
        have hsub : i - 8 - 8 = i - 16 := by omega
        simp [h0, h8, h1f, h16', h2lt, h24', hsub, BitVec.getLsbD]
      · have h0 : b0.toNat.testBit i = false := hge8 b0 i (by omega)
        have h1f : b1.toNat.testBit (i - 8) = false := hge8 b1 (i - 8) (by omega)
        have h16' : ¬ (i < 16) := by omega
        have h2f : b2.toNat.testBit (i - 16) = false := hge8 b2 (i - 16) (by omega)
        have h24' : ¬ (i < 24) := by omega
        have h3lt : i - 24 < 32 := by omega
        have hsub : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h0, h8, h1f, h16', h2f, h24', h3lt, hsub, BitVec.getLsbD]

private def splitWord256_4_28 (w : BitVec 256) :
    List.Vector (BitVec 8) 4 × List.Vector (BitVec 8) 28 :=
  (⟨(keyToBytes32 w).take 4, by simp [CryptoVerification.E2E.length_keyToBytes32]⟩,
   ⟨(keyToBytes32 w).drop 4, by simp [CryptoVerification.E2E.length_keyToBytes32]⟩)

private def joinWord256_4_28 (p : List.Vector (BitVec 8) 4 × List.Vector (BitVec 8) 28) :
    BitVec 256 :=
  CryptoGames.HKDF.bytesToKey32 (p.1.toList ++ p.2.toList)

private theorem bijective_splitWord256_4_28 : Function.Bijective splitWord256_4_28 := by
  refine Function.bijective_iff_has_inverse.mpr ⟨joinWord256_4_28, ?_, ?_⟩
  · intro w
    simp [joinWord256_4_28, splitWord256_4_28, CryptoVerification.E2E.bytesToKey32_keyToBytes32]
  · intro ⟨a, b⟩
    have hlen : (a.toList ++ b.toList).length = 32 := by simp
    have hkb := CryptoVerification.E2E.keyToBytes32_bytesToKey32 (a.toList ++ b.toList) hlen
    apply Prod.ext <;> apply Subtype.ext
    · simp [splitWord256_4_28, joinWord256_4_28, hkb]
    · simp [splitWord256_4_28, joinWord256_4_28, hkb]

private theorem bv256LowU32_eq_le32Val (w : BitVec 256) :
    bv256LowU32 w = CryptoVerification.SignalSession.le32Val (splitWord256_4_28 w).1.toList := by
  have hlen : (keyToBytes32 w).length = 32 := CryptoVerification.E2E.length_keyToBytes32 w
  have hget : ∀ k < 4, ((keyToBytes32 w).take 4).getD k 0#8 = (keyToBytes32 w).getD k 0#8 := by
    intro k hk
    have hlt1 : k < ((keyToBytes32 w).take 4).length := by simp [hlen]; omega
    have hlt2 : k < (keyToBytes32 w).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp [List.getElem_take]
  unfold bv256LowU32 CryptoVerification.SignalSession.le32Val splitWord256_4_28
  simp only [List.Vector.toList]
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
  exact bv256LowU32_bytes _ _ _ _

private theorem evalDistEq_vec4_to_word256_dep {β : Type}
    (f : List.Vector (BitVec 8) 4 → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 4 : ProbComp (List.Vector (BitVec 8) 4)) >>= f) =ᵈ
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w => f (splitWord256_4_28 w).1) := by
  symm
  have h2 := evalDistEq_uniformSample_bind_of_bijective bijective_splitWord256_4_28
    (fun p => f p.1)
  have h3 := (evalDistEq_uniformSample_prod
    (α := List.Vector (BitVec 8) 4) (β := List.Vector (BitVec 8) 28)).bind_left
    (fun p => f p.1)
  simp only [bind_assoc, pure_bind] at h3
  refine h2.trans (h3.trans ?_)
  refine EvalDistEq.bind_right _ fun v => ?_
  exact OracleComp.EvalDistEq.bind_const _ _

private theorem evalDistEq_le32Val_4_bv256LowU32 {β : Type}
    (f : BitVec 32 → ProbComp β) :
    (($ᵗ List.Vector (BitVec 8) 4 : ProbComp (List.Vector (BitVec 8) 4)) >>=
        fun v => f (CryptoVerification.SignalSession.le32Val v.toList)) =ᵈ
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w => f (bv256LowU32 w)) := by
  refine (evalDistEq_vec4_to_word256_dep (fun v => f (CryptoVerification.SignalSession.le32Val v.toList))).trans ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  rw [bv256LowU32_eq_le32Val]

/-! ### Lazy keygen model driver and deferred-sampling `fillBagFn` helpers -/

@[expose] noncomputable def kgLazyDrvKeygenKiM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KgModDrvM S l) := fun q =>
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
  List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 64 ×
    List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64

private def sampleKgSpkCoins : ProbComp KgSpkCoins := do
  let spkSkRaw ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
  let rSpk ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let lrSeed ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let rLr ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  return (spkSkRaw, rSpk, lrSeed, rLr)

private def defaultKgSpkCoins : KgSpkCoins :=
  (List.Vector.replicate 32 0#8, List.Vector.replicate 64 0#8,
   List.Vector.replicate 64 0#8, List.Vector.replicate 64 0#8)

private def fillBagFn {α β : Type} [DecidableEq α] (samp : ProbComp β) (dflt : α → β) :
    List α → ProbComp (α → β)
  | [] => pure dflt
  | a :: as => do
      let b ← samp
      let f ← fillBagFn samp dflt as
      return fun x => if x = a then b else f x

private theorem fillBagFn_extract {α β γ : Type} [DecidableEq α]
    (samp : ProbComp β) (dflt : α → β) :
    ∀ (l : List α) (a : α), a ∈ l → l.Nodup →
      ∀ (k : (α → β) → ProbComp γ),
        (fillBagFn samp dflt l >>= k) =ᵈ
          (samp >>= fun b => fillBagFn samp dflt (l.erase a) >>= fun f =>
            k (fun x => if x = a then b else f x))
  | [], _, ha, _, _ => nomatch ha
  | x :: tl, a, ha, hnd, k => by
      simp only [List.nodup_cons] at hnd
      by_cases hax : x = a
      · subst hax
        simp only [fillBagFn, List.erase_cons_head, bind_assoc, pure_bind]
        exact EvalDistEq.rfl
      · have hmem : a ∈ tl := by
          rcases List.mem_cons.mp ha with rfl | ht
          · exact absurd rfl hax
          · exact ht
        have hne : (x == a) = false := beq_false_of_ne hax
        simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, fillBagFn, bind_assoc, pure_bind]
        have hstep1 :
            (samp >>= fun bx => fillBagFn samp dflt tl >>= fun f => k (fun y => if y = x then bx else f y)) =ᵈ
            (samp >>= fun bx => samp >>= fun ba => fillBagFn samp dflt (tl.erase a) >>= fun f =>
              k (fun y => if y = x then bx else if y = a then ba else f y)) :=
          EvalDistEq.bind_right samp fun bx =>
            fillBagFn_extract samp dflt tl a hmem hnd.2 (fun f => k (fun y => if y = x then bx else f y))
        refine hstep1.trans ?_
        refine (probComp_bind_bind_swap samp samp _).trans ?_
        refine EvalDistEq.bind_right samp fun ba => ?_
        refine EvalDistEq.bind_right samp fun bx => ?_
        refine EvalDistEq.bind_right (fillBagFn samp dflt (tl.erase a)) fun f => ?_
        have hfn : (fun y => if y = x then bx else if y = a then ba else f y) =
            (fun y => if y = a then ba else if y = x then bx else f y) := by
          funext y; split_ifs with h1 h2
          · subst h1; subst h2; exact absurd rfl hax
          · rfl
          · rfl
          · rfl
        rw [hfn]

private theorem evalDistEq_listVector_succ {α β : Type} [SampleableType α] {n : ℕ}
    (k : List.Vector α (n + 1) → ProbComp β) :
    (($ᵗ List.Vector α (n + 1) : ProbComp (List.Vector α (n + 1))) >>= k) =ᵈ
      (($ᵗ α : ProbComp α) >>= fun a =>
        ($ᵗ List.Vector α n : ProbComp (List.Vector α n)) >>= fun v =>
          k (List.Vector.cons a v)) := by
  let splitV : List.Vector α (n + 1) → α × List.Vector α n := fun v => (v.head, v.tail)
  let joinV : α × List.Vector α n → List.Vector α (n + 1) := fun p => List.Vector.cons p.1 p.2
  have hbij : Function.Bijective splitV := by
    refine Function.bijective_iff_has_inverse.mpr ⟨joinV, ?_, ?_⟩
    · intro v; exact List.Vector.cons_head_tail v
    · intro ⟨a, v⟩
      apply Prod.ext
      · exact List.Vector.head_cons a v
      · exact List.Vector.tail_cons a v
  have h1 : (($ᵗ List.Vector α (n + 1) : ProbComp (List.Vector α (n + 1))) >>= k) =
      (($ᵗ List.Vector α (n + 1) : ProbComp (List.Vector α (n + 1))) >>=
        fun v => k (joinV (splitV v))) :=
    congrArg (Bind.bind _) (funext fun v => by dsimp only [joinV, splitV]; rw [List.Vector.cons_head_tail])
  rw [h1]
  have h2 := evalDistEq_uniformSample_bind_of_bijective hbij (fun p => k (joinV p))
  have h3 := (evalDistEq_uniformSample_prod (α := α) (β := List.Vector α n)).bind_left
    (fun p => k (joinV p))
  simp only [bind_assoc, pure_bind] at h3
  exact h2.trans h3

private theorem fillBagFn_append {α β γ : Type} [DecidableEq α]
    (samp : ProbComp β) (dflt : α → β) :
    ∀ (l₁ l₂ : List α) (k : (α → β) → ProbComp γ),
      (fillBagFn samp dflt (l₁ ++ l₂) >>= k) =ᵈ
        (fillBagFn samp dflt l₁ >>= fun f₁ =>
          fillBagFn samp dflt l₂ >>= fun f₂ =>
            k (fun x => if x ∈ l₁ then f₁ x else f₂ x))
  | [], l₂, k => by
      simp only [List.nil_append, fillBagFn, pure_bind, List.not_mem_nil, ↓reduceIte]
      exact EvalDistEq.rfl
  | a :: tl, l₂, k => by
      simp only [List.cons_append, fillBagFn, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right samp fun b => ?_
      refine (fillBagFn_append samp dflt tl l₂ _).trans ?_
      refine EvalDistEq.bind_right (fillBagFn samp dflt tl) fun f₁ => ?_
      refine EvalDistEq.bind_right (fillBagFn samp dflt l₂) fun f₂ => ?_
      have hfn : (fun x => if x = a then b else if x ∈ tl then f₁ x else f₂ x) =
          (fun x => if x ∈ a :: tl then (if x = a then b else f₁ x) else f₂ x) := by
        funext x
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa]
      rw [hfn]

private theorem evalDistEq_listVector_fillBagFn_fin {α β : Type} [SampleableType α] :
    ∀ (n : ℕ) (dflt : Fin n → α) (k : List.Vector α n → ProbComp β),
      (($ᵗ List.Vector α n : ProbComp (List.Vector α n)) >>= k) =ᵈ
        (fillBagFn ($ᵗ α : ProbComp α) dflt (List.finRange n) >>= fun f =>
          k (List.Vector.ofFn f))
  | 0, dflt, k => by
      simp only [List.finRange_zero, fillBagFn, pure_bind]
      have huniq : ∀ v : List.Vector α 0, v = List.Vector.ofFn dflt := fun v => by
        apply Subtype.ext; cases v with | mk l hl =>
          cases l with | nil => rfl | cons _ _ => simp at hl
      have h1 : (($ᵗ List.Vector α 0 : ProbComp (List.Vector α 0)) >>= k) =
          (($ᵗ List.Vector α 0 : ProbComp (List.Vector α 0)) >>= fun _ => k (List.Vector.ofFn dflt)) :=
        congrArg (Bind.bind _) (funext fun v => by rw [huniq v])
      rw [h1]
      exact OracleComp.EvalDistEq.bind_const _ _
  | n + 1, dflt, k => by
      refine (evalDistEq_listVector_succ k).trans ?_
      simp only [List.finRange_succ, fillBagFn, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right ($ᵗ α) fun a => ?_
      refine (evalDistEq_listVector_fillBagFn_fin n (fun i => dflt i.succ)
        (fun v => k (List.Vector.cons a v))).trans ?_
      have hcons_ofFn : ∀ (f : Fin n → α),
          List.Vector.cons a (List.Vector.ofFn f) = List.Vector.ofFn (fun j => Fin.cases a f j) := by
        intro f; apply List.Vector.ext; intro j
        refine Fin.cases ?_ ?_ j <;> simp
      have hrew : (fillBagFn ($ᵗ α : ProbComp α) (fun i => dflt i.succ) (List.finRange n) >>=
            fun f => k (List.Vector.cons a (List.Vector.ofFn f))) =
          (fillBagFn ($ᵗ α : ProbComp α) (fun i => dflt i.succ) (List.finRange n) >>=
            fun f => k (List.Vector.ofFn (fun j => Fin.cases a f j))) :=
        congrArg (Bind.bind _) (funext fun f => by rw [hcons_ofFn])
      rw [hrew]
      have hmap : ∀ (l : List (Fin n)) (k' : (Fin (n + 1) → α) → ProbComp β),
          (fillBagFn ($ᵗ α : ProbComp α) (fun i => dflt i.succ) l >>= fun f =>
            k' (fun j => Fin.cases a f j)) =ᵈ
          (fillBagFn ($ᵗ α : ProbComp α) dflt (l.map Fin.succ) >>= fun g =>
            k' (fun j => if j = 0 then a else if j ∈ l.map Fin.succ then g j else dflt j)) := by
        intro l
        induction l with
        | nil =>
            intro k'
            simp only [List.map_nil, fillBagFn, pure_bind, List.not_mem_nil, ↓reduceIte]
            have hfn : (fun j : Fin (n + 1) => Fin.cases a (fun i => dflt i.succ) j) =
                (fun j : Fin (n + 1) => if j = 0 then a else dflt j) := by
              funext j; refine Fin.cases ?_ ?_ j
              · simp
              · intro i; simp [Fin.succ_ne_zero]
            rw [hfn]
        | cons i tl ih =>
            intro k'
            simp only [List.map_cons, fillBagFn, bind_assoc, pure_bind]
            refine EvalDistEq.bind_right ($ᵗ α) fun bi => ?_
            have hfc : ∀ (f : Fin n → α),
                (fun j : Fin (n + 1) => Fin.cases a (fun o => if o = i then bi else f o) j) =
                (fun j : Fin (n + 1) => if j = i.succ then bi else Fin.cases a f j) := by
              intro f; funext j; refine Fin.cases ?_ ?_ j
              · simp [(Fin.succ_ne_zero i).symm]
              · intro o; simp
            have hstep :
                (fillBagFn ($ᵗ α : ProbComp α) (fun o => dflt o.succ) tl >>= fun f =>
                  k' (fun j => Fin.cases a (fun o => if o = i then bi else f o) j)) =
                (fillBagFn ($ᵗ α : ProbComp α) (fun o => dflt o.succ) tl >>= fun f =>
                  k' (fun j => if j = i.succ then bi else Fin.cases a f j)) :=
              congrArg (Bind.bind _) (funext fun f => by rw [hfc])
            rw [hstep]
            refine (ih (fun h => k' (fun j => if j = i.succ then bi else h j))).trans ?_
            refine EvalDistEq.bind_right (fillBagFn ($ᵗ α) dflt (tl.map Fin.succ)) fun g => ?_
            have hfn : (fun j : Fin (n + 1) =>
                if j = i.succ then bi else if j = 0 then a else
                  if j ∈ tl.map Fin.succ then g j else dflt j) =
                (fun j : Fin (n + 1) =>
                  if j = 0 then a else
                    if j ∈ i.succ :: tl.map Fin.succ then
                      (if j = i.succ then bi else g j)
                    else dflt j) := by
              funext j
              by_cases hj0 : j = 0
              · subst hj0; simp [(Fin.succ_ne_zero i).symm]
              · by_cases hji : j = i.succ
                · subst hji; simp [Fin.succ_ne_zero]
                · simp [hj0, hji]
            rw [hfn]
      refine (hmap (List.finRange n) (fun h => k (List.Vector.ofFn h))).trans ?_
      refine EvalDistEq.bind_right (fillBagFn ($ᵗ α) dflt ((List.finRange n).map Fin.succ)) fun g => ?_
      have hfn : (fun j : Fin (n + 1) =>
          if j = 0 then a else if j ∈ (List.finRange n).map Fin.succ then g j else dflt j) =
          (fun j : Fin (n + 1) => if j = 0 then a else g j) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i
          have hmem : i.succ ∈ (List.finRange n).map Fin.succ :=
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
          simp [Fin.succ_ne_zero, hmem]
      rw [hfn]

private theorem evalDistEq_listVector_fillBagFn_map {ι α β : Type} [DecidableEq ι] [SampleableType α]
    (n : ℕ) (inj : Fin n → ι) (hinj : Function.Injective inj)
    (dflt : ι → α) (k : (Fin n → α) → ProbComp β) :
    (($ᵗ List.Vector α n : ProbComp (List.Vector α n)) >>= fun v => k (fun o => v.get o)) =ᵈ
      (fillBagFn ($ᵗ α : ProbComp α) dflt ((List.finRange n).map inj) >>= fun f =>
        k (fun o => f (inj o))) := by
  have h1 : (($ᵗ List.Vector α n : ProbComp (List.Vector α n)) >>= fun v => k (fun o => v.get o)) =ᵈ
      (fillBagFn ($ᵗ α : ProbComp α) (fun o => dflt (inj o)) (List.finRange n) >>= fun f =>
        k f) := by
    refine (evalDistEq_listVector_fillBagFn_fin n (fun o => dflt (inj o))
      (fun v => k (fun o => v.get o))).trans ?_
    refine EvalDistEq.bind_right _ fun f => ?_
    have hf : (fun o => (List.Vector.ofFn f).get o) = f := by
      funext o; simp
    rw [hf]
  refine h1.trans ?_
  have hmap : ∀ (l : List (Fin n)) (k' : (Fin n → α) → ProbComp β),
      (fillBagFn ($ᵗ α : ProbComp α) (fun o => dflt (inj o)) l >>= k') =ᵈ
      (fillBagFn ($ᵗ α : ProbComp α) dflt (l.map inj) >>= fun g => k' (fun o => g (inj o))) := by
    intro l
    induction l with
    | nil =>
        intro k'
        simp only [List.map_nil, fillBagFn, pure_bind]
        exact EvalDistEq.rfl
    | cons i tl ih =>
        intro k'
        simp only [List.map_cons, fillBagFn, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right ($ᵗ α) fun bi => ?_
        refine (ih (fun f => k' (fun o => if o = i then bi else f o))).trans ?_
        refine EvalDistEq.bind_right (fillBagFn ($ᵗ α) dflt (tl.map inj)) fun g => ?_
        have hfn : (fun o : Fin n => if o = i then bi else g (inj o)) =
            (fun o : Fin n => if inj o = inj i then bi else g (inj o)) := by
          funext o; simp [hinj.eq_iff]
        rw [hfn]
  exact hmap (List.finRange n) k

private def patchParts {S : SignalPqxdh.Setup} (u : Fin S.N_id)
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32)
    (parts : KeygenTapeParts S.N_opk) : KeygenTapeParts S.N_opk :=
  let c := fSpk u
  { parts with
    spkSkRaw := if u ∈ pSpk then c.1 else parts.spkSkRaw
    rSpk := if u ∈ pSpk then c.2.1 else parts.rSpk
    lrSeed := if u ∈ pSpk then c.2.2.1 else parts.lrSeed
    rLr := if u ∈ pSpk then c.2.2.2 else parts.rLr
    opkSkRaws := List.Vector.ofFn fun o =>
      if (u, o) ∈ pOpk then fOpk (u, o) else parts.opkSkRaws.get o }

private def patchDs {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) :
    KgModDriverState S l :=
  { ds with prinTapes := tapes.map fun (u, p) => (u, patchParts u pSpk pOpk fSpk fOpk p) }

private def setPartsSpk {n : Nat} (p : KeygenTapeParts n) (c : KgSpkCoins) : KeygenTapeParts n :=
  { p with spkSkRaw := c.1, rSpk := c.2.1, lrSeed := c.2.2.1, rLr := c.2.2.2 }

private def setPartsOpk {n : Nat} (p : KeygenTapeParts n) (o : Fin n)
    (v : List.Vector (BitVec 8) 32) : KeygenTapeParts n :=
  { p with opkSkRaws := List.Vector.ofFn fun o' => if o' = o then v else p.opkSkRaws.get o' }

private theorem list_find?_map_fst_key {α β γ : Type} [BEq α]
    (l : List (α × β)) (g : α → β → γ) (k : α) :
    (l.map fun x => (x.1, g x.1 x.2)).find? (fun x => x.1 == k) =
      (l.find? (fun x => x.1 == k)).map fun x => (x.1, g x.1 x.2) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.map_cons, List.find?_cons]
      cases a == k <;> simp [ih]

private theorem patchParts_erase_spk {S : SignalPqxdh.Setup} (u' u : Fin S.N_id)
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (hu : u ∈ pSpk) (hnd : pSpk.Nodup)
    (c : KgSpkCoins) (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32)
    (p : KeygenTapeParts S.N_opk) :
    patchParts u' (pSpk.erase u) pOpk fSpk fOpk (if u' == u then setPartsSpk p c else p) =
      patchParts u' pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk p := by
  by_cases h : u' = u
  · subst h
    have hnot : u' ∉ pSpk.erase u' := hnd.not_mem_erase
    simp [patchParts, setPartsSpk, hu, hnot]
  · have hmem : (u' ∈ pSpk.erase u) ↔ u' ∈ pSpk := List.mem_erase_of_ne h
    have hbeq : (u' == u) = false := beq_false_of_ne h
    simp [patchParts, h, hbeq, hmem]

private theorem patchParts_erase_opk {S : SignalPqxdh.Setup} (u' u : Fin S.N_id) (o : Fin S.N_opk)
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (huo : (u, o) ∈ pOpk) (hnd : pOpk.Nodup)
    (v : List.Vector (BitVec 8) 32)
    (fSpk : Fin S.N_id → KgSpkCoins)
    (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32)
    (p : KeygenTapeParts S.N_opk) :
    patchParts u' pSpk (pOpk.erase (u, o)) fSpk fOpk (if u' == u then setPartsOpk p o v else p) =
      patchParts u' pSpk pOpk fSpk (fun x => if x = (u, o) then v else fOpk x) p := by
  by_cases h : u' = u
  · subst h
    have hnot : (u', o) ∉ pOpk.erase (u', o) := hnd.not_mem_erase
    simp only [beq_self_eq_true, ↓reduceIte, patchParts, setPartsOpk]
    congr 1
    apply List.Vector.ext; intro o'
    simp only [List.Vector.get_ofFn]
    by_cases ho : o' = o
    · subst ho; simp [huo, hnot]
    · have hne : (u', o') ≠ (u', o) := fun heq => ho (Prod.mk.inj heq).2
      have hmem : ((u', o') ∈ pOpk.erase (u', o)) ↔ (u', o') ∈ pOpk := List.mem_erase_of_ne hne
      simp [ho, hne, hmem]
  · have hbeq : (u' == u) = false := beq_false_of_ne h
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, patchParts]
    congr 1
    apply List.Vector.ext; intro o'
    simp only [List.Vector.get_ofFn]
    have hne : (u', o') ≠ (u, o) := fun heq => h (Prod.mk.inj heq).1
    have hmem : ((u', o') ∈ pOpk.erase (u, o)) ↔ (u', o') ∈ pOpk := List.mem_erase_of_ne hne
    simp [hne, hmem]

private def KgHopA2Inv (S : SignalPqxdh.Setup) {l : Nat}
    (ds : KgModDriverState S l) (kst : SignalPqxdh.KeyIndState S)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)) : Prop :=
  ds.prinTapes = [] ∧
  pSpk.Nodup ∧
  pOpk.Nodup ∧
  (∀ u : Fin S.N_id, (tapes.find? (fun x => x.1 == u)).isSome ↔
    kst.principals.any (fun (idx, _) => idx == u.val) = true) ∧
  (∀ u : Fin S.N_id, u ∈ pSpk ↔
    kst.principals.any (fun (idx, _) => idx == u.val) = true ∧
    ∀ j : Fin S.N_recv, kst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) ∧
  (∀ (u : Fin S.N_id) (o : Fin S.N_opk), (u, o) ∈ pOpk ↔
    kst.principals.any (fun (idx, _) => idx == u.val) = true ∧
    ∀ j : Fin S.N_recv, kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false) ∧
  (∀ (u : Fin S.N_id) (j : Fin S.N_recv),
    kst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true →
    kst.principals.any (fun (idx, _) => idx == u.val) = true) ∧
  (∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk),
    kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true →
    kst.principals.any (fun (idx, _) => idx == u.val) = true)

private theorem kgHopA2Inv_empty (S : SignalPqxdh.Setup) (l : Nat) :
    KgHopA2Inv S ({} : KgModDriverState S l) (SignalPqxdh.KeyIndState.empty S true) [] [] [] := by
  refine ⟨rfl, List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; simp [SignalPqxdh.KeyIndState.empty]
  · intro u; simp [SignalPqxdh.KeyIndState.empty]
  · intro u o; simp [SignalPqxdh.KeyIndState.empty]
  · intro u j h; simp [SignalPqxdh.KeyIndState.empty] at h
  · intro u j o h; simp [SignalPqxdh.KeyIndState.empty] at h

private theorem kgHopA2Inv_of_same_keys {S : SignalPqxdh.Setup} {l : Nat}
    {ds ds' : KgModDriverState S l} {kst kst' : SignalPqxdh.KeyIndState S}
    {tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk)}
    {pSpk : List (Fin S.N_id)} {pOpk : List (Fin S.N_id × Fin S.N_opk)}
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (hpt : ds'.prinTapes = [])
    (hp : kst'.principals.map Prod.fst = kst.principals.map Prod.fst)
    (hs : kst'.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst)
    (ho : kst'.opkEntries.map Prod.fst = kst.opkEntries.map Prod.fst) :
    KgHopA2Inv S ds' kst' tapes pSpk pOpk := by
  have hany : ∀ {α β : Type} [BEq α] (l₁ l₂ : List (α × β)) (k : α),
      l₁.map Prod.fst = l₂.map Prod.fst →
      l₁.any (fun (x, _) => x == k) = l₂.any (fun (x, _) => x == k) := by
    intro α β _ l₁ l₂ k hmap
    have hall : ∀ l : List (α × β), l.any (fun (x, _) => x == k) = (l.map Prod.fst).any (fun x => x == k) := by
      intro l
      induction l with | nil => rfl | cons hd tl ih => rcases hd with ⟨a, b⟩; simp only [List.any_cons, List.map_cons, ih]
    rw [hall l₁, hall l₂, hmap]
  obtain ⟨_, hndS, hndO, hT, hS, hO, hMS, hMO⟩ := hInv
  refine ⟨hpt, hndS, hndO, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; rw [hany _ _ u.val hp]; exact hT u
  · intro u; rw [hany _ _ u.val hp]
    simp_rw [hany _ _ _ hs]; exact hS u
  · intro u o; rw [hany _ _ u.val hp]
    simp_rw [hany _ _ _ ho]; exact hO u o
  · intro u j h; rw [hany _ _ u.val hp]; rw [hany _ _ _ hs] at h; exact hMS u j h
  · intro u j o h; rw [hany _ _ u.val hp]; rw [hany _ _ _ ho] at h; exact hMO u j o h

private theorem kgModDrvMirror_with_prinTapes {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l)
    (pt : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    kgModDrvMirror { ds with prinTapes := pt } q r =
      { kgModDrvMirror ds q r with prinTapes := pt } := by
  cases q <;> cases r <;> rfl

private theorem kgModDrvMirror_prinTapes {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KgModDriverState S l) (q : SignalPqxdh.KeyIndQuery S)
    (r : SignalPqxdh.KeyIndResponse) :
    (kgModDrvMirror ds q r).prinTapes = ds.prinTapes := by
  cases q <;> cases r <;> rfl

private theorem hopA2_commute_prob_step {S : SignalPqxdh.Setup} {α β : Type}
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (mx : ProbComp α)
    (lhs : (Fin S.N_id → KgSpkCoins) → (Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) →
      α → ProbComp β)
    (rhs : α → ProbComp β)
    (hstep : ∀ a,
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          lhs fSpk fOpk a) =ᵈ rhs a) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        mx >>= fun a => lhs fSpk fOpk a) =ᵈ
      (mx >>= rhs) := by
  refine (EvalDistEq.bind_right _ fun fSpk =>
    probComp_bind_bind_swap _ mx (fun fOpk a => lhs fSpk fOpk a)).trans ?_
  refine (probComp_bind_bind_swap _ mx _).trans ?_
  exact EvalDistEq.bind_right mx hstep

private theorem list_map_fst_if_update {α β : Type} [BEq α] (l : List (α × β))
    (k : α) (f : β → β) :
    (l.map (fun x => if x.1 == k then (x.1, f x.2) else (x.1, x.2))).map Prod.fst =
      l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨idx, e⟩
      simp only [List.map_cons]
      split_ifs <;> simp [ih]

private theorem evalHkdfOrRo_false_pure (P : SignalPqxdh.Primitives)
    (cache : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)) (secrets : SignalPqxdh.Bytes) :
    SignalPqxdh.evalHkdfOrRo false P cache secrets = pure (P.hkdfDerive96 secrets, cache) := rfl

private theorem hopA2_recordKeyIndResp_step {S : SignalPqxdh.Setup} {β : Type}
    (P : SignalPqxdh.Primitives) (entry : SignalPqxdh.KeyIndRespEntry S)
    (st : SignalPqxdh.KeyIndState S)
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (lhs : (Fin S.N_id → KgSpkCoins) → (Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32) →
      PUnit × SignalPqxdh.KeyIndState S → ProbComp β)
    (rhs : PUnit × SignalPqxdh.KeyIndState S → ProbComp β)
    (hstep : ∀ u st', st'.principals = st.principals → st'.spkBundles = st.spkBundles →
      st'.opkEntries = st.opkEntries →
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          lhs fSpk fOpk (u, st')) =ᵈ rhs (u, st')) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        (SignalPqxdh.recordKeyIndResp S P entry).run st >>= fun x => lhs fSpk fOpk x) =ᵈ
      ((SignalPqxdh.recordKeyIndResp S P entry).run st >>= fun x => rhs x) := by
  unfold SignalPqxdh.recordKeyIndResp
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s entry) with
  | some s =>
      simp only []
      exact hstep () _ rfl rfl rfl
  | none =>
      simp only []
      exact hopA2_commute_prob_step pSpk pOpk SignalPqxdh.sampleDRKey96 _ _
        (fun dk => hstep () { st with respSessions := { entry with drKeyRand := dk } :: st.respSessions } rfl rfl rfl)

private theorem hopA2_initiate_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {β : Type}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bnd : SignalPqxdh.PreKeyBundleInput) (q : SignalPqxdh.KeyIndQuery S)
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (cont₁ cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          cont₁ (((r, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
        cont₂ (((r, ds'), kst'), w)) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        (((do let r ← kgModInitiateM S P sid u bnd; modify (fun ds => kgModDrvMirror ds q r); return r).run
          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
      ((((do let r ← kgModInitiateM S P sid u bnd; modify (fun ds => kgModDrvMirror ds q r); return r).run
        ds).run kst).run >>= cont₂) := by
  unfold kgModInitiateM
  simp only [bind_assoc, st2_run_lift_get_bind, pure_bind]
  by_cases h1 : kst.sessions.any (fun e => e.sid == sid) = true
  · simp only [h1, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
    exact hcont .noneResp (kgModDrvMirror ds q .noneResp) kst []
      (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases kst.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
        simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
        exact hcont .noneResp (kgModDrvMirror ds q .noneResp) kst []
          (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
    | some uPair =>
        dsimp only
        by_cases h2 : (!(match SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB with
            | some (_, e) => e.ikAPk == bnd.ikB | none => true)) = true
        · simp only [h2, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
          exact hcont .noneResp (kgModDrvMirror ds q .noneResp) kst []
            (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (!SignalPqxdh.koskBundleOk P kst.principals kst.spkBundles kst.opkEntries kst.advKeys bnd) = true
          · simp only [h3, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont .noneResp (kgModDrvMirror ds q .noneResp) kst []
              (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, st2_run_lift_prob_bind, bind_assoc]
            refine hopA2_commute_prob_step pSpk pOpk ($ᵗ List.Vector (BitVec 8) 160) _ _ fun t_init => ?_
            by_cases h4 : (!(P.sigVerify (SignalPqxdh.resolveSigPk P kst.principals bnd.ikB)
                (SignalPqxdh.encodeEC bnd.spkB) bnd.spkSig &&
                P.sigVerify (SignalPqxdh.resolveSigPk P kst.principals bnd.ikB)
                (SignalPqxdh.encodeKEM bnd.pqspkB) bnd.pqspkSig)) = true
            · simp only [h4, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
              exact hcont .noneResp (kgModDrvMirror ds q .noneResp) kst []
                (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              cases P.kemEncaps bnd.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
              | none =>
                  simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                  exact hcont .noneResp (kgModDrvMirror ds q .noneResp) kst []
                    (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
              | some kemRes =>
                  dsimp only
                  simp only [bind_assoc, st2_run_lift_prob_bind, evalHkdfOrRo_false_pure, pure_bind]
                  cases SignalPqxdh.keyIndPartnerRandKey? P kst.respSessions _ with
                  | some dk =>
                      simp only [bind_assoc, st2_run_lift_set_bind, st2_run_modify_bind]
                      have hmr : ∀ fSpk fOpk r,
                          kgModDrvMirror
                            { patchDs ds tapes pSpk pOpk fSpk fOpk with
                              initTapes := (sid, u, bnd, t_init) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).initTapes } q r =
                            patchDs (kgModDrvMirror { ds with initTapes := (sid, u, bnd, t_init) :: ds.initTapes } q r)
                              tapes pSpk pOpk fSpk fOpk :=
                        fun fSpk fOpk r =>
                          kgModDrvMirror_with_prinTapes { ds with initTapes := (sid, u, bnd, t_init) :: ds.initTapes } _ q r
                      cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB <;>
                        (dsimp only; simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, hmr];
                         apply hcont; exact kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes]; exact hInv.1) rfl rfl rfl)
                  | none =>
                      simp only [bind_assoc, st2_run_lift_prob_bind]
                      refine hopA2_commute_prob_step pSpk pOpk SignalPqxdh.sampleDRKey96 _ _ fun dk => ?_
                      simp only [st2_run_lift_set_bind, st2_run_modify_bind]
                      have hmr : ∀ fSpk fOpk r,
                          kgModDrvMirror
                            { patchDs ds tapes pSpk pOpk fSpk fOpk with
                              initTapes := (sid, u, bnd, t_init) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).initTapes } q r =
                            patchDs (kgModDrvMirror { ds with initTapes := (sid, u, bnd, t_init) :: ds.initTapes } q r)
                              tapes pSpk pOpk fSpk fOpk :=
                        fun fSpk fOpk r =>
                          kgModDrvMirror_with_prinTapes { ds with initTapes := (sid, u, bnd, t_init) :: ds.initTapes } _ q r
                      cases SignalPqxdh.findHonestPrincipal P kst.principals bnd.ikB <;>
                        (dsimp only; simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, hmr];
                         apply hcont; exact kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes]; exact hInv.1) rfl rfl rfl)

private theorem hopA2_acceptOpk_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {β : Type}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr)
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (cont₁ cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          cont₁ (((r, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
        cont₂ (((r, ds'), kst'), w)) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        (((do let r ← kgModAcceptOpkM S P k j o hdr; modify (fun ds => kgModDrvMirror ds (.acceptOPK k j o hdr) r); return r).run
          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
      ((((do let r ← kgModAcceptOpkM S P k j o hdr; modify (fun ds => kgModDrvMirror ds (.acceptOPK k j o hdr) r); return r).run
        ds).run kst).run >>= cont₂) := by
  unfold kgModAcceptOpkM
  simp only [bind_assoc, st2_run_lift_get_bind]
  by_cases h1 : (!(hdr.spkId == UInt32.ofNat (j.val + 1) &&
      hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
      hdr.opkId? == some (UInt32.ofNat (o.val + 1)) &&
      hdr.ikAPk.length == 32 &&
      hdr.ekAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
    exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
      (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : kst.usedRecvOPK.contains (k.val, j.val, o.val) = true
    · simp only [h2, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
      exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
        (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!SignalPqxdh.koskSenderOk P kst.principals kst.advKeys hdr.ikAPk) = true
      · simp only [h3, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
        exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
          (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases kst.principals.find? (fun (idx, _) => idx == k.val) with
        | none =>
            simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
              (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
        | some kPair =>
          cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none =>
              simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
              exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
                (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
          | some bPair =>
            cases kst.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none =>
                simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
                  (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
            | some oPair =>
              dsimp only
              by_cases h4 : oPair.2.consumed = true
              · simp only [h4, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
                  (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
              · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                cases SignalPqxdh.Model.acceptKeys P _ with
                | none =>
                    simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                    exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
                      (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
                | some _ =>
                  cases P.kemDecaps bPair.2.pqspkSk hdr.kemCt with
                  | none =>
                      simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                      exact hcont .noneResp (kgModDrvMirror ds (.acceptOPK k j o hdr) .noneResp) kst []
                        (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
                  | some ss =>
                      dsimp only
                      simp only [bind_assoc, st2_run_lift_prob_bind, evalHkdfOrRo_false_pure,
                        st2_run_lift_set_bind, st2_run_lift_liftStateT_bind, pure_bind]
                      refine hopA2_recordKeyIndResp_step P _ _ pSpk pOpk _ _ fun _ kst' hp' hs' ho' => ?_
                      simp only []
                      cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk with
                      | none =>
                          dsimp only; simp only [patchDs]
                          exact hcont _ (kgModDrvMirror ds (.acceptOPK k j o hdr) (.drKeyResp _)) kst' []
                            (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1])
                              (by rw [hp']) (by rw [hs'])
                              (by rw [ho']; exact list_map_fst_if_update kst.opkEntries (k.val, j.val, o.val) (fun e => { e with consumed := true })))
                      | some _ =>
                          dsimp only; simp only [patchDs]
                          exact hcont _ (kgModDrvMirror ds (.acceptOPK k j o hdr) .acceptFreshResp) kst' []
                            (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1])
                              (by rw [hp']) (by rw [hs'])
                              (by rw [ho']; exact list_map_fst_if_update kst.opkEntries (k.val, j.val, o.val) (fun e => { e with consumed := true })))

private theorem hopA2_acceptNoOpk_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {β : Type}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr)
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (cont₁ cont₂ : (((SignalPqxdh.KeyIndResponse × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          cont₁ (((r, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
        cont₂ (((r, ds'), kst'), w)) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        (((do let r ← kgModAcceptNoOpkM S P k j rIdx hdr; modify (fun ds => kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) r); return r).run
          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
      ((((do let r ← kgModAcceptNoOpkM S P k j rIdx hdr; modify (fun ds => kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) r); return r).run
        ds).run kst).run >>= cont₂) := by
  unfold kgModAcceptNoOpkM
  simp only [bind_assoc, st2_run_lift_get_bind]
  by_cases h1 : (!(hdr.spkId == UInt32.ofNat (j.val + 1) &&
      hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
      hdr.opkId? == none &&
      hdr.ikAPk.length == 32 &&
      hdr.ekAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
    exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
      (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : kst.usedRecvNoOPK.contains (k.val, j.val, rIdx.val) = true
    · simp only [h2, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
      exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
        (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!SignalPqxdh.koskSenderOk P kst.principals kst.advKeys hdr.ikAPk) = true
      · simp only [h3, ↓reduceIte, pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
        exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
          (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases kst.principals.find? (fun (idx, _) => idx == k.val) with
        | none =>
            simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
              (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
        | some kPair =>
          cases kst.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none =>
              simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
              exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
                (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
          | some bPair =>
            dsimp only
            cases SignalPqxdh.Model.acceptKeys P _ with
            | none =>
                simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
                  (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
            | some _ =>
              cases P.kemDecaps bPair.2.pqspkSk hdr.kemCt with
              | none =>
                  simp only [pure_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
                  exact hcont .noneResp (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) .noneResp) kst []
                    (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) rfl rfl rfl)
              | some ss =>
                  dsimp only
                  simp only [bind_assoc, st2_run_lift_prob_bind, evalHkdfOrRo_false_pure,
                    st2_run_lift_set_bind, st2_run_lift_liftStateT_bind, pure_bind]
                  refine hopA2_recordKeyIndResp_step P _ _ pSpk pOpk _ _ fun _ kst' hp' hs' ho' => ?_
                  simp only []
                  cases SignalPqxdh.findHonestPrincipal P kst.principals hdr.ikAPk <;>
                    (dsimp only; simp only [patchDs];
                     exact hcont _ (kgModDrvMirror ds (.acceptNoOPK k j rIdx hdr) _) kst' []
                       (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1])
                         (by rw [hp']) (by rw [hs']) (by rw [ho'])))

private theorem hopA2_start_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {β : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (P : SignalPqxdh.Primitives) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S)
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (cont₁ cont₂ : (((Option ℕ × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          cont₁ (((r, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
        cont₂ (((r, ds'), kst'), w)) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        (((kgModDrvKeygenStartM S ℓ X W P mode sid).run
          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
      ((((kgModDrvKeygenStartM S ℓ X W P mode sid).run ds).run kst).run >>= cont₂) := by
  unfold kgModDrvKeygenStartM
  simp only [st2_run_get_bind, pure_bind]
  have hguard_eq : ∀ pt, kgModDrvGuard { ds with prinTapes := pt } sid = kgModDrvGuard ds sid :=
    fun _ => rfl
  simp only [patchDs, hguard_eq]
  cases hguard : kgModDrvGuard ds sid with
  | none =>
      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
      exact hcont none ds kst [] hInv
  | some g =>
      rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
      dsimp only
      simp only [st2_run_lift_get_bind]
      have hts : ∃ r₁ st1,
          ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run kst) = pure (r₁, st1) ∧
          st1.principals = kst.principals ∧ st1.spkBundles = kst.spkBundles ∧
          st1.opkEntries = kst.opkEntries := by
        unfold SignalPqxdh.pqxdhKeyIndImpl
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases (!SignalPqxdh.isKeyIndSessionTestable kst sid)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases kst.sessions.find? (fun e => e.sid == sid) with
          | some e =>
              exact ⟨.drKeyResp (if kst.secb then e.drKeyReal else e.drKeyRand),
                { kst with sessions := kst.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) },
                by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                rfl, rfl, rfl⟩
          | none =>
              cases kst.respSessions.find? (fun r => r.sid == sid) with
              | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
              | some r =>
                  exact ⟨.drKeyResp (if kst.secb then r.drKeyReal else r.drKeyRand),
                    { kst with respSessions := kst.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x) },
                    by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                    rfl, rfl, rfl⟩
        · simp only [↓reduceIte]; exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
      obtain ⟨r₁, st1, hts_eq, hts_p, hts_s, hts_o⟩ := hts
      simp only [st2_run_lift_prob_bind, hts_eq, pure_bind]
      cases r₁
      all_goals
        try (simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none ds kst [] hInv)
      · dsimp only
        have hrspk : ∃ r₂ st2,
            ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1) = pure (r₂, st2) ∧
            st2.principals.map Prod.fst = st1.principals.map Prod.fst ∧
            st2.spkBundles.map Prod.fst = st1.spkBundles.map Prod.fst ∧
            st2.opkEntries.map Prod.fst = st1.opkEntries.map Prod.fst := by
          unfold SignalPqxdh.pqxdhKeyIndImpl
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          cases st1.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
          | none => exact ⟨.noneResp, st1, rfl, rfl, rfl, rfl⟩
          | some be =>
              exact ⟨.spkSkResp be.2.spkSk,
                { st1 with spkBundles := st1.spkBundles.map (fun (idx, b) =>
                    if idx == (u_resp.val, j_resp.val) then (idx, { b with revealed := true }) else (idx, b)) },
                by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                rfl,
                list_map_fst_if_update st1.spkBundles (u_resp.val, j_resp.val) (fun b => { b with revealed := true }),
                rfl⟩
        obtain ⟨r₂, st2, hr_eq, hr_p, hr_s, hr_o⟩ := hrspk
        simp only [st2_run_lift_prob_bind, hr_eq, pure_bind]
        cases r₂
        all_goals
          try (simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]; exact hcont none ds kst [] hInv)
        · rename_i spkSk
          dsimp only
          simp only [st2_run_lift_prob_bind, bind_assoc]
          refine hopA2_commute_prob_step pSpk pOpk ($ᵗ List.Vector (BitVec 8) 32) _ _ fun t_dr => ?_
          cases ds.initTapes.find? (fun (s, _, _, _) => s == sid) with
          | none =>
              simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont none ds kst [] hInv
          | some it =>
            rcases it with ⟨_, u_init, _, t_init⟩
            dsimp only
            cases st2.principals.find? (fun x => x.1 == u_init.val) with
            | none =>
                simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                exact hcont none ds kst [] hInv
            | some peA =>
              cases st2.principals.find? (fun x => x.1 == u_resp.val) with
              | none =>
                  simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                  exact hcont none ds kst [] hInv
              | some peB =>
                cases st2.spkBundles.find? (fun x => x.1 == (u_resp.val, j_resp.val)) with
                | none =>
                    simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                    exact hcont none ds kst [] hInv
                | some beB =>
                  cases ds.prinRegIds.find? (fun x => x.1 == u_init) with
                  | none =>
                      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                      exact hcont none ds kst [] hInv
                  | some rA =>
                    cases ds.prinRegIds.find? (fun x => x.1 == u_resp) with
                    | none =>
                        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hcont none ds kst [] hInv
                    | some rB =>
                      dsimp only
                      have hInv_st2 : ∀ ds', ds'.prinTapes = [] →
                          KgHopA2Inv S ds' st2 tapes pSpk pOpk := fun ds' hpt' =>
                        kgHopA2Inv_of_same_keys hInv hpt'
                          (by rw [hr_p, hts_p]) (by rw [hr_s, hts_s]) (by rw [hr_o, hts_o])
                      cases hdr.opkId? with
                      | none =>
                          dsimp only
                          cases hinit : kgModInit X W _ _ (appendInitiateTape t_init t_dr) with
                          | none =>
                              simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                              exact hcont none ds kst [] hInv
                          | some stA0 =>
                              simp only [st2_run_lift_set_bind, st2_run_set_bind, StateT.run_pure,
                                kgWriterT_run_pure, pure_bind]
                              let stB0 : KgModPartyState :=
                                { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                  pq := { party := .B
                                          me := ⟨u8Vec 32 peB.2.secIKA0, rB.2⟩
                                          peerId := some ⟨⟨u8Vec 32 peA.2.ikAPk⟩⟩
                                          session := none
                                          signed := [(1#32, ⟨u8Vec 32 beB.2.spkSk, u8Vec 64 beB.2.spkSig, 0#64⟩)]
                                          oneTime := []
                                          kyberOneTime := []
                                          kyberLastResort := [(1#32, ⟨u8Vec 1568 beB.2.pqspkPk, u8Vec 3168 beB.2.pqspkSk,
                                            u8Vec 64 beB.2.pqspkSig, 0#64⟩, [])] } }
                              let bi : KgModInst S ℓ :=
                                { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                                  regIdA := rA.2, regIdB := rB.2,
                                  gs := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map
                                    (fun b => (smSchemeCoinLogged (kgModScheme X W ℓ rA.2 hdr stA0 stB0)).initState () b) }
                              let im0 : ModelDriverInstanceMeta S :=
                                { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                              exact hcont (some ds.insts.length)
                                { ds with insts := ds.insts ++ [bi], instMeta := ds.instMeta ++ [im0] }
                                st2 [] (hInv_st2 _ hInv.1)
                      | some opkId =>
                          dsimp only
                          by_cases hzero : (opkId.toNat == 0) = true
                          · simp only [hzero, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                            exact hcont none ds kst [] hInv
                          · simp only [Bool.not_eq_true] at hzero
                            simp only [hzero, Bool.false_eq_true, ↓reduceIte]
                            cases st2.opkEntries.find? (fun x => x.1 == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
                            | none =>
                                simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                                exact hcont none ds kst [] hInv
                            | some oe =>
                                dsimp only
                                by_cases hcons : (!oe.2.consumed) = true
                                · simp only [hcons, ↓reduceIte]
                                  cases hinit : kgModInit X W _ _ (appendInitiateTape t_init t_dr) with
                                  | none =>
                                      simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
                                      exact hcont none ds kst [] hInv
                                  | some stA0 =>
                                      simp only [st2_run_lift_set_bind, st2_run_set_bind, StateT.run_pure,
                                        kgWriterT_run_pure, pure_bind]
                                      let stB0 : KgModPartyState :=
                                        { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                                          pq := { party := .B
                                                  me := ⟨u8Vec 32 peB.2.secIKA0, rB.2⟩
                                                  peerId := some ⟨⟨u8Vec 32 peA.2.ikAPk⟩⟩
                                                  session := none
                                                  signed := [(1#32, ⟨u8Vec 32 beB.2.spkSk, u8Vec 64 beB.2.spkSig, 0#64⟩)]
                                                  oneTime := [(opkId.toBitVec, some (u8Vec 32 oe.2.opkSk))]
                                                  kyberOneTime := []
                                                  kyberLastResort := [(1#32, ⟨u8Vec 1568 beB.2.pqspkPk, u8Vec 3168 beB.2.pqspkSk,
                                                    u8Vec 64 beB.2.pqspkSig, 0#64⟩, [])] } }
                                      let bi : KgModInst S ℓ :=
                                        { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                                          regIdA := rA.2, regIdB := rB.2,
                                          gs := (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map
                                            (fun b => (smSchemeCoinLogged (kgModScheme X W ℓ rA.2 hdr stA0 stB0)).initState () b) }
                                      let im0 : ModelDriverInstanceMeta S :=
                                        { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                                      let st2' : SignalPqxdh.KeyIndState S :=
                                        { st2 with opkEntries := st2.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
                                            if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                                              (idx, { e with consumed := true })
                                            else (idx, e)) }
                                      exact hcont (some ds.insts.length)
                                        { ds with insts := ds.insts ++ [bi], instMeta := ds.instMeta ++ [im0] }
                                        st2' []
                                        (kgHopA2Inv_of_same_keys hInv hInv.1
                                          (by rw [hr_p, hts_p]) (by rw [hr_s, hts_s])
                                          (by
                                            change (st2.opkEntries.map (fun x =>
                                              if x.1 == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                                                (x.1, { x.2 with consumed := true })
                                              else x)).map Prod.fst = kst.opkEntries.map Prod.fst
                                            rw [list_map_fst_if_update st2.opkEntries (u_resp.val, j_resp.val, opkId.toNat - 1)
                                              (fun e => { e with consumed := true }), hr_o, hts_o]))
                                · simp only [Bool.not_eq_true] at hcons
                                  simp only [hcons, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                                    kgWriterT_run_pure, pure_bind]
                                  exact hcont none ds kst [] hInv

private theorem hopA2_sm_step {S : SignalPqxdh.Setup} {ℓ qep : ℕ} {Pt β : Type}
    (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives) (W : PEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t_sm : (cliGameDrSpec ℓ (BitVec 512)).Domain)
    (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
    (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk))
    (hInv : KgHopA2Inv S ds kst tapes pSpk pOpk)
    (cont₁ cont₂ : ((((cliGameDrSpec ℓ (BitVec 512)).Range t_sm × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β)
    (hcont : ∀ r ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          cont₁ (((r, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
        cont₂ (((r, ds'), kst'), w)) :
    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
        (((kgModDrvSM S ℓ X W qep decT encT t_sm).run
          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
      ((((kgModDrvSM S ℓ X W qep decT encT t_sm).run ds).run kst).run >>= cont₂) := by
  rcases t_sm with ⟨i, q⟩
  unfold kgModDrvSM
  simp only [st2_run_get_bind]
  have hclean : ∀ pt, kgModDrvInstClean { ds with prinTapes := pt } i = kgModDrvInstClean ds i :=
    fun _ => rfl
  have hcorr : ∀ pt bi, kgModInstIkACorrupted { ds with prinTapes := pt } bi = kgModInstIkACorrupted ds bi :=
    fun _ _ => rfl
  have hmeta : ∀ pt bi im (q' : (cliGameSmSpec ℓ (BitVec 512)).Domain) r',
      kgModMetaAfterSM { ds with prinTapes := pt } bi im q' r' =
      kgModMetaAfterSM ds bi im q' r' := fun _ _ _ _ _ => rfl
  simp only [patchDs, hclean]
  by_cases hcl : (!kgModDrvInstClean ds i) = true
  · simp only [hcl, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
    exact hcont _ ds kst [] hInv
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    cases ds.insts[i]? with
    | none =>
        simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
        exact hcont _ ds kst [] hInv
    | some bi =>
      cases ds.instMeta[i]? with
      | none =>
          simp only [StateT.run_pure, kgWriterT_run_pure, pure_bind]
          exact hcont _ ds kst [] hInv
      | some im =>
          simp only [hcorr]
          by_cases hcor : (!im.bobAccepted && bhIsBobRecvSMQuery q && kgModInstIkACorrupted ds bi) = true
          · simp only [hcor, ↓reduceIte, st2_run_set_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont _ { ds with instMeta := ds.instMeta.set i { im with bobAccepted := true, ikACorrAtAccept := true } }
              kst [] (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
          · simp only [hcor, Bool.false_eq_true, ↓reduceIte]
            cases bi.gs with
            | none =>
                simp only [hmeta, st2_run_set_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                exact hcont _ { ds with instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im q (bhSmDefaultWithSpqr q)) }
                  kst [] (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
            | some gs =>
                have hrunStd : ∀ (q' : (cliGameSmSpec ℓ (BitVec 512)).Domain)
                    (c₁ c₂ : ((((cliGameSmSpec ℓ (BitVec 512)).Range q' × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β),
                    (∀ r ds' kst' w, KgHopA2Inv S ds' kst' tapes pSpk pOpk →
                      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
                        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                          c₁ (((r, patchDs ds' tapes pSpk pOpk fSpk fOpk), kst'), w)) =ᵈ
                        c₂ (((r, ds'), kst'), w)) →
                    (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
                      fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                        (((kgModRunStdSM S ℓ X W qep decT encT
                          (patchDs ds tapes pSpk pOpk fSpk fOpk) i bi im gs q').run
                          (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= c₁) =ᵈ
                      ((((kgModRunStdSM S ℓ X W qep decT encT ds i bi im gs q').run ds).run kst).run >>= c₂) := by
                  intro q' c₁ c₂ hc
                  unfold kgModRunStdSM
                  simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                    kgWriterT_run_bind, kgWriterT_run_pure, bind_assoc, pure_bind,
                    patchDs, hmeta]
                  refine hopA2_commute_prob_step pSpk pOpk _ _ _ fun ⟨⟨r, gsOut⟩, w⟩ => ?_
                  simp only [map_pure, List.append_nil, pure_bind]
                  rcases q' with (((q_tr | q_ch) | ⟨p_del, c_del⟩) | ⟨p_inj, c_inj⟩) | q_corr
                  · exact hc r
                      { ds with
                        insts := ds.insts.set i { bi with gs := some gsOut },
                        instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im _ r) }
                      kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                  · exact hc r
                      { ds with
                        insts := ds.insts.set i { bi with gs := some gsOut },
                        instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im _ r) }
                      kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                  · cases p_del with
                    | A =>
                        exact hc r
                          { ds with
                            insts := ds.insts.set i { bi with gs := some gsOut },
                            instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im _ r) }
                          kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                    | B =>
                        dsimp only
                        cases r with
                        | none =>
                            exact hc none
                              { ds with
                                insts := ds.insts.set i { bi with gs := some { gsOut with trans := gs.trans } },
                                instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im (.inl (.inl (.inr (.B, c_del)))) none) }
                              kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                        | some rr =>
                            cases rr with
                            | accepted t' idx' m' =>
                                exact hc (some (.accepted t' idx' m'))
                                  { ds with
                                    insts := ds.insts.set i { bi with gs := some (match (bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c_del gs).inTransit .A c_del with
                                      | some rMatched => { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
                                      | none => { gsOut with trans := gs.trans }) },
                                    instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im (.inl (.inl (.inr (.B, c_del)))) (some (.accepted t' idx' m'))) }
                                  kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                            | _ =>
                                exact hc _
                                  { ds with
                                    insts := ds.insts.set i { bi with gs := some { gsOut with trans := gs.trans } },
                                    instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im (.inl (.inl (.inr (.B, c_del)))) _) }
                                  kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                  · exact hc r
                      { ds with
                        insts := ds.insts.set i { bi with gs := some gsOut },
                        instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im _ r) }
                      kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                  · exact hc r
                      { ds with
                        insts := ds.insts.set i { bi with gs := some gsOut },
                        instMeta := ds.instMeta.set i (kgModMetaAfterSM ds bi im _ r) }
                      kst w (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
                rcases q with (((q_tr | q_ch) | ⟨p_del, c_del⟩) | ⟨p_inj, c_inj⟩) | q_corr
                · exact hrunStd _ cont₁ cont₂ hcont
                · exact hrunStd _ cont₁ cont₂ hcont
                · cases p_del with
                  | A =>
                      unfold kgModStepLocalSM
                      by_cases hd : (bhDecodePreKeyMsgE c_del).isSome = true
                      · simp only [hd, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hcont none ds kst [] hInv
                      · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hrunStd _ cont₁ cont₂ hcont
                  | B =>
                      unfold kgModStepLocalSM
                      by_cases hd : (bhPartneredInnerBytes im.bobAccepted bi.regIdA bi.hdr c_del).isNone = true
                      · simp only [hd, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hcont none ds kst [] hInv
                      · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hrunStd _ cont₁ cont₂ hcont
                · cases p_inj with
                  | A =>
                      unfold kgModStepLocalSM
                      by_cases hd : (c_inj.head? == some msgTypePreKey) = true
                      · simp only [hd, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hcont none ds kst [] hInv
                      · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hrunStd _ cont₁ cont₂ hcont
                  | B =>
                      unfold kgModStepLocalSM
                      dsimp only
                      by_cases hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob im.bobAccepted bi.hdr c_inj = true
                      · simp only [hmal, ↓reduceIte, StateT.run_bind, StateT.run_pure, kgWriterT_run_bind,
                          kgWriterT_run_pure, map_pure, bind_assoc, pure_bind, List.append_nil]
                        exact hrunStd (.inl (.inr (.B, c_inj)))
                          (fun x => cont₁ (((match x.1.1.1 with | some .rejected => none | _ => x.1.1.1,
                            x.1.1.2), x.1.2), x.2))
                          (fun x => cont₂ (((match x.1.1.1 with | some .rejected => none | _ => x.1.1.1,
                            x.1.1.2), x.1.2), x.2))
                          (fun r ds' kst' w hInv' =>
                            hcont (match r with | some .rejected => none | _ => r) ds' kst' w hInv')
                      simp only [Bool.not_eq_true] at hmal; rw [hmal]; simp only [Bool.false_eq_true, ↓reduceIte]
                      by_cases hb : (!im.bobAccepted) = true
                      · simp only [hb, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hcont none ds kst [] hInv
                      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                        by_cases hd : ((bhPartneredInnerBytes true bi.regIdA bi.hdr c_inj).isNone ||
                            bhPartneredInTransitA true bi.regIdA bi.hdr c_inj gs) = true
                        · simp only [hd, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                          exact hcont none ds kst [] hInv
                        · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hrunStd _ cont₁ cont₂ hcont
                · exact hrunStd _ cont₁ cont₂ hcont

private theorem hopA2_cps {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (hSetup : SetupMatchesKeygen S)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S)
    {α β : Type} (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α) :
    ∀ (ds : KgModDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
      (tapes : List (Fin S.N_id × KeygenTapeParts S.N_opk))
      (pSpk : List (Fin S.N_id)) (pOpk : List (Fin S.N_id × Fin S.N_opk)),
      KgHopA2Inv S ds kst tapes pSpk pOpk →
      ∀ (cont₁ cont₂ : (((α × KgModDriverState S ℓ) × SignalPqxdh.KeyIndState S) × List (BitVec 512)) → ProbComp β),
      (∀ a ds' kst' w pt, ds'.prinTapes = [] →
        cont₁ (((a, { ds' with prinTapes := pt }), kst'), w) =ᵈ cont₂ (((a, ds'), kst'), w)) →
      let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
      let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
      (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
        fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
          (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode) oa).run
            (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= cont₁) =ᵈ
        ((((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT mode) oa).run ds).run kst).run >>= cont₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro ds kst tapes pSpk pOpk hInv cont₁ cont₂ hcont X P
      simp only [simulateQ_pure, StateT.run_pure, kgWriterT_run_pure, pure_bind]
      refine (EvalDistEq.bind_right _ fun fSpk =>
        EvalDistEq.bind_right _ fun fOpk => hcont a ds kst [] _ hInv.1).trans ?_
      refine (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans ?_
      exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind t k ih =>
      intro ds kst tapes pSpk pOpk hInv cont₁ cont₂ hcont X P
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        StateT.run_bind, kgWriterT_run_bind, map_eq_bind_pure_comp,
        Function.comp_apply, bind_assoc, pure_bind]
      have hNrecv : S.N_recv = 1 := hSetup.2.1
      have hfin_recv_eq : ∀ j₁ j₂ : Fin S.N_recv, j₁.val = j₂.val := fun j₁ j₂ => by omega
      have hcont_k : ∀ r ds' kst' w tapes' pSpk' pOpk',
          KgHopA2Inv S ds' kst' tapes' pSpk' pOpk' →
          (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk' >>= fun fSpk =>
            fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) (fun _ => List.Vector.replicate 32 0#8) pOpk' >>= fun fOpk =>
              (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode) (k r)).run
                (patchDs ds' tapes' pSpk' pOpk' fSpk fOpk)).run kst').run >>=
                fun y => cont₁ (y.1, w ++ y.2)) =ᵈ
            ((((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT mode) (k r)).run ds').run kst').run >>=
              fun y => cont₂ (y.1, w ++ y.2)) := fun r ds' kst' w tapes' pSpk' pOpk' hInv' =>
        ih r ds' kst' tapes' pSpk' pOpk' hInv'
          (fun y => cont₁ (y.1, w ++ y.2)) (fun y => cont₂ (y.1, w ++ y.2))
          (fun a ds'' kst'' w' pt hpt => hcont a ds'' kst'' (w ++ w') pt hpt)
      rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
      · -- 1. Uniform sampling query
        change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
          fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
            (((StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp t_unif)) :
                KgModDrvM S ℓ _).run
              (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
          ((((StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp t_unif)) :
              KgModDrvM S ℓ _).run ds).run kst).run >>= _)
        simp only [st2_run_lift_prob, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        exact hopA2_commute_prob_step pSpk pOpk (QueryImpl.ofLift unifSpec ProbComp t_unif) _ _
          (fun r => hcont_k r ds kst [] tapes pSpk pOpk hInv)
      · -- 2. KeyInd query
        cases t_ki with
        | initPrin u =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.initPrin u)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.initPrin u)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_lift_get_bind]
            by_cases hdup : kst.principals.any (fun (idx, _) => idx == u.val) = true
            · simp only [hdup, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte, bind_assoc, st2_run_lift_prob_bind,
                st2_run_lift_set_bind, st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure,
                pure_bind]
              -- Pull `tape` outside both `fillBagFn`s and replace by `sampleKeygenTapeParts`
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun fSpk =>
                probComp_bind_bind_swap
                  (fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                    (fun _ => List.Vector.replicate 32 0#8) pOpk)
                  ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)) _) ?_
              refine EvalDistEq.trans (probComp_bind_bind_swap
                (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk)
                ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)) _) ?_
              let stepOfParts : KeygenTapeParts S.N_opk → ProbComp β := fun parts =>
                let ikSk := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar parts.idSkRaw)
                let ikPk := P.x25519Base ikSk
                let regId := CryptoVerification.SignalSession.le32Val parts.regIdBytes.toList
                let entry : SignalPqxdh.PrincipalEntry :=
                  { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk, corrupted := false }
                fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
                  fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                    (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                    (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode)
                      (k (.initPrinResp ikPk ikPk))).run
                      { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u) (.initPrinResp ikPk ikPk) with
                        prinTapes := (u, parts) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes
                        prinRegIds := (u, regId) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds }).run
                      { kst with principals := (u.val, entry) :: kst.principals }).run >>=
                      fun y => cont₁ (y.1, [] ++ y.2)
              have hsplit_eq :
                  (($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk) : ProbComp _) >>=
                    fun tape => stepOfParts (splitKeygenTape S.N_opk tape)) =ᵈ
                  (sampleKeygenTapeParts S.N_opk >>= stepOfParts) := by
                have hmap := (evalDistEq_splitKeygenTape_uniform S.N_opk).bind_left stepOfParts
                simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] using hmap
              refine hsplit_eq.trans ?_
              dsimp only [stepOfParts]
              unfold sampleKeygenTapeParts SignalPqxdh.sampleScalar32 SignalPqxdh.sampleBytes32
              simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
              -- Biject `idSkRaw` -> `wSk : BitVec 256` (preserving `word256ToVec32 wSk`)
              have hid_push :
                  ∀ (F : List.Vector (BitVec 8) 32 → ProbComp β),
                    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= F) =ᵈ
                      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun wSk => F (word256ToVec32 wSk)) := by
                intro F
                have hrew : (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= F) =
                    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun v => F (word256ToVec32 (vec32ToWord256 v))) :=
                  congrArg (Bind.bind _) (funext fun v => by
                    have hinv : word256ToVec32 (vec32ToWord256 v) = v := by
                      apply Subtype.ext; exact CryptoVerification.E2E.keyToBytes32_bytesToKey32 v.toList v.2
                    rw [hinv])
                rw [hrew]
                exact evalDistEq_uniformSample_bind_of_bijective bijective_vec32ToWord256
                  (fun wSk => F (word256ToVec32 wSk))
              refine (hid_push _).trans ?_
              refine EvalDistEq.bind_right ($ᵗ BitVec 256) fun wSk => ?_
              refine (evalDistEq_vec4_to_word256_dep _).trans ?_
              refine EvalDistEq.bind_right ($ᵗ BitVec 256) fun r256 => ?_
              -- Move `lrPad` and `otKyberTails` to the outside
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                EvalDistEq.bind_right (m := ProbComp) _ fun rSpk =>
                  probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 64) ($ᵗ List.Vector (BitVec 8) 192) _) ?_
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 64) ($ᵗ List.Vector (BitVec 8) 192) _) ?_
              refine EvalDistEq.trans (probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 32) ($ᵗ List.Vector (BitVec 8) 192) _) ?_
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) ($ᵗ List.Vector (BitVec 8) 192) fun lrPad => ?_)
                (OracleComp.EvalDistEq.bind_const ($ᵗ List.Vector (BitVec 8) 192) _)
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                EvalDistEq.bind_right (m := ProbComp) _ fun rSpk =>
                  EvalDistEq.bind_right (m := ProbComp) _ fun lrSeed =>
                    EvalDistEq.bind_right (m := ProbComp) _ fun rLr =>
                      probComp_bind_bind_swap ($ᵗ List.Vector (List.Vector (BitVec 8) 32) S.N_opk)
                        ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) _) ?_
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                EvalDistEq.bind_right (m := ProbComp) _ fun rSpk =>
                  EvalDistEq.bind_right (m := ProbComp) _ fun lrSeed =>
                    probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 64)
                      ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) _) ?_
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                EvalDistEq.bind_right (m := ProbComp) _ fun rSpk =>
                  probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 64)
                    ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) _) ?_
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 64)
                  ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) _) ?_
              refine EvalDistEq.trans (probComp_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 32)
                ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) _) ?_
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) fun otKyberTails => ?_)
                (OracleComp.EvalDistEq.bind_const ($ᵗ List.Vector (List.Vector (BitVec 8) 320) S.N_opk) _)
              -- Swap `opkSkRaws` past `fillBagFn pSpk`
              refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun spkSkRaw =>
                EvalDistEq.bind_right (m := ProbComp) _ fun rSpk =>
                  EvalDistEq.bind_right (m := ProbComp) _ fun lrSeed =>
                    EvalDistEq.bind_right (m := ProbComp) _ fun rLr =>
                      probComp_bind_bind_swap ($ᵗ List.Vector (List.Vector (BitVec 8) 32) S.N_opk)
                        (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk) _) ?_
              -- Prepare updated `ds'`, `kst'`, `parts0`, `hInv'`
              have hik_eq : CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk)) =
                  clampScalar25519_32 (SignalPqxdh.word256ToBytes wSk) := by
                rw [← clampScalar25519_32_vecU8]
                congr 1
                rw [CryptoVerification.E2E.word256ToBytes_eq_toU8_keyToBytes32]; rfl
              have hreg_eq : CryptoVerification.SignalSession.le32Val (splitWord256_4_28 r256).1.toList =
                  bv256LowU32 r256 := (bv256LowU32_eq_le32Val r256).symm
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
              let regId := bv256LowU32 r256
              let ds' : KgModDriverState S ℓ :=
                { kgModDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
                  prinRegIds := (u, regId) :: ds.prinRegIds }
              let kst' : SignalPqxdh.KeyIndState S :=
                { kst with principals := (u.val, ({
                    secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk,
                    corrupted := false } : SignalPqxdh.PrincipalEntry)) :: kst.principals }
              have hu_not_spk : u ∉ pSpk := fun hm => hdup (hInv.2.2.2.2.1 u |>.mp hm).1
              have hu_not_opk : ∀ o : Fin S.N_opk, (u, o) ∉ pOpk :=
                fun o hm => hdup (hInv.2.2.2.2.2.1 u o |>.mp hm).1
              have hInv' : KgHopA2Inv S ds' kst' ((u, parts0) :: tapes) (u :: pSpk)
                  ((List.finRange S.N_opk).map (u, ·) ++ pOpk) := by
                obtain ⟨hpt, hndS, hndO, hT, hS, hO, hMS, hMO⟩ := hInv
                have hnd_new_opk : ((List.finRange S.N_opk).map (u, ·) ++ pOpk).Nodup := by
                  rw [List.nodup_append]
                  refine ⟨(List.nodup_finRange S.N_opk).map (fun _ _ h => (Prod.mk.inj h).2), hndO, ?_⟩
                  intro x hx y hy hxy
                  rcases List.mem_map.mp hx with ⟨o, _, rfl⟩
                  subst hxy
                  exact hu_not_opk o hy
                refine ⟨by simp [ds', kgModDrvMirror_prinTapes, hpt],
                  List.nodup_cons.mpr ⟨hu_not_spk, hndS⟩, hnd_new_opk, ?_, ?_, ?_, ?_, ?_⟩
                · intro u'
                  by_cases hu' : u' = u
                  · subst hu'; simp [kst']
                  · have hne : (u == u') = false := beq_false_of_ne (Ne.symm hu')
                    have hneV : (u.val == u'.val) = false := beq_false_of_ne (fun heq => hu' (Fin.ext heq.symm))
                    simp only [List.find?_cons, hne, kst', List.any_cons, hneV, Bool.false_or]
                    exact hT u'
                · intro u'
                  by_cases hu' : u' = u
                  · subst hu'
                    have hno_spk : ∀ j : Fin S.N_recv, kst.spkBundles.any (fun (k, _) => k == (u'.val, j.val)) = false := by
                      intro j
                      cases h : kst.spkBundles.any (fun (k, _) => k == (u'.val, j.val)) with
                      | false => rfl
                      | true => exact absurd (hMS u' j h) hdup
                    simp [kst', hno_spk]
                  · have hneV : (u.val == u'.val) = false := beq_false_of_ne (fun heq => hu' (Fin.ext heq.symm))
                    simp only [List.mem_cons, hu', false_or, kst', List.any_cons, hneV, Bool.false_or]
                    exact hS u'
                · intro u' o'
                  by_cases hu' : u' = u
                  · subst hu'
                    have hmem : (u', o') ∈ (List.finRange S.N_opk).map (u', ·) ++ pOpk :=
                      List.mem_append_left _ (List.mem_map.mpr ⟨o', List.mem_finRange o', rfl⟩)
                    have hno_opk : ∀ j : Fin S.N_recv, kst.opkEntries.any (fun (k, _) => k == (u'.val, j.val, o'.val)) = false := by
                      intro j
                      cases h : kst.opkEntries.any (fun (k, _) => k == (u'.val, j.val, o'.val)) with
                      | false => rfl
                      | true => exact absurd (hMO u' j o' h) hdup
                    simp [hmem, kst', hno_opk]
                  · have hnot : (u', o') ∉ (List.finRange S.N_opk).map (u, ·) := by
                      intro hm; rcases List.mem_map.mp hm with ⟨o, _, h⟩; exact hu' (Prod.mk.inj h).1.symm
                    have hneV : (u.val == u'.val) = false := beq_false_of_ne (fun heq => hu' (Fin.ext heq.symm))
                    simp only [List.mem_append, hnot, false_or, kst', List.any_cons, hneV, Bool.false_or]
                    exact hO u' o'
                · intro u' j h
                  have hprev := hMS u' j h
                  simp only [kst', List.any_cons, hprev, Bool.or_true]
                · intro u' j o' h
                  have hprev := hMO u' j o' h
                  simp only [kst', List.any_cons, hprev, Bool.or_true]
              -- Show LHS equals the `fillBagFn (u :: pSpk)` / `fillBagFn ((finRange).map (u,·) ++ pOpk)` LHS of `hih`
              have hih := hcont_k (.initPrinResp ikPk ikPk) ds' kst' [] ((u, parts0) :: tapes)
                (u :: pSpk) ((List.finRange S.N_opk).map (u, ·) ++ pOpk) hInv'
              refine EvalDistEq.trans ?_ hih
              simp only [fillBagFn, sampleKgSpkCoins, bind_assoc, pure_bind]
              refine EvalDistEq.bind_right _ fun spkSkRaw => ?_
              refine EvalDistEq.bind_right _ fun rSpk => ?_
              refine EvalDistEq.bind_right _ fun lrSeed => ?_
              refine EvalDistEq.bind_right _ fun rLr => ?_
              refine EvalDistEq.bind_right (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk) fun fSpk => ?_
              refine EvalDistEq.trans ?_
                (fillBagFn_append ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                  (fun _ => List.Vector.replicate 32 0#8) ((List.finRange S.N_opk).map (u, ·)) pOpk _).symm
              -- Rewrite `opkSkRaws` to `List.Vector.ofFn (fun o => opkSkRaws.get o)` then apply `evalDistEq_listVector_fillBagFn_map`
              have hvec_eta : ∀ (opkSkRaws : List.Vector (List.Vector (BitVec 8) 32) S.N_opk),
                  opkSkRaws = List.Vector.ofFn (fun o => opkSkRaws.get o) := fun v => by
                apply List.Vector.ext; intro o; simp
              have hlhs_rew :
                  (($ᵗ List.Vector (List.Vector (BitVec 8) 32) S.N_opk : ProbComp _) >>= fun opkSkRaws =>
                    fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                      (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                      (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode)
                        (k (.initPrinResp (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk))))
                          (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk))))))).run
                        { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u)
                            (.initPrinResp (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk))))
                              (P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk))))) with
                          prinTapes := (u, KeygenTapeParts.mk (word256ToVec32 wSk) (splitWord256_4_28 r256).1
                            spkSkRaw rSpk lrSeed lrPad rLr opkSkRaws otKyberTails) ::
                            (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes,
                          prinRegIds := (u, CryptoVerification.SignalSession.le32Val (splitWord256_4_28 r256).1.toList) ::
                            (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds }).run
                        { kst with principals := (u.val, ({
                            secIKA0 := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk)),
                            ikAPk := P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk))),
                            secIKAsign := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk)),
                            ikSignPk := P.x25519Base (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar (word256ToVec32 wSk))),
                            corrupted := false } : SignalPqxdh.PrincipalEntry)) :: kst.principals }).run >>=
                        fun y => cont₁ (y.1, [] ++ y.2)) =
                  (($ᵗ List.Vector (List.Vector (BitVec 8) 32) S.N_opk : ProbComp _) >>= fun opkSkRaws =>
                    fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                      (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                      (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode)
                        (k (.initPrinResp ikPk ikPk))).run
                        { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u) (.initPrinResp ikPk ikPk) with
                          prinTapes := (u, KeygenTapeParts.mk (word256ToVec32 wSk) (splitWord256_4_28 r256).1
                            spkSkRaw rSpk lrSeed lrPad rLr (List.Vector.ofFn (fun o => opkSkRaws.get o)) otKyberTails) ::
                            (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes,
                          prinRegIds := (u, regId) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds }).run
                        kst').run >>= fun y => cont₁ (y.1, [] ++ y.2)) := by
                refine congrArg (Bind.bind _) (funext fun opkSkRaws => ?_)
                rw [hik_eq, hreg_eq, ← hvec_eta opkSkRaws]
              rw [hlhs_rew]
              refine (evalDistEq_listVector_fillBagFn_map S.N_opk (u, ·)
                (fun _ _ h => (Prod.mk.inj h).2) (fun _ => List.Vector.replicate 32 0#8)
                (fun g => fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                  (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                    (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode)
                      (k (.initPrinResp ikPk ikPk))).run
                      { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u) (.initPrinResp ikPk ikPk) with
                        prinTapes := (u, KeygenTapeParts.mk (word256ToVec32 wSk) (splitWord256_4_28 r256).1
                          spkSkRaw rSpk lrSeed lrPad rLr (List.Vector.ofFn g) otKyberTails) ::
                          (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes,
                        prinRegIds := (u, regId) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds }).run
                      kst').run >>= fun y => cont₁ (y.1, [] ++ y.2))).trans ?_
              refine EvalDistEq.bind_right _ fun f₁ => ?_
              refine EvalDistEq.bind_right _ fun fOpk => ?_
              have hds_eq :
                  { kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk fOpk) (.initPrin u) (.initPrinResp ikPk ikPk) with
                    prinTapes := (u, KeygenTapeParts.mk (word256ToVec32 wSk) (splitWord256_4_28 r256).1
                      spkSkRaw rSpk lrSeed lrPad rLr (List.Vector.ofFn (fun o => f₁ (u, o))) otKyberTails) ::
                      (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes,
                    prinRegIds := (u, regId) :: (patchDs ds tapes pSpk pOpk fSpk fOpk).prinRegIds } =
                  patchDs ds' ((u, parts0) :: tapes) (u :: pSpk) ((List.finRange S.N_opk).map (u, ·) ++ pOpk)
                    (fun x => if x = u then (spkSkRaw, rSpk, lrSeed, rLr) else fSpk x)
                    (fun x => if x ∈ (List.finRange S.N_opk).map (u, ·) then f₁ x else fOpk x) := by
                symm
                simp only [patchDs, ds', kgModDrvMirror_with_prinTapes, List.map_cons]
                congr 1
                congr 1
                · congr 1
                  simp only [patchParts, parts0, List.mem_cons, true_or, ↓reduceIte]
                  congr 1
                  apply List.Vector.ext; intro o
                  have hm : (u, o) ∈ (List.finRange S.N_opk).map (u, ·) :=
                    List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩
                  simp [List.Vector.get_ofFn]
                · refine List.map_congr_left fun ⟨u', p'⟩ hp' => ?_
                  have hu'_ne : u' ≠ u := by
                    intro heq; subst heq
                    have hmem_f : (tapes.find? (fun x => x.1 == u')).isSome := by
                      cases hf : tapes.find? (fun x => x.1 == u') with
                      | some _ => rfl
                      | none =>
                          have := List.find?_eq_none.mp hf (u', p') hp'
                          simp at this
                    exact hdup ((hInv.2.2.2.1 u').mp hmem_f)
                  have hnot_map : ∀ o : Fin S.N_opk, (u', o) ∉ (List.finRange S.N_opk).map (u, ·) := by
                    intro o hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; exact hu'_ne (Prod.mk.inj h).1.symm
                  congr 1
                  simp only [patchParts, List.mem_cons, hu'_ne, false_or, ↓reduceIte]
                  congr 1
                  apply List.Vector.ext; intro o
                  simp only [List.Vector.get_ofFn, List.mem_append, hnot_map o, false_or, ↓reduceIte]
              rw [hds_eq]
        | genSPK u j =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.genSPK u j)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.genSPK u j)).run ds).run kst).run >>= _)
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
                    List.any_eq_true.mpr ⟨(idxU, uEntry), List.mem_of_find?_eq_some hfp, by simpa using List.find?_some hfp⟩
                  have htapes_isSome := (hInv.2.2.2.1 u).mpr hu_any
                  cases hft : tapes.find? (fun x => x.1 == u) with
                  | none => rw [hft] at htapes_isSome; cases htapes_isSome
                  | some tPair =>
                      rcases tPair with ⟨uT, pT⟩
                      have huT : uT = u := by simpa using List.find?_some hft
                      subst uT
                      have hu_spk : u ∈ pSpk := (hInv.2.2.2.2.1 u).mpr ⟨hu_any, fun j' => by
                        rw [hfin_recv_eq j' j]
                        cases h : kst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) with
                        | false => rfl
                        | true => exact absurd h hdup⟩
                      refine (fillBagFn_extract sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk u hu_spk hInv.2.1 _).trans ?_
                      have hinner : ∀ (c : KgSpkCoins),
                          let spkSk := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar c.1)
                          let spkPk := P.x25519Base spkSk
                          let spkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) (CryptoVerification.E2E.vecU8 c.2.1)
                          let pqPair := P.kemKeyGen (CryptoVerification.E2E.vecU8 c.2.2.1)
                          let pqspkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqPair.1) (CryptoVerification.E2E.vecU8 c.2.2.2)
                          let bEntry : SignalPqxdh.SpkBundleEntry :=
                            { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                              pqspkSk := pqPair.2, pqspkPk := pqPair.1, pqspkSig := pqspkSig }
                          let bnd : SignalPqxdh.PreKeyBundleInput :=
                            { ikB := uEntry.ikAPk, spkId := 1, spkB := spkPk, spkSig := spkSig,
                              opkB? := none, pqspkId := 1, pqspkB := pqPair.1, pqspkSig := pqspkSig }
                          let r := SignalPqxdh.KeyIndResponse.bundleResp bnd
                          let kst' : SignalPqxdh.KeyIndState S :=
                            { kst with spkBundles := ((u.val, j.val), bEntry) :: kst.spkBundles }
                          let ds' := kgModDrvMirror ds (.genSPK u j) r
                          (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) (pSpk.erase u) >>= fun fSpk =>
                            fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                              (fun _ => List.Vector.replicate 32 0#8) pOpk >>= fun fOpk =>
                              (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode) (k r)).run
                                (kgModDrvMirror (patchDs ds tapes pSpk pOpk
                                  (fun x => if x = u then c else fSpk x) fOpk) (.genSPK u j) r)).run
                                kst').run >>= fun y => cont₁ (y.1, [] ++ y.2)) =ᵈ
                          ((((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT mode) (k r)).run
                            ds').run kst').run >>= fun y => cont₂ (y.1, [] ++ y.2)) := by
                        intro c spkSk spkPk spkSig pqPair pqspkSig bEntry bnd r kst' ds'
                        let tapes' := tapes.map fun (u', p) =>
                          (u', if u' == u then setPartsSpk p c else p)
                        have hInv' : KgHopA2Inv S ds' kst' tapes' (pSpk.erase u) pOpk := by
                          obtain ⟨hpt, hndS, hndO, hT, hS, hO, hMS, hMO⟩ := hInv
                          refine ⟨by rw [kgModDrvMirror_prinTapes, hpt], hndS.erase u, hndO, ?_, ?_, hO, ?_, hMO⟩
                          · intro u'
                            have hfind' : (tapes'.find? (fun x => x.1 == u')).isSome =
                                (tapes.find? (fun x => x.1 == u')).isSome := by
                              dsimp only [tapes']
                              induction tapes with
                              | nil => rfl
                              | cons hd tl ih =>
                                  rcases hd with ⟨a, b⟩
                                  simp only [List.map_cons, List.find?_cons]
                                  cases a == u' <;> simp
                            rw [hfind']; exact hT u'
                          · intro u'
                            by_cases h : u' = u
                            · subst h
                              have hnot : u' ∉ pSpk.erase u' := hndS.not_mem_erase
                              simp only [hnot, false_iff, not_and]
                              intro _ hall
                              have hj := hall j
                              simp [kst'] at hj
                            · have hmem : (u' ∈ pSpk.erase u) ↔ u' ∈ pSpk := List.mem_erase_of_ne h
                              have hne : ∀ j' : Fin S.N_recv,
                                  (((u.val, j.val) == (u'.val, j'.val)) = false) := by
                                intro j'; apply beq_false_of_ne; intro heq
                                exact h (Fin.ext (Prod.mk.inj heq).1.symm)
                              rw [hmem]; simp only [kst', List.any_cons, hne, Bool.false_or]; exact hS u'
                          · intro u' j' hmem
                            simp only [kst', List.any_cons, Bool.or_eq_true, beq_iff_eq] at hmem
                            rcases hmem with heq | hprev
                            · have hu_eq : u' = u := Fin.ext (Prod.mk.inj heq).1.symm
                              subst hu_eq; exact hu_any
                            · exact hMS u' j' hprev
                        have hih := hcont_k r ds' kst' [] tapes' (pSpk.erase u) pOpk hInv'
                        refine EvalDistEq.trans ?_ hih
                        refine EvalDistEq.bind_right _ fun fSpk => EvalDistEq.bind_right _ fun fOpk => ?_
                        have hds_eq :
                            kgModDrvMirror (patchDs ds tapes pSpk pOpk
                              (fun x => if x = u then c else fSpk x) fOpk) (.genSPK u j) r =
                            patchDs ds' tapes' (pSpk.erase u) pOpk fSpk fOpk := by
                          simp only [patchDs, ds', tapes', kgModDrvMirror_with_prinTapes, List.map_map]
                          congr 1
                          refine List.map_congr_left fun ⟨u', p'⟩ _ => ?_
                          simp only [Function.comp_apply]
                          congr 1
                          exact (patchParts_erase_spk u' u pSpk pOpk hu_spk hInv.2.1 c fSpk fOpk p').symm
                        rw [hds_eq]
                      have hlhs_red : ∀ (c : KgSpkCoins)
                          (fSpk : Fin S.N_id → KgSpkCoins)
                          (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32),
                          (patchDs ds tapes pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk).prinTapes.find?
                            (fun x => x.1 == u) =
                          some (u, patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT) := by
                        intro c fSpk fOpk
                        dsimp only [patchDs]
                        rw [list_find?_map_fst_key tapes
                          (fun u' p => patchParts u' pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk p) u, hft]; rfl
                      have hparts_spk : ∀ (c : KgSpkCoins)
                          (fSpk : Fin S.N_id → KgSpkCoins)
                          (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32),
                          (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).spkSkRaw = c.1 ∧
                          (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).rSpk = c.2.1 ∧
                          (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).lrSeed = c.2.2.1 ∧
                          (patchParts u pSpk pOpk (fun x => if x = u then c else fSpk x) fOpk pT).rLr = c.2.2.2 := by
                        intro c fSpk fOpk; simp [patchParts, hu_spk]
                      refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) sampleKgSpkCoins fun c => by
                        simp only [st2_run_get_bind, hlhs_red, (hparts_spk c _ _).1, (hparts_spk c _ _).2.1,
                          (hparts_spk c _ _).2.2.1, (hparts_spk c _ _).2.2.2,
                          st2_run_lift_set_bind, st2_run_modify_bind,
                          StateT.run_pure, kgWriterT_run_pure, pure_bind]
                        exact hinner c) ?_
                      unfold sampleKgSpkCoins
                      simp only [bind_assoc, st2_run_lift_prob_bind, st2_run_lift_set_bind,
                        st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                      let stepSpk (spkSk rSpk : SignalPqxdh.Bytes)
                          (pqPair : SignalPqxdh.Bytes × SignalPqxdh.Bytes) (rLr : SignalPqxdh.Bytes) : ProbComp β :=
                        let spkPk := P.x25519Base spkSk
                        let spkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC spkPk) rSpk
                        let pqspkSig := P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqPair.1) rLr
                        let bEntry : SignalPqxdh.SpkBundleEntry :=
                          { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                            pqspkSk := pqPair.2, pqspkPk := pqPair.1, pqspkSig := pqspkSig }
                        let bnd : SignalPqxdh.PreKeyBundleInput :=
                          { ikB := uEntry.ikAPk, spkId := 1, spkB := spkPk, spkSig := spkSig,
                            opkB? := none, pqspkId := 1, pqspkB := pqPair.1, pqspkSig := pqspkSig }
                        let r := SignalPqxdh.KeyIndResponse.bundleResp bnd
                        (((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT mode) (k r)).run
                          (kgModDrvMirror ds (.genSPK u j) r)).run
                          { kst with spkBundles := ((u.val, j.val), bEntry) :: kst.spkBundles }).run >>=
                          fun y => cont₂ (y.1, [] ++ y.2)
                      change (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun v1 =>
                          ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v2 =>
                          ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v3 =>
                          ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v4 =>
                            stepSpk (CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v1))
                              (CryptoVerification.E2E.vecU8 v2) (P.kemKeyGen (CryptoVerification.E2E.vecU8 v3))
                              (CryptoVerification.E2E.vecU8 v4)) =ᵈ
                        (SignalPqxdh.sampleScalar32 >>= fun rawSpkSk =>
                          SignalPqxdh.sampleRandom64 >>= fun rSpk =>
                          SignalPqxdh.sampleKemKeyGen P >>= fun pqPair =>
                          SignalPqxdh.sampleRandom64 >>= fun rLr =>
                            stepSpk (clampScalar25519_32 rawSpkSk) rSpk pqPair rLr)
                      refine EvalDistEq.trans (evalDistEq_clampScalar_32_sampleScalar32 (fun spkSk =>
                        ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v2 =>
                        ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v3 =>
                        ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v4 =>
                          stepSpk spkSk (CryptoVerification.E2E.vecU8 v2) (P.kemKeyGen (CryptoVerification.E2E.vecU8 v3))
                            (CryptoVerification.E2E.vecU8 v4))) ?_
                      refine EvalDistEq.bind_right (m := ProbComp) SignalPqxdh.sampleScalar32 fun rawSpkSk => ?_
                      refine EvalDistEq.trans (evalDistEq_vecU8_64_sampleRandom64 (fun rSpk =>
                        ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v3 =>
                        ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v4 =>
                          stepSpk (clampScalar25519_32 rawSpkSk) rSpk (P.kemKeyGen (CryptoVerification.E2E.vecU8 v3))
                            (CryptoVerification.E2E.vecU8 v4))) ?_
                      refine EvalDistEq.bind_right (m := ProbComp) SignalPqxdh.sampleRandom64 fun rSpk => ?_
                      refine EvalDistEq.trans (evalDistEq_vecU8_64_sampleKemKeyGen P (fun pqPair =>
                        ($ᵗ List.Vector (BitVec 8) 64 : ProbComp _) >>= fun v4 =>
                          stepSpk (clampScalar25519_32 rawSpkSk) rSpk pqPair (CryptoVerification.E2E.vecU8 v4))) ?_
                      refine EvalDistEq.bind_right (m := ProbComp) (SignalPqxdh.sampleKemKeyGen P) fun pqPair => ?_
                      exact evalDistEq_vecU8_64_sampleRandom64 (fun rLr =>
                        stepSpk (clampScalar25519_32 rawSpkSk) rSpk pqPair rLr)
        | genOPK u j o =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.genOPK u j o)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.genOPK u j o)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_lift_get_bind]
            by_cases hdup : kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true
            · simp only [hdup, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
              by_cases hu_any : kst.principals.any (fun (idx, _) => idx == u.val) = true
              · have htapes_isSome := (hInv.2.2.2.1 u).mpr hu_any
                cases hft : tapes.find? (fun x => x.1 == u) with
                | none => rw [hft] at htapes_isSome; cases htapes_isSome
                | some tPair =>
                    rcases tPair with ⟨uT, pT⟩
                    have huT : uT = u := by simpa using List.find?_some hft
                    subst uT
                    have huo_mem : (u, o) ∈ pOpk := (hInv.2.2.2.2.2.1 u o).mpr ⟨hu_any, fun j' => by
                      rw [hfin_recv_eq j' j]
                      cases h : kst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) with
                      | false => rfl
                      | true => exact absurd h hdup⟩
                    -- Extract `(u, o)` from `fillBagFn pOpk` and pull `v` outside `fillBagFn pSpk`
                    refine (EvalDistEq.bind_right _ fun fSpk =>
                      fillBagFn_extract ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                        (fun _ => List.Vector.replicate 32 0#8) pOpk (u, o) huo_mem hInv.2.2.1 _).trans ?_
                    refine (probComp_bind_bind_swap _ ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _).trans ?_
                    -- Apply `hcont_k` INSIDE `fun v => ...`, then push `v` via `evalDistEq_clampScalar_32_sampleScalar32`!
                    have hinner : ∀ (v : List.Vector (BitVec 8) 32),
                        let opkSk := CryptoVerification.E2E.vecU8 (CryptoGames.Ratchet.clampScalar v)
                        let opkPk := P.x25519Base opkSk
                        let oEntry : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
                        let kst' : SignalPqxdh.KeyIndState S :=
                          { kst with opkEntries := ((u.val, j.val, o.val), oEntry) :: kst.opkEntries }
                        let ds' := kgModDrvMirror ds (.genOPK u j o) (.pkResp opkPk)
                        (fillBagFn sampleKgSpkCoins (fun _ => defaultKgSpkCoins) pSpk >>= fun fSpk =>
                          fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _)
                            (fun _ => List.Vector.replicate 32 0#8) (pOpk.erase (u, o)) >>= fun fOpk =>
                            (((simulateQ (kgModDrvImpl S ℓ X realPEParams P qep decT encT mode) (k (.pkResp opkPk))).run
                              (kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk
                                (fun x => if x = (u, o) then v else fOpk x)) (.genOPK u j o) (.pkResp opkPk))).run
                              kst').run >>= fun y => cont₁ (y.1, [] ++ y.2)) =ᵈ
                        ((((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT mode) (k (.pkResp opkPk))).run
                          ds').run kst').run >>= fun y => cont₂ (y.1, [] ++ y.2)) := by
                      intro v opkSk opkPk oEntry kst' ds'
                      let tapes' := tapes.map fun (u', p) =>
                        (u', if u' == u then setPartsOpk p o v else p)
                      have hInv' : KgHopA2Inv S ds' kst' tapes' pSpk (pOpk.erase (u, o)) := by
                        obtain ⟨hpt, hndS, hndO, hT, hS, hO, hMS, hMO⟩ := hInv
                        refine ⟨by rw [kgModDrvMirror_prinTapes, hpt], hndS, hndO.erase (u, o), ?_, hS, ?_, hMS, ?_⟩
                        · intro u'
                          have hfind' : (tapes'.find? (fun x => x.1 == u')).isSome =
                              (tapes.find? (fun x => x.1 == u')).isSome := by
                            dsimp only [tapes']
                            induction tapes with
                            | nil => rfl
                            | cons hd tl ih =>
                                rcases hd with ⟨a, b⟩
                                simp only [List.map_cons, List.find?_cons]
                                cases a == u' <;> simp
                          rw [hfind']; exact hT u'
                        · intro u' o'
                          by_cases h : (u', o') = (u, o)
                          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                            have hnot : (u', o') ∉ pOpk.erase (u', o') := hndO.not_mem_erase
                            simp only [hnot, false_iff, not_and]
                            intro _ hall
                            have hj := hall j
                            simp [kst'] at hj
                          · have hmem : ((u', o') ∈ pOpk.erase (u, o)) ↔ (u', o') ∈ pOpk :=
                              List.mem_erase_of_ne h
                            have hne : ∀ j' : Fin S.N_recv,
                                (((u.val, j.val, o.val) == (u'.val, j'.val, o'.val)) = false) := by
                              intro j'; apply beq_false_of_ne; intro heq
                              rcases Prod.mk.inj heq with ⟨hu_eq, hjo⟩
                              exact h (Prod.ext (Fin.ext hu_eq.symm) (Fin.ext (Prod.mk.inj hjo).2.symm))
                            rw [hmem]; simp only [kst', List.any_cons, hne, Bool.false_or]; exact hO u' o'
                        · intro u' j' o' hmem
                          simp only [kst', List.any_cons, Bool.or_eq_true, beq_iff_eq] at hmem
                          rcases hmem with heq | hprev
                          · have hu_eq : u' = u := Fin.ext (Prod.mk.inj heq).1.symm
                            subst hu_eq; exact hu_any
                          · exact hMO u' j' o' hprev
                      have hih := hcont_k (.pkResp opkPk) ds' kst' [] tapes' pSpk (pOpk.erase (u, o)) hInv'
                      refine EvalDistEq.trans ?_ hih
                      refine EvalDistEq.bind_right _ fun fSpk => EvalDistEq.bind_right _ fun fOpk => ?_
                      have hds_eq :
                          kgModDrvMirror (patchDs ds tapes pSpk pOpk fSpk
                            (fun x => if x = (u, o) then v else fOpk x)) (.genOPK u j o) (.pkResp opkPk) =
                          patchDs ds' tapes' pSpk (pOpk.erase (u, o)) fSpk fOpk := by
                        simp only [patchDs, ds', tapes', kgModDrvMirror_with_prinTapes, List.map_map]
                        congr 1
                        refine List.map_congr_left fun ⟨u', p'⟩ _ => ?_
                        simp only [Function.comp_apply]
                        congr 1
                        exact (patchParts_erase_opk u' u o pSpk pOpk huo_mem hInv.2.2.1 v fSpk fOpk p').symm
                      rw [hds_eq]
                    -- Reduce LHS lookup of `patchDs.prinTapes` at `u` and apply `hinner` + `evalDistEq_clampScalar_32_sampleScalar32`
                    have hlhs_red : ∀ (v : List.Vector (BitVec 8) 32)
                        (fSpk : Fin S.N_id → KgSpkCoins)
                        (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32),
                        (patchDs ds tapes pSpk pOpk fSpk
                          (fun x => if x = (u, o) then v else fOpk x)).prinTapes.find? (fun x => x.1 == u) =
                        some (u, patchParts u pSpk pOpk fSpk (fun x => if x = (u, o) then v else fOpk x) pT) := by
                      intro v fSpk fOpk
                      dsimp only [patchDs]
                      rw [list_find?_map_fst_key tapes
                        (fun u' p => patchParts u' pSpk pOpk fSpk (fun x => if x = (u, o) then v else fOpk x) p) u, hft]; rfl
                    have hopk_val : ∀ (v : List.Vector (BitVec 8) 32)
                        (fSpk : Fin S.N_id → KgSpkCoins)
                        (fOpk : Fin S.N_id × Fin S.N_opk → List.Vector (BitVec 8) 32),
                        (patchParts u pSpk pOpk fSpk (fun x => if x = (u, o) then v else fOpk x) pT).opkSkRaws.get o = v := by
                      intro v fSpk fOpk
                      simp [patchParts, huo_mem]
                    refine EvalDistEq.trans (EvalDistEq.bind_right (m := ProbComp) _ fun v => by
                      simp only [st2_run_get_bind, hlhs_red, hopk_val,
                        st2_run_lift_set_bind, st2_run_modify_bind,
                        StateT.run_pure, kgWriterT_run_pure, pure_bind]
                      exact hinner v) ?_
                    simp only [hu_any, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      bind_assoc, st2_run_lift_prob_bind, st2_run_lift_set_bind,
                      st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, pure_bind]
                    let stepOpk (opkSk : SignalPqxdh.Bytes) : ProbComp β :=
                      let opkPk := P.x25519Base opkSk
                      let oEntry : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
                      (((simulateQ (kgLazyDrvImpl S ℓ X realPEParams P qep decT encT mode)
                        (k (.pkResp opkPk))).run
                        (kgModDrvMirror ds (.genOPK u j o) (.pkResp opkPk))).run
                        { kst with opkEntries := ((u.val, j.val, o.val), oEntry) :: kst.opkEntries }).run >>=
                        fun y => cont₂ (y.1, [] ++ y.2)
                    exact evalDistEq_clampScalar_32_sampleScalar32 stepOpk
              · -- `u` not initialized: `tapes.find? u = none`, both return `.noneResp`
                have hnone : tapes.find? (fun x => x.1 == u) = none := by
                  cases hf : tapes.find? (fun x => x.1 == u) with
                  | none => rfl
                  | some _ => exact absurd ((hInv.2.2.2.1 u).mp (by simp [hf])) hu_any
                have hfind_none : ∀ fSpk fOpk,
                    (patchDs ds tapes pSpk pOpk fSpk fOpk).prinTapes.find? (fun x => x.1 == u) = none := by
                  intro fSpk fOpk; simp [patchDs, hnone]
                simp only [st2_run_get_bind, hfind_none, hu_any, Bool.not_false, ↓reduceIte,
                  StateT.run_pure, kgWriterT_run_pure, pure_bind]
                exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
        | initiateOPK u i bnd =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.initiateOPK u i bnd)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.initiateOPK u i bnd)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_get_bind, patchDs]
            by_cases hc : (bnd.opkB?.isNone || !CryptoVerification.E2E.bhDrvInitiateIkOk P ds.toModelDriverBase bnd) = true
            · simp only [hc, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hopA2_initiate_step P (.sendOPK u i) u bnd (.initiateOPK u i bnd) ds kst tapes pSpk pOpk hInv _ _
                (fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv')
        | initiateNoOPK u i bnd =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.initiateNoOPK u i bnd)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.initiateNoOPK u i bnd)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_get_bind, patchDs]
            by_cases hc : (bnd.opkB?.isSome || !CryptoVerification.E2E.bhDrvInitiateIkOk P ds.toModelDriverBase bnd) = true
            · simp only [hc, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hopA2_initiate_step P (.sendNoOPK u i) u bnd (.initiateNoOPK u i bnd) ds kst tapes pSpk pOpk hInv _ _
                (fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv')
        | acceptOPK k' j o hdr =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.acceptOPK k' j o hdr)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.acceptOPK k' j o hdr)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_get_bind, patchDs]
            by_cases hc : (!CryptoVerification.E2E.bhDrvAcceptIkOk ds.toModelDriverBase hdr ||
                CryptoVerification.E2E.keygenOpkRespPromoted ds.instMeta k' j o) = true
            · simp only [hc, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hopA2_acceptOpk_step P k' j o hdr ds kst tapes pSpk pOpk hInv _ _
                (fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv')
        | acceptNoOPK k' j rIdx hdr =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.acceptNoOPK k' j rIdx hdr)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.acceptNoOPK k' j rIdx hdr)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_get_bind, patchDs]
            by_cases hc : (!CryptoVerification.E2E.bhDrvAcceptIkOk ds.toModelDriverBase hdr) = true
            · simp only [hc, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hopA2_acceptNoOpk_step P k' j rIdx hdr ds kst tapes pSpk pOpk hInv _ _
                (fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv')
        | roQuery secrets =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.roQuery secrets)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.roQuery secrets)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_lift_get_bind, st2_run_lift_prob_bind,
              evalHkdfOrRo_false_pure, pure_bind, st2_run_lift_set_bind,
              StateT.run_pure, kgWriterT_run_pure]
            exact hcont_k (.drKeyResp (P.hkdfDerive96 secrets)) ds { kst with roCache := kst.roCache } []
              tapes pSpk pOpk (kgHopA2Inv_of_same_keys hInv hInv.1 rfl rfl rfl)
        | corruptIK u =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.corruptIK u)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.corruptIK u)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            simp only [st2_run_get_bind, patchDs]
            by_cases hc : CryptoVerification.E2E.bhNoOpkRespPromoted ds.instMeta u = true
            · simp only [hc, ↓reduceIte, StateT.run_pure, kgWriterT_run_pure, pure_bind]
              exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              have hki : ∃ r st',
                  ((SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)).run kst) = pure (r, st') ∧
                  st'.principals.map Prod.fst = kst.principals.map Prod.fst ∧
                  st'.spkBundles = kst.spkBundles ∧ st'.opkEntries = kst.opkEntries := by
                unfold SignalPqxdh.pqxdhKeyIndImpl
                simp only [StateT.run_bind, StateT.run_get, pure_bind]
                cases kst.principals.find? (fun (idx, _) => idx == u.val) with
                | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
                | some p =>
                    exact ⟨.corrResp p.2.secIKA0 p.2.secIKAsign,
                      { kst with principals := kst.principals.map fun (idx, e) =>
                          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e) },
                      by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                      list_map_fst_if_update kst.principals u.val (fun e => { e with corrupted := true }),
                      rfl, rfl⟩
              obtain ⟨r, st', hki_eq, hp', hs', ho'⟩ := hki
              simp only [st2_run_lift_liftStateT_bind, hki_eq, pure_bind,
                st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure, kgModDrvMirror_with_prinTapes]
              exact hcont_k r (kgModDrvMirror ds (.corruptIK u) r) st' [] tapes pSpk pOpk
                (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1]) hp'
                  (by rw [hs']) (by rw [ho']))
        | revealSessionKey sid =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.revealSessionKey sid)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.revealSessionKey sid)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            have hki : ∃ r st',
                ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSessionKey sid)).run kst) = pure (r, st') ∧
                st'.principals = kst.principals ∧ st'.spkBundles = kst.spkBundles ∧
                st'.opkEntries = kst.opkEntries := by
              unfold SignalPqxdh.pqxdhKeyIndImpl
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases kst.sessions.find? (fun e => e.sid == sid) with
              | some e =>
                  by_cases ht : e.tested = true
                  · simp only [ht, ↓reduceIte]; exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
                  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨.drKeyResp e.drKeyReal,
                      { kst with sessions := kst.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s },
                      by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind], rfl, rfl, rfl⟩
              | none =>
                  cases kst.respSessions.find? (fun r => r.sid == sid) with
                  | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
                  | some r =>
                      by_cases ht : r.tested = true
                      · simp only [ht, ↓reduceIte]; exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
                      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨.drKeyResp r.drKeyReal,
                          { kst with respSessions := kst.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x },
                          by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind], rfl, rfl, rfl⟩
            obtain ⟨r, st', hki_eq, hp', hs', ho'⟩ := hki
            simp only [st2_run_lift_liftStateT_bind, hki_eq, pure_bind,
              st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont_k r (kgModDrvMirror ds (.revealSessionKey sid) r) st' [] tapes pSpk pOpk
              (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1])
                (by rw [hp']) (by rw [hs']) (by rw [ho']))
        | revealSpkSk u j =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.revealSpkSk u j)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.revealSpkSk u j)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            have hki : ∃ r st',
                ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u j)).run kst) = pure (r, st') ∧
                st'.principals = kst.principals ∧
                st'.spkBundles.map Prod.fst = kst.spkBundles.map Prod.fst ∧
                st'.opkEntries = kst.opkEntries := by
              unfold SignalPqxdh.pqxdhKeyIndImpl
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases kst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
              | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
              | some b =>
                  exact ⟨.spkSkResp b.2.spkSk,
                    { kst with spkBundles := kst.spkBundles.map fun (idx, e) =>
                        if idx == (u.val, j.val) then (idx, { e with revealed := true }) else (idx, e) },
                    by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                    rfl, list_map_fst_if_update kst.spkBundles (u.val, j.val) (fun e => { e with revealed := true }), rfl⟩
            obtain ⟨r, st', hki_eq, hp', hs', ho'⟩ := hki
            simp only [st2_run_lift_liftStateT_bind, hki_eq, pure_bind,
              st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont_k r (kgModDrvMirror ds (.revealSpkSk u j) r) st' [] tapes pSpk pOpk
              (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1])
                (by rw [hp']) hs' (by rw [ho']))
        | registerKey sk =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.registerKey sk)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.registerKey sk)).run ds).run kst).run >>= _)
            unfold kgModDrvKeygenKiM kgLazyDrvKeygenKiM
            have hki : ∃ r st',
                ((SignalPqxdh.pqxdhKeyIndImpl false S P (.registerKey sk)).run kst) = pure (r, st') ∧
                st'.principals = kst.principals ∧ st'.spkBundles = kst.spkBundles ∧
                st'.opkEntries = kst.opkEntries := by
              unfold SignalPqxdh.pqxdhKeyIndImpl
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases SignalPqxdh.registerAdvKey P kst.advKeys sk with
              | none => exact ⟨.noneResp, kst, rfl, rfl, rfl, rfl⟩
              | some p =>
                  exact ⟨.pkResp p.1, { kst with advKeys := p.2 },
                    by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind],
                    rfl, rfl, rfl⟩
            obtain ⟨r, st', hki_eq, hp', hs', ho'⟩ := hki
            simp only [st2_run_lift_liftStateT_bind, hki_eq, pure_bind,
              st2_run_modify_bind, StateT.run_pure, kgWriterT_run_pure]
            exact hcont_k r (kgModDrvMirror ds (.registerKey sk) r) st' [] tapes pSpk pOpk
              (kgHopA2Inv_of_same_keys hInv (by rw [kgModDrvMirror_prinTapes, hInv.1])
                (by rw [hp']) (by rw [hs']) (by rw [ho']))
        | testSession sid =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P (.testSession sid)).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P (.testSession sid)).run ds).run kst).run >>= _)
            simp only [kgModDrvKeygenKiM, kgLazyDrvKeygenKiM, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
        | revealDhSecrets =>
            change (fillBagFn sampleKgSpkCoins _ pSpk >>= fun fSpk =>
              fillBagFn ($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) _ pOpk >>= fun fOpk =>
                (((kgModDrvKeygenKiM S ℓ P .revealDhSecrets).run
                  (patchDs ds tapes pSpk pOpk fSpk fOpk)).run kst).run >>= _) =ᵈ
              ((((kgLazyDrvKeygenKiM S ℓ P .revealDhSecrets).run ds).run kst).run >>= _)
            simp only [kgModDrvKeygenKiM, kgLazyDrvKeygenKiM, StateT.run_pure, kgWriterT_run_pure, pure_bind]
            exact hcont_k .noneResp ds kst [] tapes pSpk pOpk hInv
      · -- 3. Control query (`startDR`)
        cases t_ctl with
        | startDR sid =>
            exact hopA2_start_step X realPEParams P mode sid ds kst tapes pSpk pOpk hInv _ _
              (fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv')
      · -- 4. SM query
        exact hopA2_sm_step X realPEParams decT encT t_sm ds kst tapes pSpk pOpk hInv _ _
          (fun r ds' kst' w hInv' => hcont_k r ds' kst' w tapes pSpk pOpk hInv')

theorem hopA2_modelCoinLogged_eq_lazyModelCoinLogged {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (hSetup : SetupMatchesKeygen S)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    keygenModelExpCoinLogged S ℓ qep decT encT A =ᵈ
      keygenLazyModelExpCoinLogged S ℓ qep decT encT A := by
  unfold keygenModelExpCoinLogged keygenLazyModelExpCoinLogged
  simp only [kgWriterT_run_bind, kgWriterT_run_liftM, bind_map_left, List.nil_append,
    Prod.mk.eta, show (fun x : Bool × List (BitVec 512) => x) = id from rfl, id_map]
  refine EvalDistEq.bind_right _ fun b => ?_
  have hcps := hopA2_cps S ℓ qep hSetup decT encT (fun _ _ _ _ _ => some b) A.run
    {} (SignalPqxdh.KeyIndState.empty S true) [] [] [] (kgHopA2Inv_empty S ℓ)
    (fun (((b', ds), st), w) =>
      (if !allTestedSessionsFresh (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) st then
        (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool)
      else pure (b' == b || kgModDriverSomeInstanceWon ds b)).run >>=
        pure ∘ fun x => (x.1, w ++ x.2))
    (fun (((b', ds), st), w) =>
      (if !allTestedSessionsFresh (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen) st then
        (liftM ($ᵗ Bool : ProbComp Bool) : CoinLogM Bool)
      else pure (b' == b || kgModDriverSomeInstanceWon ds b)).run >>=
        pure ∘ fun x => (x.1, w ++ x.2))
    (fun b' ds' kst' w pt _ => by
      dsimp only
      have hwon : kgModDriverSomeInstanceWon { ds' with prinTapes := pt } b =
          kgModDriverSomeInstanceWon ds' b := rfl
      rw [hwon])
  simp only [fillBagFn, pure_bind, patchDs, List.map_nil] at hcps
  simpa only [kgWriterT_run_bind, map_eq_bind_pure_comp] using hcps

theorem hopA012_flagged_sendTapes_eq_lazyModelCoinLogged {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (hℓ : ℓ < 10 ^ 6)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          decT encT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        keygenLazyModelExpCoinLogged S ℓ qep decT encT A) := by
  rw [hopA0_flagged_sendTapes_eq_cliCoinLogged]
  have h12 :
      keygenCliExpCoinLogged S run₀ realMathOracles realPEParamsWithKeygen ℓ qep decT encT A =ᵈ
        keygenLazyModelExpCoinLogged S ℓ qep decT encT A :=
    (hopA1_cliCoinLogged_eq_modelCoinLogged S ℓ qep hSetup hP hℓ run₀ hSpec hKg hDir decT encT A).trans
      (hopA2_modelCoinLogged_eq_lazyModelCoinLogged S ℓ qep hSetup decT encT A)
  simpa only [map_eq_bind_pure_comp] using h12.bind_left (pure ∘ Prod.map id (List.map coinBytes))

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
