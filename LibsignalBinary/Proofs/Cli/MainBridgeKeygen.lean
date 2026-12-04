/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-!
# `keygen` Pure Model ↔ `commitStoresEntries` Bridge & `DirReadEquiv` Framing (`Cli.MainBridgeKeygen`)

Proves:
1. `keygenStoresFinal_commit_valid_for` & `keygenStoresFinal_commit_valid`:
   `CommitStoresValidBounded 409` for `keygenStoresFinal` on `pqKeygenInputsFor addr n t`
   (`ValidCliAddress addr`, `0 ≤ n ≤ 100`), using 3-tier path validation (`public/<subdir>/<id>`).
2. `keygenStoresFinal_fsView_eq_for` & `keygenStoresFinal_fsView_eq`:
   exact `fsView` equality between committing `keygenStoresFinal` and
   `filesOf (encodeKeygenOutFor realPEParams addr st pub t.toList)`.
3. `cli_bridge_keygen_for_ok` & `cli_bridge_keygen_ok` (`0-sorry` assembly): discharges
   `CliSpecPqxdhKeygenForOrExcusedAbort` and `CliSpecPqxdhKeygenOrExcusedAbort` from `C18`'s
   adequacy callback + (1) + (2).
4. `dirReadEquiv_cliRun`: proves `CliSpecDirReadEquiv` (`C19`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridgeKeygen

open Arm64
open Arm64.Process (ElfImage initFsState bytesOfString)
open Carbon (ValidRelFilePath cStringOfBytes updateFsEntries)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey PrivateKey SignalMessage)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.E2E (
  UnreachedPqxdhPrimitives djbKey keyPairOf kyberKey partyAddressName wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (
  encodeVarintAux encodeVarint encodeKey encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Uint32Field encodeProto3Fixed64Field le64Bytes
)
open CryptoVerification.SignalSession (
  Address CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
  CliSpecDirReadEquiv CliSpecPqxdhKeygenOrExcusedAbort
  Inputs Outcome OutcomeMatchesModelExceptPath OutcomeOrExcusedAbort
  addressFile bundleDir coinsFile identityKeyPairFile registrationIdFile
  signedPreKeyFile oneTimePreKeyFile oneTimeKyberPreKeyFile lastResortKyberPreKeyFile
  publicIdentityKeyFile publicRegistrationIdFile publicSignedPreKeyFile
  publicOneTimePreKeyFile publicOneTimeKyberPreKeyFile publicLastResortKyberPreKeyFile
  cliProcessInputs cliRun dirsFold encodeDirForNoEmptyBaseKeys
  encodeKeygenOut encodeKeygenOutFor encodePublicDir fileOfEntry filesFold filesOf fsView
  keygenTapeLen kyberRecordBytes le32 NoFiles observe oneTimeRecordBytes partyAddress partyDirs
  pqInitInputs pqKeygenExpectedOutcome pqKeygenInputs pqKeygenInputsFor pqKeygenModel
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome publicBundleOf realPEParams
  signedRecordBytes stdinCapBytes stdioPaths stride4Bytes64 textBytes initFsState_entries
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes StoresState)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten decimalBytes_no_nul
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirEffectivePath dirUpsert regIdFileBytes idKeyPairFileBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  pubDirBytes CommitEntryValid commitDirChanges CommitDirValid
  totalStoresEntries commitStoresEntries CommitStoresValidBounded
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (KEYGEN_MAX_COMMIT_ENTRIES)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenCoinsOff tapeSliceVec keygenCurveKeyPair keygenKyberPair keygenKyberRecord
  keygenAddressFileBytes keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix
  keygenStoresFinal
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  ext_pathBytes_eq ext_decimalBytes_eq cStringOfBytes_decimalBytes cStringOfBytes_pathBytes
  cStringOfBytes_static ValidComp normalizePath_single normalizePath_pair normalizePath_triple
  validRelFilePath_single validRelFilePath_pair validRelFilePath_triple
  ancestorWalkErrno_single ancestorWalkErrno_pair ancestorWalkErrno_triple
  validComp_toString_u32 validComp_storeDirs
  revLookup revLookup_append dirChangesToFiles storesChangesToFiles
)
open LibsignalBinary.Proofs.Cli.Spec (CliExtendedForTwins)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress validCliAddress_partyAddress validAddressPair_partyAddress
  addrOfParty_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  pqInitInputsFor pqInitInputsFRawFor pqInitInputsFor_partyAddress
  pqSendInputsFor_partyAddress pqRecvInputsFor_partyAddress
  pqInitModelFor_eq pqSendModelFor_partyAddress pqRecvWhisperModelFor_partyAddress
  pqRecvPrekeyModelFor_partyAddress pqxdhExpectedOutcomeFor_partyAddress
  outcomeMatchesModelExceptPathFor_partyAddress
  pqKeygenExpectedOutcomeFor CliSpecPqxdhKeygenForOrExcusedAbort cliSpecPqxdhKeygen_of_for
  bytesOfString_cStringOfBytes validCliAddress_text_bytes_split
  validCliAddress_text_length textBytes_validCliAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle toString_nat_inj validComp_rootFiles
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (publicBundleOf_withinCap_and_parse)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  canonical_bytes_length_le pksmParse_canonical_bytes
)

/-! ## 1. Pure Helpers: Clamping, Address Text, Record Length Bounds, & Explicit `keygenStoresPrefix` -/

private theorem clampScalar_idemp (k : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar k) = clampScalar k := by
  have h0 : ∀ b : BitVec 8, (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by decide
  have h31 : ∀ b : BitVec 8, (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by decide
  apply List.Vector.ext; intro i
  unfold clampScalar
  by_cases h31i : i = 31
  · subst h31i
    simp only [List.Vector.get_set_same, List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0), h31]
  · by_cases h0i : i = 0
    · subst h0i
      simp only [List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0),
        List.Vector.get_set_same, h0]
    · simp only [List.Vector.get_set_of_ne (Ne.symm h31i), List.Vector.get_set_of_ne (Ne.symm h0i)]

private theorem keygenCurveKeyPair_priv (tape : List (BitVec 8)) (off : Nat) :
    (keygenCurveKeyPair tape off).privateKey.bytes = clampScalar (tapeSliceVec tape off 32) := by
  unfold keygenCurveKeyPair keyPairOf
  dsimp only
  exact clampScalar_idemp _

private theorem addressTextBytes_validCliAddress {addr : Address} (haddr : ValidCliAddress addr) :
    addressTextBytes (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) = textBytes addr.text := by
  have hdev_toNat : (BitVec.ofNat 8 addr.device).toNat = addr.device := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := haddr.2.2; omega)]
  have hdec_bytes : bytesOfString (toString addr.device) = decimalBytes addr.device := by
    rw [← cStringOfBytes_decimalBytes addr.device, bytesOfString_cStringOfBytes]
  rw [textBytes_validCliAddress haddr, validCliAddress_text_bytes_split, hdec_bytes]
  unfold addressTextBytes
  rw [hdev_toNat]

private theorem encodeVarintAux_length_le : ∀ (k : Nat) (v : BitVec 64),
    (encodeVarintAux k v).length ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, v => by
    unfold encodeVarintAux
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (encodeVarintAux_length_le k _)

private theorem encodeVarint_length_le (v : BitVec 64) : (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_length_le 10 v

private theorem encodeProto3Uint32Field_length_le (tag : Nat) (v : BitVec 32) :
    (encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold encodeProto3Uint32Field
  split
  · simp
  · unfold encodeUint32Field encodeKey
    simp only [List.length_append]
    have h1 := encodeVarint_length_le (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.varint.toNat))
    have h2 := encodeVarint_length_le (v.zeroExtend 64)
    omega

private theorem encodeProto3BytesField_length_le (tag : Nat) (bs : List (BitVec 8)) :
    (encodeProto3BytesField tag bs).length ≤ 20 + bs.length := by
  unfold encodeProto3BytesField
  split
  · simp
  · unfold encodeBytesField encodeKey
    simp only [List.length_append]
    have h1 := encodeVarint_length_le (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.lengthDelimited.toNat))
    have h2 := encodeVarint_length_le (BitVec.ofNat 64 bs.length)
    omega

private theorem encodeProto3Fixed64Field_length_le (tag : Nat) (v : BitVec 64) :
    (encodeProto3Fixed64Field tag v).length ≤ 18 := by
  unfold encodeProto3Fixed64Field
  split
  · simp
  · unfold encodeKey le64Bytes
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := encodeVarint_length_le (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.sixtyFourBit.toNat))
    omega

private theorem dirUpsert_eq_append_of_not_mem {ch : DirChanges} {k v : List (BitVec 8)}
    (h : ∀ kv ∈ ch, kv.1 ≠ k) :
    dirUpsert ch k v = ch ++ [(k, v)] := by
  induction ch with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    have hne : k' ≠ k := h (k', v') (List.mem_cons_self ..)
    simp only [dirUpsert, hne, ↓reduceIte, List.cons_append]
    exact congrArg ((k', v') :: ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem decimalBytes_inj {a b : Nat} (h : decimalBytes a = decimalBytes b) : a = b := by
  have hs := congrArg cStringOfBytes h
  rw [cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes] at hs
  exact toString_nat_inj hs

private noncomputable def kgOpkEntries (tape : List (BitVec 8)) (n : Nat) : DirChanges :=
  (List.range n).map fun k =>
    let opkId := BitVec.ofNat 32 (k + 1)
    let opkKp := keygenCurveKeyPair tape (keygenCoinsOff k)
    (decimalBytes opkId.toNat,
      PreKeyRecordStructure.encode ⟨opkId, opkKp.publicKey.serialize, opkKp.privateKey.bytes.toList⟩)

private noncomputable def kgKotEntries (idPriv : PrivateKey) (tape : List (BitVec 8)) (n : Nat) :
    DirChanges :=
  (List.range n).map fun k =>
    let off := keygenCoinsOff k
    let kotId := BitVec.ofNat 32 (k + 2)
    let kotRec := keygenKyberRecord idPriv tape kotId (off + 32) (off + 288)
    (decimalBytes kotId.toNat, SignedPreKeyRecordStructure.encode kotRec)

private noncomputable def kgPubLoopEntries (idPriv : PrivateKey) (tape : List (BitVec 8)) (n : Nat) :
    DirChanges :=
  ((List.range n).map fun k =>
    let off := keygenCoinsOff k
    let opkId := BitVec.ofNat 32 (k + 1)
    let opkKp := keygenCurveKeyPair tape off
    let kotId := BitVec.ofNat 32 (k + 2)
    let kotRec := keygenKyberRecord idPriv tape kotId (off + 32) (off + 288)
    [(pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat),
        le32 opkId ++ opkKp.publicKey.serialize),
     (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat),
        le32 kotId ++ kotRec.publicKey ++ kotRec.signature)]).flatten

private theorem bv32_toNat_small {m : Nat} (hm : m < 2 ^ 32) : (BitVec.ofNat 32 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

private theorem pathBytes_inj_dir_or_name {d1 d2 n1 n2 : List (BitVec 8)}
    (hd1 : ValidComp (cStringOfBytes d1)) (hn1 : ValidComp (cStringOfBytes n1))
    (hd2 : ValidComp (cStringOfBytes d2)) (hn2 : ValidComp (cStringOfBytes n2))
    (h : pathBytes d1 n1 = pathBytes d2 n2) :
    cStringOfBytes d1 = cStringOfBytes d2 ∧ cStringOfBytes n1 = cStringOfBytes n2 := by
  have hs := congrArg (fun bs => normalizePath (cStringOfBytes bs)) h
  rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes,
      normalizePath_pair hd1 hn1, normalizePath_pair hd2 hn2] at hs
  injection hs with h1 h2; injection h2 with h3 _
  exact ⟨h1, h3⟩

private theorem keygenStoresPrefix_eq (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat, k ≤ 100 →
      keygenStoresPrefix meName meDev tape k =
        let pre := keygenStoresAfterPrelude meName meDev tape
        let idPriv := (keygenCurveKeyPair tape 0).privateKey
        { pre with
          kyberOneTime := kgKotEntries idPriv tape k
          oneTime := kgOpkEntries tape k
          pubDir := pre.pubDir ++ kgPubLoopEntries idPriv tape k } := by
  obtain ⟨_, _, vc_spk, vc_opk, vc_kot, vc_klr, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  have hspk_sub : cStringOfBytes keygenSignedPreKeysSubdirBytes = "signed-pre-keys" := by decide
  have hpub_id : cStringOfBytes keygenPubIdentityKeyFileBytes = "identity-key" := by decide
  have hopk_vc : ValidComp (cStringOfBytes oneTimePreKeysDirBytes) := by
    rw [hs.2.2.2.2.2.2.2.1]; exact vc_opk
  have hkot_vc : ValidComp (cStringOfBytes oneTimeKyberDirBytes) := by
    rw [hs.2.2.2.2.2.2.2.2.1]; exact vc_kot
  have hspk_vc : ValidComp (cStringOfBytes keygenSignedPreKeysSubdirBytes) := by
    rw [hspk_sub]; exact vc_spk
  have hklr_vc : ValidComp (cStringOfBytes lastResortKyberDirBytes) := by
    rw [hs.2.2.2.2.2.2.2.2.2.1]; exact vc_klr
  intro k; induction k with
  | zero =>
    intro _
    simp [keygenStoresPrefix, kgKotEntries, kgOpkEntries, kgPubLoopEntries,
      keygenStoresAfterPrelude]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    dsimp only [keygenStoresPrefix]
    rw [ihk]
    dsimp only [keygenStepKyberStores, keygenStepOpkStores]
    let pre := keygenStoresAfterPrelude meName meDev tape
    let idPriv := (keygenCurveKeyPair tape 0).privateKey
    let opkId := BitVec.ofNat 32 (k + 1)
    let kotId := BitVec.ofNat 32 (k + 2)
    have hopk_nm : ∀ kv ∈ kgOpkEntries tape k, kv.1 ≠ decimalBytes opkId.toNat := by
      intro kv hkv heq
      rcases List.mem_map.mp hkv with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hj_eq := decimalBytes_inj heq
      rw [bv32_toNat_small (by omega), bv32_toNat_small (by omega)] at hj_eq
      omega
    have hkot_nm : ∀ kv ∈ kgKotEntries idPriv tape k, kv.1 ≠ decimalBytes kotId.toNat := by
      intro kv hkv heq
      rcases List.mem_map.mp hkv with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hj_eq := decimalBytes_inj heq
      rw [bv32_toNat_small (by omega), bv32_toNat_small (by omega)] at hj_eq
      omega
    have hpre_ne_pub : ∀ (d : List (BitVec 8)) (id : BitVec 32),
        (cStringOfBytes d = "one-time-pre-keys" ∨ cStringOfBytes d = "one-time-kyber-pre-keys") →
        ∀ kv ∈ pre.pubDir, kv.1 ≠ pathBytes d (decimalBytes id.toNat) := by
      intro d id hd kv hkv heq
      have hvc_d : ValidComp (cStringOfBytes d) := hd.elim (fun h => h ▸ vc_opk) (fun h => h ▸ vc_kot)
      have hvc_id : ValidComp (cStringOfBytes (decimalBytes id.toNat)) := by
        rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 id
      have hnorm_rhs : normalizePath (cStringOfBytes (pathBytes d (decimalBytes id.toNat))) =
          [cStringOfBytes d, toString id.toNat] := by
        rw [cStringOfBytes_pathBytes, cStringOfBytes_decimalBytes]
        exact normalizePath_pair hvc_d (validComp_toString_u32 id)
      dsimp only [pre, keygenStoresAfterPrelude] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl
      · have := congrArg (fun bs => normalizePath (cStringOfBytes bs)) heq
        rw [hpub_id, normalizePath_single ⟨by decide, by decide, by decide, by decide, by decide⟩,
            hnorm_rhs] at this
        simp at this
      · have := congrArg (fun bs => normalizePath (cStringOfBytes bs)) heq
        rw [hs.2.2.1, normalizePath_single validComp_rootFiles.2.2.1, hnorm_rhs] at this
        simp at this
      · have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hspk_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 1#32) hvc_d hvc_id heq
        rw [hspk_sub] at hd_eq
        rcases hd with h | h <;> (rw [h] at hd_eq; simp at hd_eq)
      · have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hklr_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 1#32) hvc_d hvc_id heq
        rw [hs.2.2.2.2.2.2.2.2.2.1] at hd_eq
        rcases hd with h | h <;> (rw [h] at hd_eq; simp at hd_eq)
    have hloop_ne_opk : ∀ kv ∈ kgPubLoopEntries idPriv tape k,
        kv.1 ≠ pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat) := by
      intro kv hkv heq
      rw [kgPubLoopEntries, List.mem_flatten] at hkv
      rcases hkv with ⟨pair, hpair, hkv_p⟩
      rcases List.mem_map.mp hpair with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv_p
      rcases hkv_p with rfl | rfl
      · have ⟨_, hn_eq⟩ := pathBytes_inj_dir_or_name hopk_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 (BitVec.ofNat 32 (j + 1)))
          hopk_vc (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 opkId) heq
        rw [cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes] at hn_eq
        have hj_eq := toString_nat_inj hn_eq
        rw [bv32_toNat_small (by omega), bv32_toNat_small (by omega)] at hj_eq
        omega
      · have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hkot_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 (BitVec.ofNat 32 (j + 2)))
          hopk_vc (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 opkId) heq
        rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1] at hd_eq; simp at hd_eq
    have hloop_ne_kot : ∀ kv ∈ kgPubLoopEntries idPriv tape k,
        kv.1 ≠ pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat) := by
      intro kv hkv heq
      rw [kgPubLoopEntries, List.mem_flatten] at hkv
      rcases hkv with ⟨pair, hpair, hkv_p⟩
      rcases List.mem_map.mp hpair with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv_p
      rcases hkv_p with rfl | rfl
      · have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hopk_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 (BitVec.ofNat 32 (j + 1)))
          hkot_vc (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 kotId) heq
        rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1] at hd_eq; simp at hd_eq
      · have ⟨_, hn_eq⟩ := pathBytes_inj_dir_or_name hkot_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 (BitVec.ofNat 32 (j + 2)))
          hkot_vc (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 kotId) heq
        rw [cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes] at hn_eq
        have hj_eq := toString_nat_inj hn_eq
        rw [bv32_toNat_small (by omega), bv32_toNat_small (by omega)] at hj_eq
        omega
    have hpub_opk_nm : ∀ kv ∈ pre.pubDir ++ kgPubLoopEntries idPriv tape k,
        kv.1 ≠ pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat) := fun kv hkv =>
      (List.mem_append.mp hkv).elim
        (hpre_ne_pub oneTimePreKeysDirBytes opkId (Or.inl hs.2.2.2.2.2.2.2.1) kv)
        (hloop_ne_opk kv)
    have hpub_kot_nm : ∀ kv ∈ (pre.pubDir ++ kgPubLoopEntries idPriv tape k) ++
        [(pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat),
          le32 opkId ++ (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize)],
        kv.1 ≠ pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat) := by
      intro kv hkv
      rcases List.mem_append.mp hkv with h1 | h2
      · exact (List.mem_append.mp h1).elim
          (hpre_ne_pub oneTimeKyberDirBytes kotId (Or.inr hs.2.2.2.2.2.2.2.2.1) kv)
          (hloop_ne_kot kv)
      · rw [List.mem_singleton] at h2; subst h2
        intro heq
        have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hopk_vc
          (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 opkId)
          hkot_vc (by rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 kotId) heq
        rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1] at hd_eq; simp at hd_eq
    simp only [ext_pathBytes_eq]
    rw [dirUpsert_eq_append_of_not_mem hopk_nm, dirUpsert_eq_append_of_not_mem hkot_nm,
        dirUpsert_eq_append_of_not_mem hpub_opk_nm, dirUpsert_eq_append_of_not_mem hpub_kot_nm]
    congr 1
    · simp only [kgKotEntries, List.range_succ, List.map_append, List.map_singleton]; rfl
    · simp only [kgOpkEntries, List.range_succ, List.map_append, List.map_singleton]; rfl
    · simp only [kgPubLoopEntries, List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, List.append_assoc, List.cons_append,
        List.nil_append]; rfl

/-! ## 2. 3-Tier Canonical `keygen` VFS (`keygenDirPaths`, `KeygenFilesOk`, `CommitDirValid`) -/

private def keygenDirPaths : List FsPath :=
  [["identities"], ["sessions"], ["signed-pre-keys"], ["one-time-pre-keys"],
   ["one-time-kyber-pre-keys"], ["last-resort-kyber-pre-keys"], ["public"],
   ["public", "signed-pre-keys"], ["public", "one-time-pre-keys"],
   ["public", "one-time-kyber-pre-keys"], ["public", "last-resort-kyber-pre-keys"]]

private def IsKeygenFilePath (q : FsPath) : Prop :=
  q ≠ [] ∧ q ∉ keygenDirPaths

private def isKeygenFilePathB (q : FsPath) : Bool :=
  !q.isEmpty && !keygenDirPaths.any (fun d => q == d)

private theorem isKeygenFilePathB_iff (q : FsPath) :
    isKeygenFilePathB q = true ↔ IsKeygenFilePath q := by
  unfold isKeygenFilePathB IsKeygenFilePath
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact ⟨by cases q with | nil => simp at h | cons _ _ => simp, fun hm => h.2 q hm rfl⟩
  · rintro ⟨hne, hnm⟩
    have hemp : (!q.isEmpty) = true := by cases q <;> [exact absurd rfl hne; rfl]
    have hany : (!keygenDirPaths.any (fun d => q == d)) = true := by
      rw [Bool.not_eq_true', List.any_eq_false]
      intro d hd
      have hne : q ≠ d := fun heq => hnm (heq ▸ hd)
      rw [beq_false_of_ne hne]; simp
    simp [hemp, hany]

private def KeygenFilesOk (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files,
    IsKeygenFilePath (normalizePath f.1) ∧
    ∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast, pref ∈ keygenDirPaths

private theorem keygenFilesOk_append {l1 l2 : List (String × List (BitVec 8))}
    (h1 : KeygenFilesOk l1) (h2 : KeygenFilesOk l2) : KeygenFilesOk (l1 ++ l2) :=
  fun f hf => (List.mem_append.mp hf).elim (h1 f) (h2 f)

private theorem foldl_setEntry_dir_kg (fs : FsState) (l : List FsPath) (q : FsPath) :
    (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q =
      if q ∈ l then some .dir else fs.entries q := by
  induction l generalizing fs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]; simp only [List.mem_cons, FsState.setEntry, beq_iff_eq]
    by_cases hqx : q = x <;> simp [hqx]

private theorem dirsFold_entries_eq (ds : List String) (fs : FsState) (q : FsPath) :
    (dirsFold ds fs).entries q =
      if q ∈ (ds.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten then some .dir
      else fs.entries q := by
  induction ds generalizing fs with
  | nil => simp [dirsFold]
  | cons d rest ih =>
    show (dirsFold rest ((FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs)).entries q = _
    rw [ih, foldl_setEntry_dir_kg]
    simp only [List.map_cons, List.flatten_cons, List.mem_append]
    by_cases h1 : q ∈ (rest.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten
    · simp [h1]
    · by_cases h2 : q ∈ FsPath.nonEmptyPrefixes (normalizePath d) <;> simp [h1, h2]

private theorem partyDirs_prefs_iff (q : FsPath) :
    q ∈ (partyDirs.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten ↔
      q ∈ keygenDirPaths := by
  have h1 : ∀ p ∈ (partyDirs.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten,
      p ∈ keygenDirPaths := by decide
  have h2 : ∀ p ∈ keygenDirPaths,
      p ∈ (partyDirs.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten := by decide
  exact ⟨h1 q, h2 q⟩

private theorem dirsFold_partyDirs_kg (q : FsPath) :
    (dirsFold partyDirs {}).entries q =
      if q = [] ∨ q ∈ keygenDirPaths then some .dir else none := by
  rw [dirsFold_entries_eq]
  simp only [partyDirs_prefs_iff]
  by_cases hm : q ∈ keygenDirPaths
  · simp [hm]
  · simp only [hm, ↓reduceIte, or_false]
    cases q <;> rfl

private theorem filesFold_entries_of_keygenFilesOk {files : List (String × List (BitVec 8))}
    (hok : KeygenFilesOk files) (a : FsState) :
    (∀ q, IsKeygenFilePath q →
      (filesFold files a).entries q =
        match revLookup files q with | some bs => some (.file bs) | none => a.entries q) ∧
    (∀ q, ¬ IsKeygenFilePath q →
      fileOfEntry (a.entries q) = none → fileOfEntry ((filesFold files a).entries q) = none) := by
  induction files generalizing a with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | cons f rest ih =>
    rcases f with ⟨p, bs⟩
    obtain ⟨hfp_q, hfp_anc⟩ := hok (p, bs) (List.mem_cons_self ..)
    have hrest : KeygenFilesOk rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    let step := (((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
    obtain ⟨ih_q, ih_nf⟩ := ih hrest step
    have hstep_entries : ∀ u : FsPath, step.entries u =
        if u = normalizePath p then some (.file bs)
        else if u ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast then some .dir
        else a.entries u := fun u => by
      dsimp only [step, FsState.setFile, FsState.setEntry]
      by_cases hu : u = normalizePath p
      · subst hu; simp
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte, hu]
        exact foldl_setEntry_dir_kg a _ u
    have hff : filesFold ((p, bs) :: rest) a = filesFold rest step := rfl
    rw [hff]
    refine ⟨fun q hq => ?_, fun q hnq hnf => ih_nf q hnq ?_⟩
    · rw [ih_q q hq]; dsimp only [revLookup]
      cases revLookup rest q with
      | some v => rfl
      | none =>
        rw [hstep_entries q]
        by_cases hqp : normalizePath p = q
        · subst hqp; simp
        · have hna : q ∉ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast :=
            fun ha => hq.2 (hfp_anc q ha)
          simp [hqp, Ne.symm hqp, hna]
    · rw [hstep_entries q]
      simp only [show q ≠ normalizePath p from fun he => hnq (he ▸ hfp_q), ↓reduceIte]
      split <;> [rfl; exact hnf]

private theorem filesOf_eq_of_keygenFilesOk {files : List (String × List (BitVec 8))}
    (hok : KeygenFilesOk files) (p : String) :
    filesOf files p =
      if normalizePath p ∈ stdioPaths.map normalizePath then none
      else if isKeygenFilePathB (normalizePath p) then revLookup files (normalizePath p)
      else none := by
  unfold filesOf fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]
    show fileOfEntry ((initFsState { files := files }).files p) = _
    simp only [FsState.files, FsState.getEntry]
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false =>
      rw [initFsState_entries { files := files } (normalizePath p) hstd]
      obtain ⟨hfq, hnfq⟩ := filesFold_entries_of_keygenFilesOk hok (dirsFold [] {})
      have hno := NoFiles.dirsFold_none [] (normalizePath p)
      by_cases hq : isKeygenFilePathB (normalizePath p) = true
      · simp only [hq, ↓reduceIte, hfq _ ((isKeygenFilePathB_iff _).mp hq)]
        cases revLookup files (normalizePath p) <;> [exact hno; rfl]
      · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact hnfq _ (fun h => absurd ((isKeygenFilePathB_iff _).mpr h) (by simp [hq])) hno

private def KeygenCommitEntryOk (dirBytes k v : List (BitVec 8)) : Prop :=
  let eff := dirEffectivePath dirBytes k
  let s := cStringOfBytes eff
  let q := normalizePath s
  1 ≤ k.length ∧ k.length ≤ 250 ∧ dirBytes.length ≤ 32 ∧
  0#8 ∉ dirBytes ∧ 0#8 ∉ k ∧
  v.length ≤ FS_SAFE_MAX_FILESIZE ∧
  ValidRelFilePath s ∧
  IsKeygenFilePath q ∧
  (∀ entries, (∀ d ∈ keygenDirPaths, entries d = some .dir) →
    ancestorWalkErrno? { entries := entries } s = none) ∧
  (∀ pref ∈ (FsPath.nonEmptyPrefixes q).dropLast, pref ∈ keygenDirPaths)

private theorem keygenCommitEntryOk_single {k v : List (BitVec 8)} {nm : String}
    (hk1 : 1 ≤ k.length) (hk250 : k.length ≤ 250) (hk_nul : 0#8 ∉ k)
    (hstr : cStringOfBytes k = nm) (hvc : ValidComp nm) (hndir : [nm] ∉ keygenDirPaths)
    (hv : v.length ≤ FS_SAFE_MAX_FILESIZE) :
    KeygenCommitEntryOk [] k v := by
  unfold KeygenCommitEntryOk; dsimp only
  have heff : dirEffectivePath [] k = k := rfl
  rw [heff, hstr, normalizePath_single hvc]
  refine ⟨hk1, hk250, by decide, by decide, hk_nul, hv, validRelFilePath_single hvc,
    ⟨by simp, hndir⟩, fun entries _ => ancestorWalkErrno_single { entries := entries } hvc,
    fun _ h => nomatch h⟩

private theorem keygenCommitEntryOk_pair {dirBytes k v : List (BitVec 8)} {d nm : String}
    (hd_ne : dirBytes.isEmpty = false) (hd_len : dirBytes.length ≤ 32) (hd_nul : 0#8 ∉ dirBytes)
    (hd_str : cStringOfBytes dirBytes = d) (hd_vc : ValidComp d) (hd_in : [d] ∈ keygenDirPaths)
    (hk1 : 1 ≤ k.length) (hk250 : k.length ≤ 250) (hk_nul : 0#8 ∉ k)
    (hk_str : cStringOfBytes k = nm) (hk_vc : ValidComp nm) (hndir : [d, nm] ∉ keygenDirPaths)
    (hv : v.length ≤ FS_SAFE_MAX_FILESIZE) :
    KeygenCommitEntryOk dirBytes k v := by
  unfold KeygenCommitEntryOk; dsimp only
  have heff : dirEffectivePath dirBytes k = pathBytes dirBytes k := by simp [dirEffectivePath, hd_ne]
  have hs : cStringOfBytes (dirEffectivePath dirBytes k) = d ++ "/" ++ nm := by
    rw [heff, cStringOfBytes_pathBytes, hd_str, hk_str]
  rw [hs, normalizePath_pair hd_vc hk_vc]
  refine ⟨hk1, hk250, hd_len, hd_nul, hk_nul, hv, validRelFilePath_pair hd_vc hk_vc,
    ⟨by simp, hndir⟩,
    fun entries hdirs => ancestorWalkErrno_pair { entries := entries } hd_vc hk_vc (hdirs [d] hd_in),
    fun pref hp => by
      change pref ∈ [[d]] at hp
      rw [List.mem_singleton] at hp; exact hp ▸ hd_in⟩

private theorem keygenCommitEntryOk_triple {subBytes nmBytes v : List (BitVec 8)} {sub nm : String}
    (hsub_len : subBytes.length ≤ 32) (hsub_nul : 0#8 ∉ subBytes)
    (hsub_str : cStringOfBytes subBytes = sub) (hsub_vc : ValidComp sub)
    (hsub_in : ["public", sub] ∈ keygenDirPaths)
    (hnm1 : 1 ≤ nmBytes.length) (hnm200 : nmBytes.length ≤ 200) (hnm_nul : 0#8 ∉ nmBytes)
    (hnm_str : cStringOfBytes nmBytes = nm) (hnm_vc : ValidComp nm)
    (hv : v.length ≤ FS_SAFE_MAX_FILESIZE) :
    KeygenCommitEntryOk pubDirBytes (pathBytes subBytes nmBytes) v := by
  unfold KeygenCommitEntryOk; dsimp only
  have hpub_vc : ValidComp "public" := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hpub_str : cStringOfBytes pubDirBytes = "public" := by decide
  have heff : dirEffectivePath pubDirBytes (pathBytes subBytes nmBytes) =
      pathBytes pubDirBytes (pathBytes subBytes nmBytes) := rfl
  have hs : cStringOfBytes (dirEffectivePath pubDirBytes (pathBytes subBytes nmBytes)) =
      "public" ++ "/" ++ sub ++ "/" ++ nm := by
    rw [heff, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, hpub_str, hsub_str, hnm_str]
    simp only [String.append_assoc]
  have hk_len : (pathBytes subBytes nmBytes).length = subBytes.length + 1 + nmBytes.length := by
    unfold pathBytes; simp; omega
  have hk_nul : 0#8 ∉ pathBytes subBytes nmBytes := by
    unfold pathBytes; simp [hsub_nul, hnm_nul]
  have hndir : ["public", sub, nm] ∉ keygenDirPaths := by
    intro hm
    have hle : ∀ p ∈ keygenDirPaths, p.length ≤ 2 := by decide
    have := hle _ hm; simp at this
  rw [hs, normalizePath_triple hpub_vc hsub_vc hnm_vc]
  refine ⟨by omega, by omega, by decide, by decide, hk_nul, hv,
    validRelFilePath_triple hpub_vc hsub_vc hnm_vc, ⟨by simp, hndir⟩,
    fun entries hdirs => ancestorWalkErrno_triple { entries := entries } hpub_vc hsub_vc hnm_vc
      (hdirs ["public"] (by decide)) (hdirs ["public", sub] hsub_in),
    fun pref hp => by
      change pref ∈ [["public"], ["public", sub]] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> [decide; exact hsub_in]⟩

private theorem commitDirChanges_keygen_ok {dirBytes : List (BitVec 8)} :
    ∀ (ch : DirChanges) (entries : FsPath → Option FsEntry),
      (∀ kv ∈ ch, KeygenCommitEntryOk dirBytes kv.1 kv.2) →
      (∀ d ∈ keygenDirPaths, entries d = some .dir) →
      (∀ q, IsKeygenFilePath q → entries q ≠ some .dir) →
      CommitDirValid dirBytes entries ch ∧
      KeygenFilesOk (dirChangesToFiles dirBytes ch) ∧
      (∀ d ∈ keygenDirPaths, (commitDirChanges dirBytes entries ch) d = some .dir) ∧
      (∀ q, IsKeygenFilePath q → (commitDirChanges dirBytes entries ch) q ≠ some .dir) ∧
      (∀ q, fileOfEntry ((commitDirChanges dirBytes entries ch) q) =
        if isKeygenFilePathB q then
          (revLookup (dirChangesToFiles dirBytes ch) q).or (fileOfEntry (entries q))
        else fileOfEntry (entries q)) := by
  intro ch; induction ch with
  | nil =>
    intro entries _ hdirs hndir
    refine ⟨trivial, (fun _ h => False.elim (List.not_mem_nil h)), hdirs, hndir, fun q => ?_⟩
    simp only [commitDirChanges, dirChangesToFiles, List.map_nil, revLookup]
    split <;> cases fileOfEntry (entries q) <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro entries hch hdirs hndir
    obtain ⟨hk1, hk250, hd32, hd_nul, hk_nul, hv_max, hvrp, hfq, hanc, hprefs⟩ :=
      hch (k, v) (List.mem_cons_self ..)
    dsimp only at hk1 hk250 hd32 hd_nul hk_nul hv_max hvrp hfq hanc hprefs
    let eff := dirEffectivePath dirBytes k
    have heff_len : eff.length < 4096 := by
      dsimp only [eff, dirEffectivePath]
      split
      · omega
      · unfold pathBytes; simp; omega
    have heff_nul : 0#8 ∉ eff := by
      dsimp only [eff, dirEffectivePath]
      split
      · exact hk_nul
      · unfold pathBytes; simp [hd_nul, hk_nul]
    have hvalid1 : CommitEntryValid entries dirBytes k v :=
      ⟨hk1, by omega, by omega, heff_len, heff_nul, hv_max, hvrp, hndir _ hfq, hanc entries hdirs⟩
    let entries1 := updateFsEntries entries (normalizePath (cStringOfBytes eff)) (some (.file v))
    have hdirs1 : ∀ d ∈ keygenDirPaths, entries1 d = some .dir := fun d hd => by
      dsimp only [entries1]
      have hne : d ≠ normalizePath (cStringOfBytes eff) := fun heq => hfq.2 (heq ▸ hd)
      rw [Carbon.updateFsEntries_ne _ _ hne]
      exact hdirs d hd
    have hndir1 : ∀ q, IsKeygenFilePath q → entries1 q ≠ some .dir := fun q hq => by
      dsimp only [entries1]
      by_cases hqp : q = normalizePath (cStringOfBytes eff)
      · subst hqp; simp
      · rw [Carbon.updateFsEntries_ne _ _ hqp]; exact hndir q hq
    obtain ⟨ih_val, ih_ok, ih_dirs, ih_ndir, ih_foe⟩ :=
      ih entries1 (fun x hx => hch x (List.mem_cons_of_mem _ hx)) hdirs1 hndir1
    refine ⟨⟨hvalid1, ih_val⟩, ?_, ih_dirs, ih_ndir, fun q => ?_⟩
    · intro f hf; simp only [dirChangesToFiles, List.map_cons, List.mem_cons] at hf
      exact hf.elim (fun hr => hr ▸ ⟨hfq, hprefs⟩) (ih_ok f)
    · simp only [commitDirChanges]; rw [ih_foe q]
      have hrev_cons : revLookup (dirChangesToFiles dirBytes ((k, v) :: rest)) q =
          match revLookup (dirChangesToFiles dirBytes rest) q with
          | some w => some w
          | none => if normalizePath (cStringOfBytes eff) = q then some v else none := rfl
      rw [hrev_cons]
      by_cases hq : isKeygenFilePathB q = true
      · simp only [hq, ↓reduceIte]
        cases revLookup (dirChangesToFiles dirBytes rest) q with
        | some _ => rfl
        | none =>
          dsimp only [Option.or, entries1]
          by_cases hqp : normalizePath (cStringOfBytes eff) = q
          · subst hqp; simp [fileOfEntry]
          · simp [hqp, Carbon.updateFsEntries_ne _ _ (Ne.symm hqp)]
      · simp only [Bool.not_eq_true] at hq
        simp only [hq, Bool.false_eq_true, ↓reduceIte, entries1]
        have hqp : q ≠ normalizePath (cStringOfBytes eff) := fun he =>
          absurd ((isKeygenFilePathB_iff _).mpr hfq) (by rw [← he]; simp [hq])
        rw [Carbon.updateFsEntries_ne _ _ hqp]

/-! ## 3. Address-Parametric & Party-Specialized Validity & `fsView` Equivalence (`C19`) -/

private theorem keygenStoresFinal_all_entries_ok_for (addr : Address) (haddr : ValidCliAddress addr)
    (n : Nat) (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let st := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList
    totalStoresEntries st ≤ KEYGEN_MAX_COMMIT_ENTRIES ∧
    (∀ kv ∈ st.identityOwn, KeygenCommitEntryOk [] kv.1 kv.2) ∧
    (∀ kv ∈ st.identityPeers, KeygenCommitEntryOk identitiesDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.signed, KeygenCommitEntryOk signedPreKeysDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.kyberOneTime, KeygenCommitEntryOk oneTimeKyberDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.kyberLastResort, KeygenCommitEntryOk lastResortKyberDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.oneTime, KeygenCommitEntryOk oneTimePreKeysDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.sessions, KeygenCommitEntryOk sessionsDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.pubDir, KeygenCommitEntryOk pubDirBytes kv.1 kv.2) := by
  intro st
  have hst : st =
      let pre := keygenStoresAfterPrelude (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList
      let idPriv := (keygenCurveKeyPair t.toList 0).privateKey
      { pre with
        kyberOneTime := kgKotEntries idPriv t.toList n
        oneTime := kgOpkEntries t.toList n
        pubDir := pre.pubDir ++ kgPubLoopEntries idPriv t.toList n } :=
    keygenStoresPrefix_eq _ _ _ n hn
  have hpub_loop_len :
      (kgPubLoopEntries (keygenCurveKeyPair t.toList 0).privateKey t.toList n).length = 2 * n := by
    unfold kgPubLoopEntries
    have hgo : ∀ l : List Nat,
        ((l.map fun k =>
          let off := keygenCoinsOff k
          let opkId := BitVec.ofNat 32 (k + 1)
          let opkKp := keygenCurveKeyPair t.toList off
          let kotId := BitVec.ofNat 32 (k + 2)
          let kotRec := keygenKyberRecord (keygenCurveKeyPair t.toList 0).privateKey t.toList kotId (off + 32) (off + 288)
          [(pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat),
              le32 opkId ++ opkKp.publicKey.serialize),
           (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat),
              le32 kotId ++ kotRec.publicKey ++ kotRec.signature)]).flatten).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
          List.length_cons, List.length_nil, ih]; omega
    rw [hgo, List.length_range]
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hle32_len : ∀ v : BitVec 32, (le32 v).length = 4 := fun _ => rfl
  have hpub_len : ∀ (pk : PublicKey), pk.serialize.length = 33 := fun pk => by
    unfold PublicKey.serialize; simp
  have hspk_rec_le : ∀ (id : BitVec 32) (pk sk sig : List (BitVec 8)) (ts : BitVec 64),
      pk.length ≤ 2000 → sk.length ≤ 4000 → sig.length ≤ 100 →
      (SignedPreKeyRecordStructure.encode ⟨id, pk, sk, sig, ts⟩).length ≤ FS_SAFE_MAX_FILESIZE := by
    intro id pk sk sig ts hpk hsk hsig
    unfold SignedPreKeyRecordStructure.encode; simp only [List.length_append]
    have h1 := encodeProto3Uint32Field_length_le 1 id
    have h2 := encodeProto3BytesField_length_le 2 pk
    have h3 := encodeProto3BytesField_length_le 3 sk
    have h4 := encodeProto3BytesField_length_le 4 sig
    have h5 := encodeProto3Fixed64Field_length_le 5 ts
    omega
  have hopk_rec_le : ∀ (id : BitVec 32) (pk sk : List (BitVec 8)),
      pk.length ≤ 100 → sk.length ≤ 100 →
      (PreKeyRecordStructure.encode ⟨id, pk, sk⟩).length ≤ FS_SAFE_MAX_FILESIZE := by
    intro id pk sk hpk hsk
    unfold PreKeyRecordStructure.encode; simp only [List.length_append]
    have h1 := encodeProto3Uint32Field_length_le 1 id
    have h2 := encodeProto3BytesField_length_le 2 pk
    have h3 := encodeProto3BytesField_length_le 3 sk
    omega
  have hdec_props : ∀ id : BitVec 32,
      1 ≤ (decimalBytes id.toNat).length ∧ (decimalBytes id.toNat).length ≤ 10 ∧
      0#8 ∉ decimalBytes id.toNat := fun id => by
    rw [ext_decimalBytes_eq]
    exact ⟨decimalBytes_length_pos id.toNat, decimalBytes_u32_length_le_ten id.isLt,
      decimalBytes_no_nul id.toNat⟩
  have hd1 : 1 ≤ (decimalBytes 1).length ∧ (decimalBytes 1).length ≤ 10 ∧
      0#8 ∉ decimalBytes 1 := hdec_props 1#32
  have hkyber_pair_lens : ∀ sOff : Nat,
      (keygenKyberPair t.toList sOff).1.length = 1568 ∧
      (keygenKyberPair t.toList sOff).2.length = 3168 := fun sOff => by
    unfold keygenKyberPair; dsimp only; exact ⟨by simp, by simp⟩
  have hkyber_rec_lens : ∀ (idPriv : PrivateKey) (id : BitVec 32) (sOff gOff : Nat),
      (keygenKyberRecord idPriv t.toList id sOff gOff).publicKey.length = 1569 ∧
      (keygenKyberRecord idPriv t.toList id sOff gOff).privateKey.length = 3169 ∧
      (keygenKyberRecord idPriv t.toList id sOff gOff).signature.length = 64 := fun idPriv id sOff gOff => by
    unfold keygenKyberRecord; dsimp only
    have hp := hkyber_pair_lens sOff
    exact ⟨by simp [hp.1], by simp [hp.2], by simp⟩
  obtain ⟨_, _, vc_spk, vc_opk, vc_kot, vc_klr, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  have hpub_vc : ValidComp "public" := ⟨by decide, by decide, by decide, by decide, by decide⟩
  rw [hst]; dsimp only [keygenStoresAfterPrelude]
  refine ⟨?_, ?_, (fun _ h => False.elim (List.not_mem_nil h)), ?_, ?_, ?_, ?_,
    (fun _ h => False.elim (List.not_mem_nil h)), ?_⟩
  · unfold totalStoresEntries KEYGEN_MAX_COMMIT_ENTRIES
    simp only [kgKotEntries, kgOpkEntries, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil, hpub_loop_len]
    omega
  · intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> dsimp only
    · refine keygenCommitEntryOk_single (by decide) (by decide) (by decide) (by decide)
        validComp_rootFiles.1 (by decide) ?_
      rw [addressTextBytes_validCliAddress haddr, textBytes_validCliAddress haddr]
      have hlen : (bytesOfString addr.text).length = addr.text.length := by
        simp [bytesOfString, String.length_toList]
      have h40 := (validCliAddress_text_length haddr).2
      omega
    · refine keygenCommitEntryOk_single (by decide) (by decide) (by decide) hs.2.1
        validComp_rootFiles.2.1 (by decide) ?_
      unfold IdentityKeyPairStructure.encode; simp only [List.length_append]
      have h1 := encodeProto3BytesField_length_le 1 (keygenCurveKeyPair t.toList 0).publicKey.serialize
      have h2 := encodeProto3BytesField_length_le 2 (keygenCurveKeyPair t.toList 0).privateKey.bytes.toList
      have hp := hpub_len (keygenCurveKeyPair t.toList 0).publicKey
      have hs32 : (keygenCurveKeyPair t.toList 0).privateKey.bytes.toList.length = 32 := by simp
      omega
    · refine keygenCommitEntryOk_single (by decide) (by decide) (by decide) hs.2.2.1
        validComp_rootFiles.2.2.1 (by decide) (by rw [hle32_len, hfs_max]; decide)
  · intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv; dsimp only
    refine keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.1 vc_spk (by decide)
      hd1.1 (by omega) hd1.2.2 (cStringOfBytes_decimalBytes 1) (validComp_toString_u32 1#32)
      (by intro hm; have hchk : ∀ p ∈ keygenDirPaths, p.head? = some "signed-pre-keys" → p.length = 1 := by decide
          have := hchk _ hm rfl; simp at this)
      (hspk_rec_le _ _ _ _ _ (by rw [hpub_len]; omega) (by simp) (by simp))
  · intro kv hkv
    rcases List.mem_map.mp hkv with ⟨k, _, rfl⟩
    dsimp only
    have hd := hdec_props (BitVec.ofNat 32 (k + 2))
    refine keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.1 vc_kot (by decide)
      hd.1 (by omega) hd.2.2 (cStringOfBytes_decimalBytes _) (validComp_toString_u32 _)
      (by intro hm; have hchk : ∀ p ∈ keygenDirPaths, p.head? = some "one-time-kyber-pre-keys" → p.length = 1 := by decide
          have := hchk _ hm rfl; simp at this)
      (hspk_rec_le _ _ _ _ _ (by simp) (by simp) (by simp))
  · intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv; dsimp only
    refine keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.1 vc_klr (by decide)
      hd1.1 (by omega) hd1.2.2 (cStringOfBytes_decimalBytes 1) (validComp_toString_u32 1#32)
      (by intro hm; have hchk : ∀ p ∈ keygenDirPaths, p.head? = some "last-resort-kyber-pre-keys" → p.length = 1 := by decide
          have := hchk _ hm rfl; simp at this)
      (hspk_rec_le _ _ _ _ _ (by simp) (by simp) (by simp))
  · intro kv hkv
    rcases List.mem_map.mp hkv with ⟨k, _, rfl⟩
    dsimp only
    have hd := hdec_props (BitVec.ofNat 32 (k + 1))
    refine keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.1 vc_opk (by decide)
      hd.1 (by omega) hd.2.2 (cStringOfBytes_decimalBytes _) (validComp_toString_u32 _)
      (by intro hm; have hchk : ∀ p ∈ keygenDirPaths, p.head? = some "one-time-pre-keys" → p.length = 1 := by decide
          have := hchk _ hm rfl; simp at this)
      (hopk_rec_le _ _ _ (by rw [hpub_len]; omega) (by simp))
  · intro kv hkv
    rcases List.mem_append.mp hkv with hpre | hloop
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl <;> dsimp only
      · exact keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.1 hpub_vc (by decide)
          (by decide) (by decide) (by decide) (show cStringOfBytes keygenPubIdentityKeyFileBytes = "identity-key" by decide)
          ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide)
          (by rw [hpub_len, hfs_max]; decide)
      · exact keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.1 hpub_vc (by decide)
          (by decide) (by decide) (by decide) hs.2.2.1 validComp_rootFiles.2.2.1 (by decide)
          (by rw [hle32_len, hfs_max]; decide)
      · rw [ext_pathBytes_eq]
        refine keygenCommitEntryOk_triple (by decide) (by decide) (show cStringOfBytes keygenSignedPreKeysSubdirBytes = "signed-pre-keys" by decide) vc_spk (by decide)
          hd1.1 (by omega) hd1.2.2 (cStringOfBytes_decimalBytes 1) (validComp_toString_u32 1#32) ?_
        simp only [List.length_append, hle32_len, hpub_len, List.Vector.toList_length, hfs_max]; decide
      · rw [ext_pathBytes_eq]
        have hl := hkyber_rec_lens (keygenCurveKeyPair t.toList 0).privateKey 1#32 132 388
        refine keygenCommitEntryOk_triple (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.1 vc_klr (by decide)
          hd1.1 (by omega) hd1.2.2 (cStringOfBytes_decimalBytes 1) (validComp_toString_u32 1#32) ?_
        simp only [List.length_append, hle32_len]; omega
    · rw [kgPubLoopEntries, List.mem_flatten] at hloop
      rcases hloop with ⟨pair, hpair, hkv_p⟩
      rcases List.mem_map.mp hpair with ⟨k, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv_p
      rcases hkv_p with rfl | rfl <;> dsimp only
      · have hd := hdec_props (BitVec.ofNat 32 (k + 1))
        refine keygenCommitEntryOk_triple (by decide) (by decide) hs.2.2.2.2.2.2.2.1 vc_opk (by decide)
          hd.1 (by omega) hd.2.2 (cStringOfBytes_decimalBytes _) (validComp_toString_u32 _) ?_
        simp only [List.length_append, hle32_len, hpub_len, hfs_max]; decide
      · have hd := hdec_props (BitVec.ofNat 32 (k + 2))
        have hl := hkyber_rec_lens (keygenCurveKeyPair t.toList 0).privateKey (BitVec.ofNat 32 (k + 2))
          (keygenCoinsOff k + 32) (keygenCoinsOff k + 288)
        refine keygenCommitEntryOk_triple (by decide) (by decide) hs.2.2.2.2.2.2.2.2.1 vc_kot (by decide)
          hd.1 (by omega) hd.2.2 (cStringOfBytes_decimalBytes _) (validComp_toString_u32 _) ?_
        simp only [List.length_append, hle32_len]; omega

private theorem initFsState_pqKeygenInputsFor_entries (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) (q : FsPath) :
    (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries q =
      if q = ["coins"] then some (.file t.toList)
      else if q = [] ∨ q ∈ keygenDirPaths then some .dir
      else none := by
  have he : (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries =
      (filesFold [(coinsFile, t.toList)] (dirsFold partyDirs {})).entries := rfl
  rw [he]
  have hcoins : normalizePath coinsFile = ["coins"] := by decide
  have hpref : (FsPath.nonEmptyPrefixes (normalizePath coinsFile)).dropLast = [] := by
    rw [hcoins]; rfl
  change (((FsPath.nonEmptyPrefixes (normalizePath coinsFile)).dropLast.foldl
    (fun acc pref => acc.setEntry pref (some .dir)) (dirsFold partyDirs {})).setFile
      coinsFile (some (.file t.toList))).entries q = _
  rw [hpref, List.foldl_nil]
  dsimp only [FsState.setFile, FsState.setEntry]
  rw [hcoins]
  by_cases hqc : q = ["coins"]
  · subst hqc; simp
  · simp only [beq_false_of_ne hqc, Bool.false_eq_true, ↓reduceIte, hqc]
    exact dirsFold_partyDirs_kg q

/-- Address-parametric `CommitStoresValidBounded 409` for `keygenStoresFinal` on
`pqKeygenInputsFor addr n t` (`ValidCliAddress addr`, `0 ≤ n ≤ 100`) (`C19`). -/
theorem keygenStoresFinal_commit_valid_for (addr : Address) (haddr : ValidCliAddress addr)
    (n : Nat) (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let fs0 := initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))
    CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
      (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList) := by
  intro fs0
  obtain ⟨htot, h0, h1, h2, h3, h4, h5, h6, h7⟩ := keygenStoresFinal_all_entries_ok_for addr haddr n hn t
  have hdirs0 : ∀ d ∈ keygenDirPaths, fs0.entries d = some .dir := fun d hd => by
    rw [initFsState_pqKeygenInputsFor_entries]
    have hnc : d ≠ ["coins"] := fun heq => (by decide : ["coins"] ∉ keygenDirPaths) (heq ▸ hd)
    simp [hnc, hd]
  have hndir0 : ∀ q, IsKeygenFilePath q → fs0.entries q ≠ some .dir := fun q hq => by
    rw [initFsState_pqKeygenInputsFor_entries]
    by_cases hqc : q = ["coins"] <;> simp [hqc, hq.1, hq.2]
  obtain ⟨cv0, _, dr0, nd0, _⟩ := commitDirChanges_keygen_ok _ fs0.entries h0 hdirs0 hndir0
  obtain ⟨cv1, _, dr1, nd1, _⟩ := commitDirChanges_keygen_ok _ _ h1 dr0 nd0
  obtain ⟨cv2, _, dr2, nd2, _⟩ := commitDirChanges_keygen_ok _ _ h2 dr1 nd1
  obtain ⟨cv3, _, dr3, nd3, _⟩ := commitDirChanges_keygen_ok _ _ h3 dr2 nd2
  obtain ⟨cv4, _, dr4, nd4, _⟩ := commitDirChanges_keygen_ok _ _ h4 dr3 nd3
  obtain ⟨cv5, _, dr5, nd5, _⟩ := commitDirChanges_keygen_ok _ _ h5 dr4 nd4
  obtain ⟨cv6, _, dr6, nd6, _⟩ := commitDirChanges_keygen_ok _ _ h6 dr5 nd5
  obtain ⟨cv7, _, _, _, _⟩ := commitDirChanges_keygen_ok _ _ h7 dr6 nd6
  exact ⟨htot, cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7⟩

/-- All `4n + 9 ≤ 409` files buffered by `keygenStoresFinal` satisfy `CommitStoresValidBounded 409`
on the empty-directory `pqKeygenInputs P n t` filesystem (`C19`). -/
theorem keygenStoresFinal_commit_valid (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let fs0 := initFsState (cliProcessInputs (pqKeygenInputs P n t))
    CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
      (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList) :=
  keygenStoresFinal_commit_valid_for (partyAddress P) (validCliAddress_partyAddress P) n hn t

private theorem revLookup_none_of_forall_ne {l : List (String × List (BitVec 8))} {q : FsPath}
    (h : ∀ f ∈ l, normalizePath f.1 ≠ q) : revLookup l q = none := by
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩
    dsimp only [revLookup]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [h (p, bs) (List.mem_cons_self ..)]

private theorem revLookup_append_comm {l1 l2 : List (String × List (BitVec 8))} (q : FsPath)
    (hdisj : ∀ a ∈ l1, ∀ b ∈ l2, normalizePath a.1 ≠ normalizePath b.1) :
    revLookup (l1 ++ l2) q = revLookup (l2 ++ l1) q := by
  rw [revLookup_append, revLookup_append]
  cases h1 : revLookup l1 q with
  | none => cases revLookup l2 q <;> rfl
  | some v1 =>
    have hm1 : ∃ a ∈ l1, normalizePath a.1 = q := by
      by_contra hno
      push Not at hno
      rw [revLookup_none_of_forall_ne hno] at h1; cases h1
    rcases hm1 with ⟨a, ha, rfl⟩
    have h2 : revLookup l2 (normalizePath a.1) = none :=
      revLookup_none_of_forall_ne fun b hb heq => hdisj a ha b hb heq.symm
    rw [h2]; rfl

private theorem revLookup_interleave_eq {α : Type} (xs : List α)
    (f g : α → String × List (BitVec 8)) (q : FsPath)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, normalizePath (f x).1 ≠ normalizePath (g y).1) :
    revLookup ((xs.map fun x => [f x, g x]).flatten) q =
      revLookup (xs.map f ++ xs.map g) q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hrest : ∀ a ∈ rest, ∀ b ∈ rest, normalizePath (f a).1 ≠ normalizePath (g b).1 :=
      fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
    rw [show f x :: g x :: (rest.map fun a => [f a, g a]).flatten =
          ([f x] ++ [g x]) ++ (rest.map fun a => [f a, g a]).flatten from rfl,
        revLookup_append, ih hrest, revLookup_append, revLookup_append,
        show f x :: (rest.map f ++ g x :: rest.map g) = [f x] ++ (rest.map f ++ ([g x] ++ rest.map g)) from rfl,
        revLookup_append, revLookup_append, revLookup_append]
    have hcomm : (revLookup [g x] q).or (revLookup (rest.map f) q) =
        (revLookup (rest.map f) q).or (revLookup [g x] q) := by
      have h := revLookup_append_comm (l1 := rest.map f) (l2 := [g x]) q (by
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩
        rw [List.mem_singleton] at hb; subst hb
        exact hdisj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..))
      simpa only [revLookup_append] using h
    simp only [Option.or_assoc]
    rw [← Option.or_assoc (o₁ := revLookup (rest.map f) q) (o₂ := revLookup [g x] q),
        ← hcomm, Option.or_assoc]

private theorem revLookup_kg_priv_comm
    {lOpk lKot lKlr : List (String × List (BitVec 8))} (q : FsPath)
    (hOpk : ∀ f ∈ lOpk, ∃ s, normalizePath f.1 = ["one-time-pre-keys", s])
    (hKot : ∀ f ∈ lKot, ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s])
    (hKlr : ∀ f ∈ lKlr, ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s]) :
    revLookup ((lKot ++ lKlr) ++ lOpk) q = revLookup (lOpk ++ (lKot ++ lKlr)) q :=
  revLookup_append_comm q fun a ha b hb heq => by
    obtain ⟨sb, hnb⟩ := hOpk b hb
    rcases List.mem_append.mp ha with hka | hlr
    · obtain ⟨sa, hna⟩ := hKot a hka
      rw [hna, hnb] at heq; simp at heq
    · obtain ⟨sa, hna⟩ := hKlr a hlr
      rw [hna, hnb] at heq; simp at heq

private theorem revLookup_kg_reassemble
    {lCoins lOwn lSigned lOpk lKot lKlr lPubPre lPubLoop lPubOpk lPubKot :
      List (String × List (BitVec 8))} (q : FsPath)
    (hpriv : revLookup ((lKot ++ lKlr) ++ lOpk) q = revLookup (lOpk ++ (lKot ++ lKlr)) q)
    (hpub : revLookup lPubLoop q = revLookup (lPubOpk ++ lPubKot) q) :
    revLookup (lCoins ++ ((((((lOwn ++ lSigned) ++ lKot) ++ lKlr) ++ lOpk) ++ (lPubPre ++ lPubLoop)))) q =
      revLookup ((lCoins ++ ((((lOwn ++ lSigned) ++ lOpk) ++ lKot) ++ lKlr)) ++ ((lPubPre ++ lPubOpk) ++ lPubKot)) q := by
  simp only [revLookup_append, Option.or_assoc] at hpriv hpub ⊢
  rw [hpub, Option.or_assoc]
  congr 1; congr 1; congr 1
  rw [← Option.or_assoc (o₁ := revLookup lKlr q) (o₂ := revLookup lKot q),
      ← Option.or_assoc (o₁ := revLookup lOpk q) (o₂ := (revLookup lKlr q).or (revLookup lKot q)),
      hpriv]
  simp only [Option.or_assoc]

/-- Address-parametric exact `fsView` equality between committing `keygenStoresFinal` on
`pqKeygenInputsFor addr n t` and `filesOf (encodeKeygenOutFor realPEParams addr st pub t.toList)`
(`C19`). -/
theorem keygenStoresFinal_fsView_eq_for (P : Party) (addr : Address) (haddr : ValidCliAddress addr)
    (n : Nat) (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let inp := pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let (st, pub) := pqKeygenModel realPEParams realXeddsaSignVec P n t
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    fsView { fs0 with entries := entries' } =
      filesOf (encodeKeygenOutFor realPEParams addr st pub t.toList) := by
  intro inp fs0
  dsimp only
  let st := (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
  let pub := (pqKeygenModel realPEParams realXeddsaSignVec P n t).2
  let kgSt := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList
  have hkg : kgSt =
      let pre := keygenStoresAfterPrelude (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList
      let idPriv := (keygenCurveKeyPair t.toList 0).privateKey
      { pre with
        kyberOneTime := kgKotEntries idPriv t.toList n
        oneTime := kgOpkEntries t.toList n
        pubDir := pre.pubDir ++ kgPubLoopEntries idPriv t.toList n } :=
    keygenStoresPrefix_eq _ _ _ n hn
  obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩ := keygenStoresFinal_all_entries_ok_for addr haddr n hn t
  have hdirs0 : ∀ d ∈ keygenDirPaths, fs0.entries d = some .dir := fun d hd => by
    rw [initFsState_pqKeygenInputsFor_entries]
    have hnc : d ≠ ["coins"] := fun heq => (by decide : ["coins"] ∉ keygenDirPaths) (heq ▸ hd)
    simp [hnc, hd]
  have hndir0 : ∀ q, IsKeygenFilePath q → fs0.entries q ≠ some .dir := fun q hq => by
    rw [initFsState_pqKeygenInputsFor_entries]
    by_cases hqc : q = ["coins"] <;> simp [hqc, hq.1, hq.2]
  obtain ⟨_, ok0, dr0, nd0, fe0⟩ := commitDirChanges_keygen_ok _ fs0.entries h0 hdirs0 hndir0
  obtain ⟨_, ok1, dr1, nd1, fe1⟩ := commitDirChanges_keygen_ok _ _ h1 dr0 nd0
  obtain ⟨_, ok2, dr2, nd2, fe2⟩ := commitDirChanges_keygen_ok _ _ h2 dr1 nd1
  obtain ⟨_, ok3, dr3, nd3, fe3⟩ := commitDirChanges_keygen_ok _ _ h3 dr2 nd2
  obtain ⟨_, ok4, dr4, nd4, fe4⟩ := commitDirChanges_keygen_ok _ _ h4 dr3 nd3
  obtain ⟨_, ok5, dr5, nd5, fe5⟩ := commitDirChanges_keygen_ok _ _ h5 dr4 nd4
  obtain ⟨_, ok6, dr6, nd6, fe6⟩ := commitDirChanges_keygen_ok _ _ h6 dr5 nd5
  obtain ⟨_, ok7, _, _, fe7⟩ := commitDirChanges_keygen_ok _ _ h7 dr6 nd6
  have hcoins_ok : KeygenFilesOk [(coinsFile, t.toList)] := fun f hf => by
    rw [List.mem_singleton] at hf; subst hf; dsimp only
    refine ⟨⟨by decide, by decide⟩, fun pref hp => by
      have : (FsPath.nonEmptyPrefixes (normalizePath coinsFile)).dropLast = [] := by decide
      rw [this] at hp; nomatch hp⟩
  have hst_ok : KeygenFilesOk (storesChangesToFiles kgSt) :=
    keygenFilesOk_append
      (keygenFilesOk_append
        (keygenFilesOk_append
          (keygenFilesOk_append
            (keygenFilesOk_append
              (keygenFilesOk_append (keygenFilesOk_append ok0 ok1) ok2) ok3) ok4) ok5) ok6) ok7
  have hs := cStringOfBytes_static
  have hpriv0 : (keygenCurveKeyPair t.toList 0).privateKey.bytes =
      clampScalar (tapeSliceVec t.toList 0 32) := keygenCurveKeyPair_priv t.toList 0
  have hpriv36 : (keygenCurveKeyPair t.toList 36).privateKey.bytes =
      clampScalar (tapeSliceVec t.toList 36 32) := keygenCurveKeyPair_priv t.toList 36
  have hown_eq : dirChangesToFiles [] kgSt.identityOwn =
      [(addressFile, textBytes addr.text),
       (identityKeyPairFile, IdentityKeyPairStructure.encode
         ⟨djbKey (keyPairOf realPEParams.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
       (registrationIdFile, le32 st.me.regId)] := by
    rw [hkg]
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil,
      dirEffectivePath, List.isEmpty_nil, ↓reduceIte, st, pqKeygenModel]
    rw [show cStringOfBytes keygenAddressFileBytes = addressFile by decide,
        addressTextBytes_validCliAddress haddr, hs.2.1, hs.2.2.1, hpriv0]
    rfl
  have hsigned_eq : dirChangesToFiles signedPreKeysDirBytes kgSt.signed =
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes realPEParams.C i k)) := by
    rw [hkg]
    have hne : signedPreKeysDirBytes.isEmpty = false := by decide
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil,
      dirEffectivePath, hne, Bool.false_eq_true, ↓reduceIte, ext_pathBytes_eq,
      st, pqKeygenModel, signedRecordBytes, signedPreKeyFile]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hpriv0, hpriv36]
    rfl
  have hklr_eq : dirChangesToFiles lastResortKyberDirBytes kgSt.kyberLastResort =
      (st.kyberLastResort.map fun (i, k, seen) =>
        (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
          if seen.isEmpty then [] else [(CryptoVerification.SignalSession.baseKeysFile i,
            CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten := by
    rw [hkg]
    have hne : lastResortKyberDirBytes.isEmpty = false := by decide
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil,
      dirEffectivePath, hne, Bool.false_eq_true, ↓reduceIte, ext_pathBytes_eq,
      List.isEmpty_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      st, pqKeygenModel, kyberRecordBytes, lastResortKyberPreKeyFile,
      keygenKyberRecord, keygenKyberPair]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hpriv0]
    rfl
  have hopk_eq : dirChangesToFiles oneTimePreKeysDirBytes kgSt.oneTime =
      st.oneTime.map (fun (i, k) =>
        (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes realPEParams.C i sk | none => [])) := by
    rw [hkg]; dsimp only [dirChangesToFiles, kgOpkEntries, st, pqKeygenModel]
    simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply, dirEffectivePath, oneTimePreKeyFile, oneTimeRecordBytes]
    have hne : oneTimePreKeysDirBytes.isEmpty = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes,
        keygenCurveKeyPair_priv]
    rfl
  have hkot_eq : dirChangesToFiles oneTimeKyberDirBytes kgSt.kyberOneTime =
      st.kyberOneTime.map (fun (i, k) =>
        (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) := by
    rw [hkg]; dsimp only [dirChangesToFiles, kgKotEntries, st, pqKeygenModel]
    simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply, dirEffectivePath, oneTimeKyberPreKeyFile, kyberRecordBytes,
      keygenKyberRecord, keygenKyberPair]
    have hne : oneTimeKyberDirBytes.isEmpty = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hpriv0]
    rfl
  have hpub_pre_eq :
      dirChangesToFiles pubDirBytes
        (keygenStoresAfterPrelude (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList).pubDir =
        [(publicIdentityKeyFile, pub.identityKey),
         (publicRegistrationIdFile, le32 pub.regId),
         (publicSignedPreKeyFile pub.signedPreKey.1,
           le32 pub.signedPreKey.1 ++ pub.signedPreKey.2.1 ++ pub.signedPreKey.2.2),
         (publicLastResortKyberPreKeyFile pub.lastResort.1,
           le32 pub.lastResort.1 ++ pub.lastResort.2.1 ++ pub.lastResort.2.2)] := by
    have hne : pubDirBytes.isEmpty = false := by decide
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil,
      dirEffectivePath, hne, Bool.false_eq_true, ↓reduceIte, ext_pathBytes_eq,
      pub, pqKeygenModel, publicIdentityKeyFile, publicRegistrationIdFile,
      publicSignedPreKeyFile, publicLastResortKyberPreKeyFile,
      keygenKyberRecord, keygenKyberPair]
    rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes,
        cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes,
        hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
        show cStringOfBytes keygenPubIdentityKeyFileBytes = "identity-key" by decide,
        show cStringOfBytes keygenSignedPreKeysSubdirBytes = "signed-pre-keys" by decide,
        cStringOfBytes_decimalBytes, hpriv0]
    rfl
  let fPubOpk : Nat → String × List (BitVec 8) := fun k =>
    let opkId := BitVec.ofNat 32 (k + 1)
    let opkKp := keygenCurveKeyPair t.toList (keygenCoinsOff k)
    (publicOneTimePreKeyFile opkId, le32 opkId ++ opkKp.publicKey.serialize)
  let fPubKot : Nat → String × List (BitVec 8) := fun k =>
    let off := keygenCoinsOff k
    let kotId := BitVec.ofNat 32 (k + 2)
    let kotRec := keygenKyberRecord (keygenCurveKeyPair t.toList 0).privateKey t.toList kotId (off + 32) (off + 288)
    (publicOneTimeKyberPreKeyFile kotId, le32 kotId ++ kotRec.publicKey ++ kotRec.signature)
  have hpub_loop_eq :
      dirChangesToFiles pubDirBytes (kgPubLoopEntries (keygenCurveKeyPair t.toList 0).privateKey t.toList n) =
        ((List.range n).map fun k => [fPubOpk k, fPubKot k]).flatten := by
    unfold dirChangesToFiles kgPubLoopEntries
    rw [List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    have hne : pubDirBytes.isEmpty = false := by decide
    simp only [Function.comp_apply, List.map_cons, List.map_nil, dirEffectivePath,
      hne, Bool.false_eq_true, ↓reduceIte,
      fPubOpk, fPubKot, publicOneTimePreKeyFile, publicOneTimeKyberPreKeyFile]
    rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes,
        cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes]
    rfl
  have hpub_opk_rhs :
      pub.oneTime.map (fun (id, pk) => (publicOneTimePreKeyFile id, le32 id ++ pk)) =
        (List.range n).map fPubOpk := by
    dsimp only [pub, pqKeygenModel, fPubOpk]
    simp only [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hpub_kot_rhs :
      pub.kyberOneTime.map (fun (id, pk, sig) => (publicOneTimeKyberPreKeyFile id, le32 id ++ pk ++ sig)) =
        (List.range n).map fPubKot := by
    dsimp only [pub, pqKeygenModel, fPubKot, keygenKyberRecord, keygenKyberPair]
    simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply]; rw [hpriv0]; rfl
  have hnorm_pub_opk : ∀ k, normalizePath (fPubOpk k).1 =
      ["public", "one-time-pre-keys", toString (BitVec.ofNat 32 (k + 1)).toNat] := fun k => by
    dsimp only [fPubOpk, publicOneTimePreKeyFile]
    have hstr : "public/one-time-pre-keys/" ++ toString (BitVec.ofNat 32 (k + 1)).toNat =
        "public" ++ "/" ++ "one-time-pre-keys" ++ "/" ++ toString (BitVec.ofNat 32 (k + 1)).toNat := rfl
    rw [hstr]
    exact normalizePath_triple ⟨by decide, by decide, by decide, by decide, by decide⟩
      validComp_storeDirs.2.2.2.1 (validComp_toString_u32 _)
  have hnorm_pub_kot : ∀ k, normalizePath (fPubKot k).1 =
      ["public", "one-time-kyber-pre-keys", toString (BitVec.ofNat 32 (k + 2)).toNat] := fun k => by
    dsimp only [fPubKot, publicOneTimeKyberPreKeyFile]
    have hstr : "public/one-time-kyber-pre-keys/" ++ toString (BitVec.ofNat 32 (k + 2)).toNat =
        "public" ++ "/" ++ "one-time-kyber-pre-keys" ++ "/" ++ toString (BitVec.ofNat 32 (k + 2)).toNat := rfl
    rw [hstr]
    exact normalizePath_triple ⟨by decide, by decide, by decide, by decide, by decide⟩
      validComp_storeDirs.2.2.2.2.1 (validComp_toString_u32 _)
  have hpub_split : dirChangesToFiles pubDirBytes kgSt.pubDir =
      dirChangesToFiles pubDirBytes
        (keygenStoresAfterPrelude (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList).pubDir ++
      dirChangesToFiles pubDirBytes (kgPubLoopEntries (keygenCurveKeyPair t.toList 0).privateKey t.toList n) := by
    rw [hkg]; dsimp only [dirChangesToFiles]; rw [List.map_append]
  have hst_empty : st.peerId = none ∧ st.session = none := ⟨rfl, rfl⟩
  have hkg_empty : kgSt.identityPeers = [] ∧ kgSt.sessions = [] := by
    rw [hkg]; dsimp only [keygenStoresAfterPrelude]; exact ⟨rfl, rfl⟩
  have hnil_d : ∀ b, dirChangesToFiles b [] = [] := fun _ => rfl
  have hmem_rhs_lhs : ∀ f ∈ encodeKeygenOutFor realPEParams addr st pub t.toList,
      f ∈ [(coinsFile, t.toList)] ++ storesChangesToFiles kgSt := by
    intro f hf
    unfold encodeKeygenOutFor encodeDirForNoEmptyBaseKeys encodePublicDir at hf
    rw [hst_empty.1, hst_empty.2] at hf
    unfold storesChangesToFiles
    rw [hkg_empty.1, hkg_empty.2, hown_eq, hsigned_eq, hopk_eq, hkot_eq, hklr_eq,
        hpub_split, hpub_pre_eq, hpub_loop_eq]
    simp only [hnil_d, List.append_nil, List.mem_append] at hf ⊢
    rcases hf with ((hc | (((((ho | hsgn) | hopk) | hkot) | hklr))) | ((hpp | hpopk) | hpkot))
    · exact Or.inl hc
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ho)))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsgn)))))
    · exact Or.inr (Or.inl (Or.inr hopk))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hkot))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr hklr)))
    · exact Or.inr (Or.inr (Or.inl hpp))
    · rw [hpub_opk_rhs] at hpopk
      rcases List.mem_map.mp hpopk with ⟨k, hk, rfl⟩
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [List.mem_flatten]
      exact ⟨[fPubOpk k, fPubKot k], List.mem_map.mpr ⟨k, hk, rfl⟩, by simp⟩
    · rw [hpub_kot_rhs] at hpkot
      rcases List.mem_map.mp hpkot with ⟨k, hk, rfl⟩
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [List.mem_flatten]
      exact ⟨[fPubOpk k, fPubKot k], List.mem_map.mpr ⟨k, hk, rfl⟩, by simp⟩
  have hrhs_ok : KeygenFilesOk (encodeKeygenOutFor realPEParams addr st pub t.toList) :=
    fun f hf => (keygenFilesOk_append hcoins_ok hst_ok) f (hmem_rhs_lhs f hf)
  have hOpk_norm : ∀ f ∈ st.oneTime.map (fun (i, k) =>
        (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes realPEParams.C i sk | none => [])),
      ∃ s, normalizePath f.1 = ["one-time-pre-keys", s] := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨⟨idO, _⟩, _, rfl⟩
    dsimp only
    have hstr : oneTimePreKeyFile idO = "one-time-pre-keys" ++ "/" ++ toString idO.toNat := rfl
    rw [hstr]
    exact ⟨toString idO.toNat, normalizePath_pair validComp_storeDirs.2.2.2.1 (validComp_toString_u32 idO)⟩
  have hKot_norm : ∀ f ∈ st.kyberOneTime.map (fun (i, k) =>
        (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])),
      ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s] := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨⟨idK, _⟩, _, rfl⟩
    dsimp only
    have hstr : oneTimeKyberPreKeyFile idK = "one-time-kyber-pre-keys" ++ "/" ++ toString idK.toNat := rfl
    rw [hstr]
    exact ⟨toString idK.toNat, normalizePath_pair validComp_storeDirs.2.2.2.2.1 (validComp_toString_u32 idK)⟩
  have hKlr_norm : ∀ f ∈ (st.kyberLastResort.map fun (i, k, seen) =>
        (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
          if seen.isEmpty then [] else [(CryptoVerification.SignalSession.baseKeysFile i,
            CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten,
      ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s] := by
    intro f hf
    rw [List.mem_flatten] at hf
    rcases hf with ⟨chunk, hchunk, hf_c⟩
    rcases List.mem_map.mp hchunk with ⟨⟨idK, kK, seen⟩, hmem_klr, rfl⟩
    have hseen : seen = [] := by
      dsimp only [st, pqKeygenModel] at hmem_klr
      rw [List.mem_singleton] at hmem_klr
      exact congrArg (fun x => x.2.2) hmem_klr
    subst hseen
    simp only [List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hf_c
    subst hf_c
    dsimp only
    have hstr : lastResortKyberPreKeyFile idK = "last-resort-kyber-pre-keys" ++ "/" ++ toString idK.toNat := rfl
    rw [hstr]
    exact ⟨toString idK.toNat,
      normalizePath_pair validComp_storeDirs.2.2.2.2.2.1 (validComp_toString_u32 idK)⟩
  have hrev_eq : ∀ q : FsPath,
      revLookup ([(coinsFile, t.toList)] ++ storesChangesToFiles kgSt) q =
        revLookup (encodeKeygenOutFor realPEParams addr st pub t.toList) q := by
    intro q
    unfold encodeKeygenOutFor encodeDirForNoEmptyBaseKeys encodePublicDir storesChangesToFiles
    rw [hst_empty.1, hst_empty.2, hkg_empty.1, hkg_empty.2]
    simp only [hnil_d, List.append_nil]
    rw [hown_eq, hsigned_eq, hopk_eq, hkot_eq, hklr_eq, hpub_split, hpub_pre_eq, hpub_loop_eq,
        hpub_opk_rhs, hpub_kot_rhs]
    exact revLookup_kg_reassemble q
      (revLookup_kg_priv_comm q hOpk_norm hKot_norm hKlr_norm)
      (revLookup_interleave_eq (List.range n) fPubOpk fPubKot q fun x _ y _ heq => by
        rw [hnorm_pub_opk, hnorm_pub_kot] at heq; simp at heq)
  funext p
  rw [filesOf_eq_of_keygenFilesOk hrhs_ok p]
  unfold fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]
    show fileOfEntry (if (normalizePath p).isEmpty then some .dir else
      commitStoresEntries fs0.entries kgSt (normalizePath p)) = _
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold commitStoresEntries
      rw [fe7, fe6, fe5, fe4, fe3, fe2, fe1, fe0]
      have hfoe0 : ∀ q : FsPath, fileOfEntry (fs0.entries q) =
          if isKeygenFilePathB q then revLookup [(coinsFile, t.toList)] q else none := by
        intro q
        rw [initFsState_pqKeygenInputsFor_entries]
        by_cases hqc : q = ["coins"]
        · subst hqc
          have hkb : isKeygenFilePathB ["coins"] = true := by decide
          have hrc : revLookup [(coinsFile, t.toList)] ["coins"] = some t.toList := by
            dsimp only [revLookup]; rw [show normalizePath coinsFile = ["coins"] by decide]; simp
          simp [hkb, hrc, fileOfEntry]
        · by_cases hkb : isKeygenFilePathB q = true
          · have hq := (isKeygenFilePathB_iff q).mp hkb
            have hrc : revLookup [(coinsFile, t.toList)] q = none := by
              dsimp only [revLookup]; rw [show normalizePath coinsFile = ["coins"] by decide]
              simp [Ne.symm hqc]
            simp [hqc, hq.1, hq.2, hkb, hrc, fileOfEntry]
          · simp only [Bool.not_eq_true] at hkb
            simp only [hqc, ↓reduceIte, hkb, Bool.false_eq_true]
            split <;> rfl
      rw [hfoe0]
      by_cases hfq : isKeygenFilePathB (normalizePath p) = true
      · simp only [hfq, ↓reduceIte]
        have hlhs := hrev_eq (normalizePath p)
        unfold storesChangesToFiles at hlhs
        simp only [revLookup_append, Option.or_assoc] at hlhs ⊢
        exact hlhs
      · simp only [Bool.not_eq_true] at hfq; simp [hfq]

/-- Committing `keygenStoresFinal` on `pqKeygenInputs P n t` yields the exact `fsView` of
`encodeKeygenOut` (`4n + 9` generated files plus untouched `coins`, no empty `.base-keys`) (`C19`). -/
theorem keygenStoresFinal_fsView_eq (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let inp := pqKeygenInputs P n t
    let fs0 := initFsState (cliProcessInputs inp)
    let (st, pub) := pqKeygenModel realPEParams realXeddsaSignVec P n t
    let entries' :=
      commitStoresEntries fs0.entries
        (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)
    fsView { fs0 with entries := entries' } =
      filesOf (encodeKeygenOut realPEParams st pub t.toList) :=
  keygenStoresFinal_fsView_eq_for P (partyAddress P) (validCliAddress_partyAddress P) n hn t

/-- `0-sorry` assembly of address-parametric `CliSpecPqxdhKeygenForOrExcusedAbort` from `C18`
adequacy and `C19` pure filesystem bridges. -/
theorem cli_bridge_keygen_for_ok {elf : ElfImage}
    (hexec : ∀ (addr : Address) (n : Nat), ValidCliAddress addr → n ≤ 100 →
      ∀ t : List.Vector (BitVec 8) (keygenTapeLen n),
        let inp := pqKeygenInputsFor addr n t
        let fs0 := initFsState (cliProcessInputs inp)
        let entries' :=
          commitStoresEntries fs0.entries
            (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
        CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
          (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList) →
        OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
          (· = .exited 0 [] (fsView { fs0 with entries := entries' }))) :
    CliSpecPqxdhKeygenForOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) realPEParams := by
  intro P addr n haddr hn t
  have hrun := hexec addr n haddr hn t (keygenStoresFinal_commit_valid_for addr haddr n hn t)
  have hfs := keygenStoresFinal_fsView_eq_for P addr haddr n hn t
  rcases hrun with ⟨o, ho, hpost⟩ | hexc
  · refine Or.inl ⟨o, ho, ?_⟩
    rw [hpost]
    unfold pqKeygenExpectedOutcomeFor
    dsimp only at hfs ⊢
    rw [hfs]
  · exact Or.inr hexc

/-- `0-sorry` assembly of `CliSpecPqxdhKeygenOrExcusedAbort` from `C18` adequacy and `C19` pure
filesystem bridges. -/
theorem cli_bridge_keygen_ok {elf : ElfImage}
    (hexec : ∀ (P : Party) (n : Nat), n ≤ 100 →
      ∀ t : List.Vector (BitVec 8) (keygenTapeLen n),
        let inp := pqKeygenInputs P n t
        let fs0 := initFsState (cliProcessInputs inp)
        let entries' :=
          commitStoresEntries fs0.entries
            (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList)
        CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.entries
          (keygenStoresFinal (bytesOfString (partyAddressName P)) 1#8 n t.toList) →
        OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
          (· = .exited 0 [] (fsView { fs0 with entries := entries' }))) :
    CliSpecPqxdhKeygenOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) realPEParams := by
  intro P n hn t
  have hrun := hexec P n hn t (keygenStoresFinal_commit_valid P n hn t)
  have hfs := keygenStoresFinal_fsView_eq P n hn t
  rcases hrun with ⟨o, ho, hpost⟩ | hexc
  · refine Or.inl ⟨o, ho, ?_⟩
    rw [hpost]
    unfold pqKeygenExpectedOutcome
    dsimp only at hfs ⊢
    rw [hfs]
  · exact Or.inr hexc

/-- Directory read-equivalence framing (`CliSpecDirReadEquiv`) for `cliRun elf`, specialized from
the address-parametric Plan-3 `CliExtendedForTwins` contract (`C19`). -/
theorem dirReadEquiv_cliRun {elf : ElfImage} (h : CliExtendedForTwins elf)
    (X : UnreachedPqxdhPrimitives) :
    CliSpecDirReadEquiv (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams := by
  intro st hdom
  have hp := validAddressPair_partyAddress
  have hdomF := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b t i₂ i₁ hs_none hfs hargv hstdin hfeq
    obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
    have hi : pqInitInputsFor realPEParams (partyAddress .A) (partyAddress .B) st b t =
        pqInitInputs realPEParams st b t := pqInitInputsFor_partyAddress realPEParams st b t
    have h1 := h.initFilesFor X hp st ((publicBundleOf b).files bundleDir) b t i₂ hdomF hs_none
      (bundleFilesFlat_publicBundle b) hcap hparse
      ⟨hfs, by rw [show pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) st
          ((publicBundleOf b).files bundleDir) t = pqInitInputs realPEParams st b t from hi]; exact hargv.symm,
        by rw [show pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) st
          ((publicBundleOf b).files bundleDir) t = pqInitInputs realPEParams st b t from hi]; exact hstdin.symm,
        by rw [show pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) st
          ((publicBundleOf b).files bundleDir) t = pqInitInputs realPEParams st b t from hi]; exact hfeq⟩
    simpa only [show pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) st
        ((publicBundleOf b).files bundleDir) t = pqInitInputs realPEParams st b t from hi,
      pqInitModelFor_eq, pqxdhExpectedOutcomeFor_partyAddress] using h1
  · intro m r i₂ i₁ hm_lt hfs hargv hstdin hfeq
    have hi := pqSendInputsFor_partyAddress realPEParams st m r
    have h2 := h.sendFor hp st hdomF m r i₂ hm_lt
      ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
    simpa only [hi, pqSendModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] using h2
  · intro c rc i₂ i₁ hc_lt hfs hargv hstdin hfeq
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wireWhisper :: c) rc
    have h3 := h.recvWhisperFor hp st hdomF c rc i₂ hc_lt
      ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
    simpa only [hi, pqRecvWhisperModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] using h3
  · intro m rc i₂ i₁ hin hm_all hfs hargv hstdin hfeq
    have hblt := canonical_bytes_length_le m hin
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: m.bytes) rc
    obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
    · have hmod_e : pqRecvPrekeyModel X realPEParams st m rc = some none := by
        unfold pqRecvPrekeyModel; rw [htf]
      have h4 := h.pksmParseNoneFor hp st hdomF m.bytes rc i₂ hblt (hcan_err e htf)
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
      simpa only [hi, hmod_e, pqxdhExpectedOutcome, observe, Option.map_some, Option.map_none] using h4
    · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
      have h4 := h.validMatchFor X hp st hdomF m.bytes pm m rc i₂ hblt hparse hpk hin hm_all
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
      simpa only [hi, pqRecvPrekeyModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] using h4
  · intro c rc i₂ i₁ hc_lt hn2 hn3 hfs hargv hstdin hfeq
    have hi := pqRecvInputsFor_partyAddress realPEParams st c rc
    have h5 := h.recvOtherFor hp st hdomF c rc i₂ hc_lt hn2 hn3
      ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
    simpa only [hi] using h5
  · intro x g hs m rc i₂ i₁ hin hnm hfs hargv hstdin hfeq
    have hblt := canonical_bytes_length_le m hin
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: m.bytes) rc
    obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
    · have hmod_e : pqRecvPrekeyModel X realPEParams { st with session := none } m rc = some none := by
        unfold pqRecvPrekeyModel; rw [htf]
      have h6 := h.pksmParseNoneFor hp st hdomF m.bytes rc i₂ hblt (hcan_err e htf)
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
      rcases h6 with ⟨o₂, ho₂, hpost⟩ | hexc
      · refine Or.inl ⟨o₂, ho₂, ?_⟩
        rw [hi] at hpost
        by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
        · simp only [hgt, ↓reduceIte] at hpost ⊢; exact hpost
        · simp only [hgt, ↓reduceIte] at hpost ⊢
          refine ⟨.exited 1 [] (filesOf (pqRecvInputs realPEParams st
            (wirePrekey :: m.bytes) rc).files), ?_, hpost⟩
          rw [hmod_e]; unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; rfl
      · exact Or.inr hexc
    · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
      have h6 := h.validOverFor X hp st hdomF x g hs m.bytes pm m rc i₂ hblt hparse hpk hin hnm
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
      rcases h6 with ⟨o₂, ho₂, ⟨o₁, hmatch, hdir⟩⟩ | hexc
      · refine Or.inl ⟨o₂, ho₂, ?_⟩
        rw [hi] at hdir
        rw [hi, addrOfParty_partyAddress, pqRecvPrekeyModelFor_partyAddress,
            outcomeMatchesModelExceptPathFor_partyAddress] at hmatch
        by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
        · simp only [hgt, ↓reduceIte] at hmatch ⊢; exact hmatch ▸ hdir
        · simp only [hgt, ↓reduceIte] at hmatch ⊢; exact ⟨o₁, hmatch.1, hdir⟩
      · exact Or.inr hexc

end LibsignalBinary.Proofs.Cli.MainBridgeKeygen
