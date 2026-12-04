/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap -- proof-setup: allow-public-import

/-!
# CLI Party Addresses, VFS Loadability, & `DirValidRead` Helpers (`Cli.MainBridge2`)

Proves party-address, VFS loadability, and `DirValidRead` / `revLookup` helper lemmas for
[LibsignalBinary](../../../README.md):
1. Party address UTF-8 / `bytesOfString`, `serviceIdParse`, `parseCliAddress`, `isSameAccountBool`,
   and injective `u32` decimal / `.base-keys` store keys,
2. `FlatTwoTierFiles`, `FilesVisibleRaw`, and `LoadableFile` for `encodeDir`, `BundleFilesFlatRaw`,
   `publicBundleOf`, and `pqInputs`,
3. `DirValidRead` and `Nodup` `revLookup` decomposition helpers for `encodeDir W st`,
4. Address-parametric `*For` generalizations over arbitrary `ValidCliAddress` / `ValidAddressPair`
   and `ReachablePqxdhSessionFor` session-cap wrappers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge2

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open Carbon (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (GhostState IdentityKey)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields RecordExtras djbKey encodeRecordUnderExtras kyberKey
  partyAddressName
)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8 uuidTryParse serviceIdParse)
open CryptoVerification.SignalSession (
  Cmd Address PublicBundle PqParty PqxdhPartyInSpecDomain
  stdioPaths partyDirs bundleDir fileCapBytes
  addressFile identityKeyPairFile registrationIdFile coinsFile
  identityFile sessionFile signedPreKeyFile oneTimePreKeyFile
  oneTimeKyberPreKeyFile lastResortKyberPreKeyFile baseKeysFile
  partyAddress textBytes le32 kyberRecordBytes baseKeysBytes
  encodeDir pqInputs publicBundleOf filesFold dirsFold LoadablePath
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (FilesVisibleRaw LoadableFile)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv (ReachPqInvCli)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (
  ReachablePqxdhSessionWithAddrs encodeDirWithAddrs pqxdhSessionParamsWithAddrs
  reachPqWithAddrs_invCli reachPqWithAddrs_topStateTight reachPqWithAddrs_pqLength_le_286196
  reachPqWithAddrs_encodeRecordX_length_le_pq_add_923135
  reachPqWithAddrs_encodeRecordX_length_le_1209331
  reachPqWithAddrs_encodeRecordX_length_lt_fileCapBytes
  reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
  encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress ValidAddressPair addrOfParty
  serializedAddressesFor pqxdhSessionParamsFor ReachablePqxdhSessionFor
  encodeDirFor pqInputsFor PqxdhPartyInSpecDomainFor
  isAciUuid_length validCliAddress_text_bytes_split validCliAddress_text_length
  textBytes_validCliAddress bytesOfString_cStringOfBytes
  cStringOfBytes_validCliName cStringOfBytes_validCliAddress
  bytesOfString_validCliName_no_nul bytesOfString_validCliAddress_no_nul
  validComp_validCliName validComp_validCliAddressText
  serviceIdParse_isAciUuid serviceIdParse_isAciUuid_isSome serviceIdParse_isAciUuid_inj
  findLastByte_validCliAddress bytesOfString_validCliAddress_take_36
  bytesOfString_validCliAddress_drop_37 parseDecimalU8Acc parseDecimalU8Acc_toString_device
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes addressTextBytes parseDecimalU8Digits parseDeviceIdBytes parseCliAddress
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten decimalBytes_no_nul
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirLookup dirEffectivePath DirValidRead baseKeysSuffixBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  ext_decimalBytes_eq cStringOfBytes_append
  bytesOfString_no_nul cStringOfBytes_bytesOfString cStringOfBytes_decimalBytes
  cStringOfBytes_pathBytes cStringOfBytes_static
  ValidComp normalizePath_single normalizePath_pair
  validRelFilePath_single validRelFilePath_pair ancestorWalkErrno_single ancestorWalkErrno_pair
  validComp_toString_u32 validComp_baseKeys_u32 validComp_storeDirs
  pqRootFileNames pqTopDirNames FlatTwoTierFiles revLookup
  flatTwoTierFiles_append IsFileQueryPath
  flat_mem_isFileQueryPath filesFold_entries_of_flat dirsFold_partyDirs_entries
  storeCommitDirNames ValidStoreKey
)

/-! ## 1. Party Addresses, Decimal Injectivity, & `ValidStoreKey` Helpers -/

theorem toString_nat_inj {n m : Nat} (h : toString n = toString m) : n = m := by
  have hl : (toString n).toList = (toString m).toList := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
      String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

theorem u32_toString_inj {a b : BitVec 32} (h : toString a.toNat = toString b.toNat) : a = b :=
  BitVec.eq_of_toNat_eq (toString_nat_inj h)

theorem toString_u32_ne_baseKeys (a b : BitVec 32) :
    toString a.toNat ≠ toString b.toNat ++ ".base-keys" := by
  intro heq
  have hl : (toString a.toNat).toList = (toString b.toNat).toList ++ (".base-keys" : String).toList := by
    simpa [String.toList_append] using congrArg String.toList heq
  have hmem : '.' ∈ (toString a.toNat).toList := by
    rw [hl, List.mem_append]; exact Or.inr (by decide)
  have hl2 : (toString a.toNat).toList = Nat.toDigits 10 a.toNat := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hdig := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl2 ▸ hmem)
  revert hdig; decide

theorem baseKeys_u32_inj {a b : BitVec 32}
    (h : toString a.toNat ++ ".base-keys" = toString b.toNat ++ ".base-keys") : a = b := by
  have hl : (toString a.toNat).toList ++ (".base-keys" : String).toList =
      (toString b.toNat).toList ++ (".base-keys" : String).toList := by
    simpa [String.toList_append] using congrArg String.toList h
  exact u32_toString_inj (String.ext (List.append_cancel_right hl))

private theorem toString_one_eq : toString (1 : Nat) = "1" := by
  have ht1 : toString (1 : Nat) = String.singleton (Nat.digitChar 1) := Nat.repr_of_lt (by omega)
  rw [ht1, Nat.digitChar_eq_one.mpr rfl]
  apply String.ext; rw [String.toList_singleton]; decide

theorem partyAddress_text_eq (P : Party) :
    (partyAddress P).text = partyAddressName P ++ ".1" := by
  unfold partyAddress Address.text; rw [toString_one_eq, String.append_assoc]; rfl

theorem partyAddress_A_text :
    (partyAddress .A).text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
  rw [partyAddress_text_eq]; apply String.ext; rw [String.toList_append]; decide

theorem partyAddress_B_text :
    (partyAddress .B).text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
  rw [partyAddress_text_eq]; apply String.ext; rw [String.toList_append]; decide

theorem validComp_partyAddressName (P : Party) : ValidComp (partyAddressName P) := by
  cases P <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem validComp_partyAddressText (P : Party) : ValidComp (partyAddress P).text := by
  cases P
  · rw [partyAddress_A_text]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · rw [partyAddress_B_text]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem validComp_rootFiles :
    ValidComp "address" ∧ ValidComp "identity-key-pair" ∧
    ValidComp "registration-id" ∧ ValidComp "coins" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem validComp_bundleFiles :
    ValidComp "identity-key" ∧ ValidComp "registration-id" ∧ ValidComp "signed-pre-key" ∧
    ValidComp "kyber-pre-key" ∧ ValidComp "one-time-pre-key" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i acc = acc.reverse ++ arr.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  split
  · next hlt =>
    have hlt' : i < arr.toList.length := hlt
    have hg : (⟨arr⟩ : ByteArray).get! i = arr.toList[i] := by
      show arr[i]! = arr.toList[i]
      rw [getElem!_pos arr i hlt, Array.getElem_toList]
    rw [byteArray_loop_eq arr (i + 1), List.reverse_cons, List.append_assoc,
        List.singleton_append, hg, ← List.drop_eq_getElem_cons hlt']
  · next hge =>
    simp [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)]
termination_by arr.size - i
decreasing_by
  have : i < (⟨arr⟩ : ByteArray).size := ‹_›
  exact Nat.sub_lt_sub_left this (Nat.lt_succ_self i)

private theorem byteArray_toList_eq_data (b : ByteArray) : b.toList = b.data.toList := by
  cases b with | mk arr => rw [ByteArray.toList.eq_1, byteArray_loop_eq]; simp

private theorem utf8_toList_eq_flatMap (s : String) :
    s.toUTF8.toList = List.flatMap String.utf8EncodeCharFast s.toList := by
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode.eq_1,
      byteArray_toList_eq_data, List.toList_data_toByteArray,
      String.utf8EncodeChar_eq_utf8EncodeCharFast]

theorem textBytes_partyAddress (P : Party) :
    textBytes (partyAddress P).text = bytesOfString (partyAddress P).text := by
  unfold textBytes utf8; rw [utf8_toList_eq_flatMap]
  cases P
  · rw [partyAddress_A_text]; decide
  · rw [partyAddress_B_text]; decide

theorem addressTextBytes_party (P : Party) :
    addressTextBytes (bytesOfString (partyAddressName P)) 1#8 =
      bytesOfString (partyAddress P).text := by
  have hd1 : decimalBytes (1#8).toNat = [0x31#8] := by unfold decimalBytes; decide
  unfold addressTextBytes; rw [hd1]
  cases P
  · rw [partyAddress_A_text]; decide
  · rw [partyAddress_B_text]; decide

theorem cStringOfBytes_partyName (P : Party) :
    cStringOfBytes (bytesOfString (partyAddressName P)) = partyAddressName P :=
  cStringOfBytes_bytesOfString (by cases P <;> decide)

theorem cStringOfBytes_partyAddr (P : Party) :
    cStringOfBytes (bytesOfString (partyAddress P).text) = (partyAddress P).text :=
  cStringOfBytes_bytesOfString (by
    cases P
    · rw [partyAddress_A_text]; decide
    · rw [partyAddress_B_text]; decide)

theorem serviceIdParse_partyAddressName (P : Party) :
    (serviceIdParse uuidTryParse (bytesOfString (partyAddressName P))).isSome = true := by
  unfold serviceIdParse; rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  cases P <;> decide

theorem parseCliAddress_partyAddressText (P : Party) :
    parseCliAddress uuidTryParse (bytesOfString (partyAddress P).text) =
      some (bytesOfString (partyAddressName P), 1#8) := by
  unfold parseCliAddress serviceIdParse
  rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  cases P
  · rw [partyAddress_A_text]; decide
  · rw [partyAddress_B_text]; decide

theorem isSameAccountBool_party_other (P : Party) (ikA ikB : IdentityKey) :
    isSameAccountBool ikA (bytesOfString (partyAddressName P))
      ikB (bytesOfString (partyAddressName P.other)) = false := by
  cases hb : (ikA == ikB)
  · simp [isSameAccountBool, hb]
  · unfold isSameAccountBool serviceIdParse
    rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word, hb]
    cases P <;> decide

theorem validStoreKey_partyName (P : Party) :
    ValidStoreKey (bytesOfString (partyAddressName P)) := by
  refine ⟨by cases P <;> decide, by cases P <;> decide,
    bytesOfString_no_nul (by cases P <;> decide), ?_⟩
  rw [cStringOfBytes_partyName]; exact validComp_partyAddressName P

theorem validStoreKey_partyAddr (P : Party) :
    ValidStoreKey (addressTextBytes (bytesOfString (partyAddressName P)) 1#8) := by
  rw [addressTextBytes_party]
  have h1 : 1 ≤ (bytesOfString (partyAddress P).text).length := by
    cases P
    · rw [partyAddress_A_text]; decide
    · rw [partyAddress_B_text]; decide
  have h2 : (bytesOfString (partyAddress P).text).length ≤ 250 := by
    cases P
    · rw [partyAddress_A_text]; decide
    · rw [partyAddress_B_text]; decide
  have h3 : ∀ c ∈ (partyAddress P).text.toList, 0 < c.toNat ∧ c.toNat < 256 := by
    cases P
    · rw [partyAddress_A_text]; decide
    · rw [partyAddress_B_text]; decide
  refine ⟨h1, h2, bytesOfString_no_nul h3, ?_⟩
  rw [cStringOfBytes_partyAddr]; exact validComp_partyAddressText P

theorem validStoreKey_decimal_u32 (id : BitVec 32) : ValidStoreKey (decimalBytes id.toNat) := by
  rw [ext_decimalBytes_eq]
  refine ⟨decimalBytes_length_pos id.toNat,
    Nat.le_trans (decimalBytes_u32_length_le_ten id.isLt) (by omega),
    decimalBytes_no_nul id.toNat, ?_⟩
  rw [← ext_decimalBytes_eq, cStringOfBytes_decimalBytes]; exact validComp_toString_u32 id

theorem validStoreKey_baseKeys_u32 (id : BitVec 32) :
    ValidStoreKey (decimalBytes id.toNat ++ baseKeysSuffixBytes) := by
  have hd := validStoreKey_decimal_u32 id
  have hl10 : (decimalBytes id.toNat).length ≤ 10 := by
    rw [ext_decimalBytes_eq]; exact decimalBytes_u32_length_le_ten id.isLt
  have hs : baseKeysSuffixBytes.length = 10 := rfl
  refine ⟨by simp [List.length_append]; omega, by simp [List.length_append, hs]; omega, ?_, ?_⟩
  · rw [List.mem_append]; rintro (h1 | h2) <;> [exact hd.2.2.1 h1; (revert h2; decide)]
  · rw [cStringOfBytes_append, cStringOfBytes_decimalBytes, cStringOfBytes_static.2.2.2.2.2.2.2.2.2.2.2.1]
    exact validComp_baseKeys_u32 id

/-! ## 2. `FlatTwoTierFiles`, `FilesVisibleRaw`, & `LoadableFile` for `encodeDir` & `pqInputs` -/

theorem filesVisibleRaw_of_flat {files : List (String × List (BitVec 8))}
    (hflat : FlatTwoTierFiles files) : FilesVisibleRaw files := by
  intro f hf; have hfq := flat_mem_isFileQueryPath hflat hf
  refine ⟨hfq.1, fun hstd => ?_⟩
  have hstd_eq : stdioPaths.map normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide
  rw [hstd_eq] at hstd
  rcases hflat f hf with ⟨r, hr, hnorm⟩ | ⟨_, _, _, hnorm⟩
  · rw [hnorm] at hstd
    simp only [pqRootFileNames, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> revert hstd <;> decide
  · rw [hnorm] at hstd; simp at hstd

private theorem store_file_prefixes (P : Party) (id : BitVec 32) :
    identityFile (partyAddressName P) = "identities" ++ "/" ++ partyAddressName P ∧
    sessionFile (partyAddress P) = "sessions" ++ "/" ++ (partyAddress P).text ∧
    signedPreKeyFile id = "signed-pre-keys" ++ "/" ++ toString id.toNat ∧
    oneTimePreKeyFile id = "one-time-pre-keys" ++ "/" ++ toString id.toNat ∧
    oneTimeKyberPreKeyFile id = "one-time-kyber-pre-keys" ++ "/" ++ toString id.toNat ∧
    lastResortKyberPreKeyFile id = "last-resort-kyber-pre-keys" ++ "/" ++ toString id.toNat ∧
    baseKeysFile id = "last-resort-kyber-pre-keys" ++ "/" ++ (toString id.toNat ++ ".base-keys") := by
  have h1 : ("identities/" : String) = "identities" ++ "/" := by decide
  have h2 : ("sessions/" : String) = "sessions" ++ "/" := by decide
  have h3 : ("signed-pre-keys/" : String) = "signed-pre-keys" ++ "/" := by decide
  have h4 : ("one-time-pre-keys/" : String) = "one-time-pre-keys" ++ "/" := by decide
  have h5 : ("one-time-kyber-pre-keys/" : String) = "one-time-kyber-pre-keys" ++ "/" := by decide
  have h6 : ("last-resort-kyber-pre-keys/" : String) = "last-resort-kyber-pre-keys" ++ "/" := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold identityFile; rw [h1]
  · unfold sessionFile; rw [h2]
  · unfold signedPreKeyFile; rw [h3]
  · unfold oneTimePreKeyFile; rw [h4]
  · unfold oneTimeKyberPreKeyFile; rw [h5]
  · unfold lastResortKyberPreKeyFile; rw [h6]
  · unfold baseKeysFile; rw [String.append_assoc, h6]

theorem normalizePath_encodeDir_paths (P : Party) (id : BitVec 32) :
    normalizePath addressFile = ["address"] ∧
    normalizePath identityKeyPairFile = ["identity-key-pair"] ∧
    normalizePath registrationIdFile = ["registration-id"] ∧
    normalizePath coinsFile = ["coins"] ∧
    normalizePath (identityFile (partyAddressName P)) = ["identities", partyAddressName P] ∧
    normalizePath (sessionFile (partyAddress P)) = ["sessions", (partyAddress P).text] ∧
    normalizePath (signedPreKeyFile id) = ["signed-pre-keys", toString id.toNat] ∧
    normalizePath (oneTimePreKeyFile id) = ["one-time-pre-keys", toString id.toNat] ∧
    normalizePath (oneTimeKyberPreKeyFile id) = ["one-time-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (lastResortKyberPreKeyFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (baseKeysFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  obtain ⟨va, vi, vr, vc⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := store_file_prefixes P id
  exact ⟨normalizePath_single va, normalizePath_single vi, normalizePath_single vr,
    normalizePath_single vc,
    p1 ▸ normalizePath_pair vd_id (validComp_partyAddressName P),
    p2 ▸ normalizePath_pair vd_se (validComp_partyAddressText P),
    p3 ▸ normalizePath_pair vd_sp (validComp_toString_u32 id),
    p4 ▸ normalizePath_pair vd_op (validComp_toString_u32 id),
    p5 ▸ normalizePath_pair vd_ko (validComp_toString_u32 id),
    p6 ▸ normalizePath_pair vd_kl (validComp_toString_u32 id),
    p7 ▸ normalizePath_pair vd_kl (validComp_baseKeys_u32 id)⟩

theorem flatTwoTierFiles_encodeDir (W : PEParams) (st : PqParty) :
    FlatTwoTierFiles (encodeDir W st) := by
  intro f hf
  have hp0 := normalizePath_encodeDir_paths st.party.other 0#32
  unfold encodeDir at hf; simp only [List.mem_append] at hf
  rcases hf with ((((((hf_hdr | hf_peer) | hf_sess) | hf_sig) | hf_ot) | hf_kot) | hf_klr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_hdr
    rcases hf_hdr with rfl | rfl | rfl
    · exact Or.inl ⟨"address", by decide, hp0.1⟩
    · exact Or.inl ⟨"identity-key-pair", by decide, hp0.2.1⟩
    · exact Or.inl ⟨"registration-id", by decide, hp0.2.2.1⟩
  · cases hp : st.peerId with
    | none => simp [hp] at hf_peer
    | some k =>
      simp only [hp, List.mem_singleton] at hf_peer; subst hf_peer
      exact Or.inr ⟨"identities", by decide, _, hp0.2.2.2.2.1⟩
  · cases hs : st.session with
    | none => simp [hs] at hf_sess
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, List.mem_singleton] at hf_sess; subst hf_sess
      exact Or.inr ⟨"sessions", by decide, _, hp0.2.2.2.2.2.1⟩
  · rw [List.mem_map] at hf_sig; rcases hf_sig with ⟨⟨i, _⟩, -, rfl⟩
    exact Or.inr ⟨"signed-pre-keys", by decide, _,
      (normalizePath_encodeDir_paths st.party.other i).2.2.2.2.2.2.1⟩
  · rw [List.mem_map] at hf_ot; rcases hf_ot with ⟨⟨i, _⟩, -, rfl⟩
    exact Or.inr ⟨"one-time-pre-keys", by decide, _,
      (normalizePath_encodeDir_paths st.party.other i).2.2.2.2.2.2.2.1⟩
  · rw [List.mem_map] at hf_kot; rcases hf_kot with ⟨⟨i, _⟩, -, rfl⟩
    exact Or.inr ⟨"one-time-kyber-pre-keys", by decide, _,
      (normalizePath_encodeDir_paths st.party.other i).2.2.2.2.2.2.2.2.1⟩
  · rw [List.mem_flatten] at hf_klr; rcases hf_klr with ⟨sub, hsub, hfin⟩
    rw [List.mem_map] at hsub; rcases hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have hpi := normalizePath_encodeDir_paths st.party.other i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
    rcases hfin with rfl | rfl
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by decide, _, hpi.2.2.2.2.2.2.2.2.2.1⟩
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by decide, _, hpi.2.2.2.2.2.2.2.2.2.2⟩

theorem flatTwoTierFiles_bundleFilesFlat {extra : List (String × List (BitVec 8))}
    (hex : BundleFilesFlatRaw extra) : FlatTwoTierFiles extra := by
  intro f hf; obtain ⟨⟨nm, hnorm⟩, _⟩ := hex f hf; exact Or.inr ⟨bundleDir, by decide, nm, hnorm⟩

theorem flatTwoTierFiles_coins (coins : List (BitVec 8)) :
    FlatTwoTierFiles [(coinsFile, coins)] := by
  intro f hf; rw [List.mem_singleton] at hf; subst hf
  exact Or.inl ⟨"coins", by decide, normalizePath_single validComp_rootFiles.2.2.2⟩

theorem flatTwoTierFiles_pqInputs (W : PEParams) (st : PqParty) (cmd : Cmd)
    {extra : List (String × List (BitVec 8))} (hex : BundleFilesFlatRaw extra)
    (coins stdin : List (BitVec 8)) :
    FlatTwoTierFiles (pqInputs W st cmd extra coins stdin).files :=
  flatTwoTierFiles_append
    (flatTwoTierFiles_append (flatTwoTierFiles_encodeDir W st) (flatTwoTierFiles_bundleFilesFlat hex))
    (flatTwoTierFiles_coins coins)

private theorem loadablePath_of_validRel {p : String} (h : Carbon.ValidRelFilePath p) :
    LoadablePath p := ⟨h.2.1, h.2.2.1⟩

theorem loadableFiles_encodeDir {W : PEParams} {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain W st) : ∀ f ∈ encodeDir W st, LoadableFile f := by
  intro f hf
  have hlen : f.2.length ≤ MAX_LFS_FILESIZE := by
    have hlt := (hdom.2.1 f hf).1; unfold MAX_LFS_FILESIZE; omega
  refine ⟨?_, hlen⟩; apply loadablePath_of_validRel
  obtain ⟨va, vi, vr, _⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  obtain ⟨p1, p2, _, _, _, _, _⟩ := store_file_prefixes st.party.other 0#32
  unfold encodeDir at hf; simp only [List.mem_append] at hf
  rcases hf with ((((((hf_hdr | hf_peer) | hf_sess) | hf_sig) | hf_ot) | hf_kot) | hf_klr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_hdr
    rcases hf_hdr with rfl | rfl | rfl
    · exact validRelFilePath_single va
    · exact validRelFilePath_single vi
    · exact validRelFilePath_single vr
  · cases hp : st.peerId with
    | none => simp [hp] at hf_peer
    | some _ =>
      simp only [hp, List.mem_singleton] at hf_peer; subst hf_peer
      exact p1 ▸ validRelFilePath_pair vd_id (validComp_partyAddressName st.party.other)
  · cases hs : st.session with
    | none => simp [hs] at hf_sess
    | some xg =>
      rcases xg with ⟨_, _⟩; simp only [hs, List.mem_singleton] at hf_sess; subst hf_sess
      exact p2 ▸ validRelFilePath_pair vd_se (validComp_partyAddressText st.party.other)
  · rw [List.mem_map] at hf_sig; rcases hf_sig with ⟨⟨i, _⟩, -, rfl⟩
    exact (store_file_prefixes st.party.other i).2.2.1 ▸
      validRelFilePath_pair vd_sp (validComp_toString_u32 i)
  · rw [List.mem_map] at hf_ot; rcases hf_ot with ⟨⟨i, _⟩, -, rfl⟩
    exact (store_file_prefixes st.party.other i).2.2.2.1 ▸
      validRelFilePath_pair vd_op (validComp_toString_u32 i)
  · rw [List.mem_map] at hf_kot; rcases hf_kot with ⟨⟨i, _⟩, -, rfl⟩
    exact (store_file_prefixes st.party.other i).2.2.2.2.1 ▸
      validRelFilePath_pair vd_ko (validComp_toString_u32 i)
  · rw [List.mem_flatten] at hf_klr; rcases hf_klr with ⟨sub, hsub, hfin⟩
    rw [List.mem_map] at hsub; rcases hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have ps := store_file_prefixes st.party.other i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
    rcases hfin with rfl | rfl
    · exact ps.2.2.2.2.2.1 ▸ validRelFilePath_pair vd_kl (validComp_toString_u32 i)
    · exact ps.2.2.2.2.2.2 ▸ validRelFilePath_pair vd_kl (validComp_baseKeys_u32 i)

theorem loadableFile_coins {coins : List (BitVec 8)} (hlen : coins.length < 2 ^ 31) :
    LoadableFile (coinsFile, coins) :=
  ⟨loadablePath_of_validRel (validRelFilePath_single validComp_rootFiles.2.2.2),
   by dsimp only; unfold MAX_LFS_FILESIZE; omega⟩

theorem bundle_file_paths :
    bundleDir ++ "/identity-key" = bundleDir ++ "/" ++ "identity-key" ∧
    bundleDir ++ "/registration-id" = bundleDir ++ "/" ++ "registration-id" ∧
    bundleDir ++ "/signed-pre-key" = bundleDir ++ "/" ++ "signed-pre-key" ∧
    bundleDir ++ "/kyber-pre-key" = bundleDir ++ "/" ++ "kyber-pre-key" ∧
    bundleDir ++ "/one-time-pre-key" = bundleDir ++ "/" ++ "one-time-pre-key" :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem bundleFilesFlat_publicBundle (b : PreKeyBundleFields) :
    BundleFilesFlatRaw ((publicBundleOf b).files bundleDir) := by
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles
  obtain ⟨bp1, bp2, bp3, bp4, bp5⟩ := bundle_file_paths
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  intro f hf; unfold PublicBundle.files publicBundleOf at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hdjb : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun v => by
    unfold djbKey; rw [List.length_cons, List.Vector.toList_length]
  have hkyb : (kyberKey b.kpkPub).length = 1569 := by
    unfold kyberKey; rw [List.length_cons, List.Vector.toList_length]
  have hle : ∀ x : BitVec 32, (le32 x).length = 4 := fun _ => rfl
  have hsig_s : b.spkSig.toList.length = 64 := List.Vector.toList_length _
  have hsig_k : b.kpkSig.toList.length = 64 := List.Vector.toList_length _
  rcases hf with (rfl | rfl | rfl | rfl) | hf_opk
  · refine ⟨⟨"identity-key", by dsimp only; rw [bp1]; exact normalizePath_pair vbd vb1⟩, ?_⟩
    change (djbKey b.idPub).length < 2 ^ 31; rw [hdjb]; omega
  · refine ⟨⟨"registration-id", by dsimp only; rw [bp2]; exact normalizePath_pair vbd vb2⟩, ?_⟩
    change (le32 b.regId).length < 2 ^ 31; rw [hle]; omega
  · refine ⟨⟨"signed-pre-key", by dsimp only; rw [bp3]; exact normalizePath_pair vbd vb3⟩, ?_⟩
    change (le32 b.spkId ++ djbKey b.spkPub ++ b.spkSig.toList).length < 2 ^ 31
    rw [List.length_append, List.length_append, hle, hdjb, hsig_s]; omega
  · refine ⟨⟨"kyber-pre-key", by dsimp only; rw [bp4]; exact normalizePath_pair vbd vb4⟩, ?_⟩
    change (le32 b.kpkId ++ kyberKey b.kpkPub ++ b.kpkSig.toList).length < 2 ^ 31
    rw [List.length_append, List.length_append, hle, hkyb, hsig_k]; omega
  · cases hopk : b.opk with
    | none => simp [hopk] at hf_opk
    | some ik =>
      rcases ik with ⟨id, k⟩; simp only [hopk, Option.map, List.mem_singleton] at hf_opk
      subst hf_opk
      refine ⟨⟨"one-time-pre-key", by dsimp only; rw [bp5]; exact normalizePath_pair vbd vb5⟩, ?_⟩
      change (le32 id ++ djbKey k).length < 2 ^ 31
      rw [List.length_append, hle, hdjb]; omega

/-! ## 3. `DirValidRead` & `revLookup` Decomposition Helpers -/

theorem dirValidRead_root_of_flat {i : ProcessInputs} {extraDirs : List String}
    (hdirs : i.dirs = partyDirs ++ extraDirs) (hextra : ∀ d ∈ extraDirs, d = bundleDir)
    (hflat : FlatTwoTierFiles i.files) {nameBytes : List (BitVec 8)} {rStr : String}
    (hlen : nameBytes.length ≤ 32) (hnul : 0#8 ∉ nameBytes)
    (hstr : cStringOfBytes nameBytes = rStr) (hcomp : ValidComp rStr)
    (hr_mem : rStr ∈ pqRootFileNames) (ch : DirChanges)
    (hch : ∀ v, dirLookup ch nameBytes = some v → v.length ≤ FILE_CAP) :
    DirValidRead (initFsState i).entries [] ch nameBytes := by
  unfold DirValidRead
  cases hlk : dirLookup ch nameBytes with
  | some v => exact hch v hlk
  | none =>
    dsimp only; rw [show dirEffectivePath [] nameBytes = nameBytes from rfl]
    have hnorm : normalizePath (cStringOfBytes nameBytes) = [rStr] := by
      rw [hstr]; exact normalizePath_single hcomp
    have hfq : IsFileQueryPath [rStr] := by
      refine ⟨by simp, fun d hd he => ?_, fun _ he => by simp at he⟩
      rw [List.singleton_inj] at he
      simp only [pqRootFileNames, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl <;> subst he <;> revert hd <;> decide
    obtain ⟨_, _, hnfq_base⟩ := dirsFold_partyDirs_entries extraDirs hextra
    obtain ⟨_, _, hf_ndir, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
    have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
    refine ⟨by simp; omega, by omega, hnul, ?_, ?_, ?_⟩
    · rw [hstr]; exact validRelFilePath_single hcomp
    · rw [hnorm, he_init]
      refine hf_ndir [rStr] (fun d hd he => hfq.2.1 d hd he) ?_
      rw [hdirs, hnfq_base [rStr] hfq]; simp
    · rw [hstr]; exact ancestorWalkErrno_single _ hcomp

theorem dirValidRead_sec_of_flat {i : ProcessInputs} {extraDirs : List String}
    (hdirs : i.dirs = partyDirs ++ extraDirs) (hextra : ∀ d ∈ extraDirs, d = bundleDir)
    (hflat : FlatTwoTierFiles i.files) {dirBytes nameBytes : List (BitVec 8)} {dirStr : String}
    (hdir_ne : dirBytes.isEmpty = false) (hdir_len : dirBytes.length ≤ 32)
    (hdir_nul : 0#8 ∉ dirBytes) (hdir_str : cStringOfBytes dirBytes = dirStr)
    (hdir_comp : ValidComp dirStr) (hdir_mem : dirStr ∈ storeCommitDirNames)
    (hk : ValidStoreKey nameBytes) (ch : DirChanges)
    (hch : ∀ v, dirLookup ch nameBytes = some v → v.length ≤ FILE_CAP) :
    DirValidRead (initFsState i).entries dirBytes ch nameBytes := by
  unfold DirValidRead
  cases hlk : dirLookup ch nameBytes with
  | some v => exact hch v hlk
  | none =>
    dsimp only; obtain ⟨hk1, hk250, hk_nul, hk_comp⟩ := hk
    have heff : dirEffectivePath dirBytes nameBytes = pathBytes dirBytes nameBytes := by
      simp [dirEffectivePath, hdir_ne]
    have heff_str : cStringOfBytes (dirEffectivePath dirBytes nameBytes) =
        dirStr ++ "/" ++ cStringOfBytes nameBytes := by
      rw [heff, cStringOfBytes_pathBytes, hdir_str]
    have hnorm : normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) =
        [dirStr, cStringOfBytes nameBytes] := by rw [heff_str]; exact normalizePath_pair hdir_comp hk_comp
    have hfq : IsFileQueryPath [dirStr, cStringOfBytes nameBytes] := by
      refine ⟨by simp, fun d _ he => by simp at he, fun _ he => ?_⟩
      injection he with hs _
      have hm : ∀ x ∈ storeCommitDirNames, x ≠ "public" := by decide
      exact hm dirStr hdir_mem hs
    obtain ⟨hd_base, _, hnfq_base⟩ := dirsFold_partyDirs_entries extraDirs hextra
    obtain ⟨hf_dirs, _, hf_ndir, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
    have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
    have hdir_entry : (initFsState i).entries [dirStr] = some .dir := by
      rw [he_init]
      have hm : ∀ x ∈ storeCommitDirNames,
          x ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
            "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys", "public"] ∧
          x ∈ pqTopDirNames := by decide
      exact hf_dirs dirStr (hm dirStr hdir_mem).2 (hdirs ▸ hd_base dirStr (hm dirStr hdir_mem).1)
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heff]; unfold pathBytes; simp; omega
    · rw [heff]; unfold pathBytes; simp only [List.mem_append, List.mem_singleton]
      rintro ((h1 | h2) | h3) <;> [exact hdir_nul h1; (revert h2; decide); exact hk_nul h3]
    · rw [heff_str]; exact validRelFilePath_pair hdir_comp hk_comp
    · rw [hnorm, he_init]
      refine hf_ndir _ (fun d hd he => hfq.2.1 d hd he) ?_
      rw [hdirs, hnfq_base _ hfq]; simp
    · rw [heff_str]
      exact ancestorWalkErrno_pair { entries := (initFsState i).entries } hdir_comp hk_comp hdir_entry

theorem revLookup_eq_none_of_forall {l : List (String × List (BitVec 8))} {q : FsPath}
    (h : ∀ f ∈ l, normalizePath f.1 ≠ q) : revLookup l q = none := by
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩
    simp only [revLookup, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h (p, bs) (List.mem_cons_self ..), ↓reduceIte]

theorem revLookup_sec_root {l : List (String × List (BitVec 8))} {sec r : String}
    (hl : ∀ f ∈ l, ∃ s, normalizePath f.1 = [sec, s]) : revLookup l [r] = none :=
  revLookup_eq_none_of_forall fun f hf => by obtain ⟨s, hs⟩ := hl f hf; simp [hs]

theorem revLookup_sec_ne {l : List (String × List (BitVec 8))} {sec1 : String}
    (sec2 : String) {sub : String}
    (hl : ∀ f ∈ l, ∃ s, normalizePath f.1 = [sec1, s]) (hne : sec1 ≠ sec2) :
    revLookup l [sec2, sub] = none :=
  revLookup_eq_none_of_forall fun f hf => by
    obtain ⟨s, hs⟩ := hl f hf; rw [hs]; intro he; injection he with h1 _; exact hne h1

private theorem mem_fst_of_lookup_some {α : Type} :
    ∀ {xs : List (BitVec 32 × α)} {id : BitVec 32} {v : α},
      List.lookup id xs = some v → id ∈ xs.map (·.1)
  | [], _, _, h => by cases h
  | (i, x) :: rest, id, v, h => by
    simp only [List.lookup_cons] at h
    by_cases hij : id = i
    · subst hij; exact List.mem_cons_self ..
    · rw [beq_false_of_ne hij] at h
      exact List.mem_cons_of_mem _ (mem_fst_of_lookup_some h)

theorem revLookup_map_nodup {α : Type} (fn : BitVec 32 → String)
    (val : BitVec 32 → α → List (BitVec 8))
    (hfn_inj : ∀ i j, normalizePath (fn i) = normalizePath (fn j) → i = j) :
    ∀ (xs : List (BitVec 32 × α)) (id : BitVec 32),
      (xs.map (·.1)).Nodup →
      revLookup (xs.map fun (i, x) => (fn i, val i x)) (normalizePath (fn id)) =
        (List.lookup id xs).map (val id)
  | [], _ => fun _ => rfl
  | (i, x) :: rest, id => fun hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, revLookup, revLookup_map_nodup fn val hfn_inj rest id hnd.2,
      List.lookup_cons]
    by_cases hij : id = i
    · subst hij
      have hnone : List.lookup id rest = none := by
        cases hlk : List.lookup id rest with
        | none => rfl
        | some v => exact absurd (mem_fst_of_lookup_some hlk) hnd.1
      simp [hnone]
    · rw [beq_false_of_ne hij]
      have hne_norm : normalizePath (fn i) ≠ normalizePath (fn id) :=
        fun he => hij (hfn_inj id i he.symm)
      cases List.lookup id rest <;> simp [hne_norm]

theorem revLookup_klr_nodup (id : BitVec 32) :
    ∀ (xs : List (BitVec 32 × CryptoVerification.SignalSession.PqKyberKey ×
        List (BitVec 32 × List.Vector (BitVec 8) 32))),
      (xs.map (·.1)).Nodup →
      revLookup ((xs.map fun (i, k, seen) =>
        [(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
         (baseKeysFile i, baseKeysBytes seen)]).flatten)
        ["last-resort-kyber-pre-keys", toString id.toNat] =
        (List.lookup id xs).map (fun (k, _) => kyberRecordBytes id k) ∧
      revLookup ((xs.map fun (i, k, seen) =>
        [(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
         (baseKeysFile i, baseKeysBytes seen)]).flatten)
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] =
        (List.lookup id xs).map (fun (_, seen) => baseKeysBytes seen)
  | [], _ => ⟨rfl, rfl⟩
  | (i, k, seen) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ih1, ih2⟩ := revLookup_klr_nodup id rest hnd.2
    have hpi := normalizePath_encodeDir_paths .A i
    have hlr_i := hpi.2.2.2.2.2.2.2.2.2.1
    have hbk_i := hpi.2.2.2.2.2.2.2.2.2.2
    have hne_c1 : toString i.toNat ++ ".base-keys" ≠ toString id.toNat :=
      (toString_u32_ne_baseKeys id i).symm
    have hne_c2 : toString i.toNat ≠ toString id.toNat ++ ".base-keys" :=
      toString_u32_ne_baseKeys i id
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
      revLookup, ih1, ih2, List.lookup_cons, hlr_i, hbk_i,
      List.cons.injEq, eq_self, true_and, and_true, hne_c1, hne_c2, ↓reduceIte]
    by_cases hij : id = i
    · subst hij
      have hnone : List.lookup id rest = none := by
        cases hlk : List.lookup id rest with
        | none => rfl
        | some v => exact absurd (mem_fst_of_lookup_some hlk) hnd.1
      simp [hnone]
    · rw [beq_false_of_ne hij]
      have hne1 : toString i.toNat ≠ toString id.toNat :=
        fun he => hij (u32_toString_inj he.symm)
      have hne2 : toString i.toNat ++ ".base-keys" ≠ toString id.toNat ++ ".base-keys" :=
        fun he => hij (baseKeys_u32_inj he.symm)
      cases List.lookup id rest with
      | none =>
        dsimp only [Option.map]; simp only [hne1, hne2, ↓reduceIte]; exact ⟨trivial, trivial⟩
      | some v =>
        dsimp only [Option.map]
        exact ⟨rfl, rfl⟩

theorem baseKeysBytes_length (seen : List (BitVec 32 × List.Vector (BitVec 8) 32)) :
    (baseKeysBytes seen).length = 37 * seen.length := by
  unfold baseKeysBytes; induction seen with
  | nil => rfl
  | cons sb rest ih =>
    rcases sb with ⟨s, b⟩
    have hl : (le32 s).length + (djbKey b).length = 37 := by simp [le32, djbKey]
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
    omega

/-! ## 4. Address-Parametric `*For` & `ValidCliAddress` Generalizations -/

theorem validCliAddress_of_pair {aA aB : Address} (hpair : ValidAddressPair aA aB) (P : Party) :
    ValidCliAddress (addrOfParty aA aB P) := by
  cases P
  · exact hpair.1
  · exact hpair.2.1

theorem validComp_validCliName_mb {a : Address} (h : ValidCliAddress a) : ValidComp a.name :=
  validComp_validCliName h

theorem validComp_validCliAddressText_mb {a : Address} (h : ValidCliAddress a) : ValidComp a.text :=
  validComp_validCliAddressText h

theorem addressTextBytes_validCliAddress {a : Address} (h : ValidCliAddress a) :
    addressTextBytes (bytesOfString a.name) (BitVec.ofNat 8 a.device) = bytesOfString a.text := by
  unfold addressTextBytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.2.2; omega),
    validCliAddress_text_bytes_split, ← cStringOfBytes_decimalBytes a.device,
    bytesOfString_cStringOfBytes]

theorem serviceIdParse_validCliName {a : Address} (h : ValidCliAddress a) :
    (serviceIdParse uuidTryParse (bytesOfString a.name)).isSome = true :=
  serviceIdParse_isAciUuid_isSome h.1

private theorem parseDecimalU8Digits_eq_acc : ∀ (acc : Nat) (bs : List (BitVec 8)),
    parseDecimalU8Digits acc bs = parseDecimalU8Acc acc bs
  | _, [] => rfl
  | acc, b :: rest => by
    unfold parseDecimalU8Digits parseDecimalU8Acc
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact parseDecimalU8Digits_eq_acc _ rest

private theorem parseDeviceIdBytes_of_cons {b0 : BitVec 8} {rest : List (BitVec 8)}
    (hnp : b0 ≠ 0x2b#8) (hnm : b0 ≠ 0x2d#8) {v : Nat}
    (hacc : parseDecimalU8Acc 0 (b0 :: rest) = some v) (hlo : 1 ≤ v) (hhi : v ≤ 127) :
    parseDeviceIdBytes (b0 :: rest) = some (BitVec.ofNat 8 v) := by
  have hd : parseDecimalU8Digits 0 (b0 :: rest) = some v :=
    (parseDecimalU8Digits_eq_acc 0 (b0 :: rest)).trans hacc
  cases rest with
  | nil =>
    unfold parseDeviceIdBytes
    split
    · contradiction
    · rename_i h1; exact absurd (List.cons.inj h1).1 hnp
    · rename_i h2; exact absurd (List.cons.inj h2).1 hnm
    · rename_i b0' rest' _ _ h3
      obtain ⟨rfl, rfl⟩ := List.cons.inj h3
      simp only [hnp, ↓reduceIte, hd, hlo, hhi, and_self]
  | cons b1 rest' =>
    unfold parseDeviceIdBytes
    simp only [hnp, ↓reduceIte, hd, hlo, hhi, and_self]

theorem parseCliAddress_validCliAddress {a : Address} (h : ValidCliAddress a) :
    parseCliAddress uuidTryParse (bytesOfString a.text) =
      some (bytesOfString a.name, BitVec.ofNat 8 a.device) := by
  unfold parseCliAddress
  rw [findLastByte_validCliAddress h]
  dsimp only
  rw [bytesOfString_validCliAddress_take_36 h, serviceIdParse_isAciUuid h.1]
  dsimp only
  rw [bytesOfString_validCliAddress_drop_37 h]
  obtain ⟨hacc, b0, rest, hcons, hnp, hnm⟩ := parseDecimalU8Acc_toString_device h.2.1 h.2.2
  rw [hcons] at hacc ⊢
  rw [parseDeviceIdBytes_of_cons hnp hnm hacc h.2.1 h.2.2]

theorem isSameAccountBool_validPair {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (P : Party) (ikA ikB : IdentityKey) :
    isSameAccountBool ikA (bytesOfString (addrOfParty aA aB P).name)
      ikB (bytesOfString (addrOfParty aA aB P.other).name) = false := by
  unfold isSameAccountBool
  have hP := (validCliAddress_of_pair hpair P).1
  have hO := (validCliAddress_of_pair hpair P.other).1
  have hne : (addrOfParty aA aB P).name ≠ (addrOfParty aA aB P.other).name := by
    cases P
    · exact hpair.2.2
    · exact Ne.symm hpair.2.2
  cases hsA : serviceIdParse uuidTryParse (bytesOfString (addrOfParty aA aB P).name) with
  | none => simp
  | some sidA =>
    cases hsB : serviceIdParse uuidTryParse (bytesOfString (addrOfParty aA aB P.other).name) with
    | none => simp
    | some sidB =>
      have hne_sid : (sidA == sidB) = false := by
        apply beq_false_of_ne
        intro heq; subst heq
        exact hne (serviceIdParse_isAciUuid_inj hP hO (hsA.trans hsB.symm))
      simp [hne_sid]

theorem validStoreKey_validCliName {a : Address} (h : ValidCliAddress a) :
    ValidStoreKey (bytesOfString a.name) := by
  have hlen : (bytesOfString a.name).length = 36 := by
    simp [bytesOfString, isAciUuid_length h.1]
  refine ⟨by omega, by omega, bytesOfString_validCliName_no_nul h, ?_⟩
  rw [cStringOfBytes_validCliName h]
  exact validComp_validCliName_mb h

theorem validStoreKey_validCliAddr {a : Address} (h : ValidCliAddress a) :
    ValidStoreKey (addressTextBytes (bytesOfString a.name) (BitVec.ofNat 8 a.device)) := by
  rw [addressTextBytes_validCliAddress h]
  obtain ⟨hlo, hhi⟩ := validCliAddress_text_length h
  have hlen : (bytesOfString a.text).length = a.text.length := by
    rw [bytesOfString, List.length_map, String.length_toList]
  refine ⟨by omega, by omega, bytesOfString_validCliAddress_no_nul h, ?_⟩
  rw [cStringOfBytes_validCliAddress h]
  exact validComp_validCliAddressText_mb h

private theorem store_file_prefixes_addr (a : Address) (id : BitVec 32) :
    identityFile a.name = "identities" ++ "/" ++ a.name ∧
    sessionFile a = "sessions" ++ "/" ++ a.text ∧
    signedPreKeyFile id = "signed-pre-keys" ++ "/" ++ toString id.toNat ∧
    oneTimePreKeyFile id = "one-time-pre-keys" ++ "/" ++ toString id.toNat ∧
    oneTimeKyberPreKeyFile id = "one-time-kyber-pre-keys" ++ "/" ++ toString id.toNat ∧
    lastResortKyberPreKeyFile id = "last-resort-kyber-pre-keys" ++ "/" ++ toString id.toNat ∧
    baseKeysFile id = "last-resort-kyber-pre-keys" ++ "/" ++ (toString id.toNat ++ ".base-keys") := by
  have h1 : ("identities/" : String) = "identities" ++ "/" := by decide
  have h2 : ("sessions/" : String) = "sessions" ++ "/" := by decide
  have h3 : ("signed-pre-keys/" : String) = "signed-pre-keys" ++ "/" := by decide
  have h4 : ("one-time-pre-keys/" : String) = "one-time-pre-keys" ++ "/" := by decide
  have h5 : ("one-time-kyber-pre-keys/" : String) = "one-time-kyber-pre-keys" ++ "/" := by decide
  have h6 : ("last-resort-kyber-pre-keys/" : String) = "last-resort-kyber-pre-keys" ++ "/" := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold identityFile; rw [h1]
  · unfold sessionFile; rw [h2]
  · unfold signedPreKeyFile; rw [h3]
  · unfold oneTimePreKeyFile; rw [h4]
  · unfold oneTimeKyberPreKeyFile; rw [h5]
  · unfold lastResortKyberPreKeyFile; rw [h6]
  · unfold baseKeysFile; rw [String.append_assoc, h6]

theorem normalizePath_encodeDirFor_paths {a : Address} (h : ValidCliAddress a) (id : BitVec 32) :
    normalizePath addressFile = ["address"] ∧
    normalizePath identityKeyPairFile = ["identity-key-pair"] ∧
    normalizePath registrationIdFile = ["registration-id"] ∧
    normalizePath coinsFile = ["coins"] ∧
    normalizePath (identityFile a.name) = ["identities", a.name] ∧
    normalizePath (sessionFile a) = ["sessions", a.text] ∧
    normalizePath (signedPreKeyFile id) = ["signed-pre-keys", toString id.toNat] ∧
    normalizePath (oneTimePreKeyFile id) = ["one-time-pre-keys", toString id.toNat] ∧
    normalizePath (oneTimeKyberPreKeyFile id) = ["one-time-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (lastResortKyberPreKeyFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (baseKeysFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  obtain ⟨va, vi, vr, vc⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := store_file_prefixes_addr a id
  exact ⟨normalizePath_single va, normalizePath_single vi, normalizePath_single vr,
    normalizePath_single vc,
    p1 ▸ normalizePath_pair vd_id (validComp_validCliName_mb h),
    p2 ▸ normalizePath_pair vd_se (validComp_validCliAddressText_mb h),
    p3 ▸ normalizePath_pair vd_sp (validComp_toString_u32 id),
    p4 ▸ normalizePath_pair vd_op (validComp_toString_u32 id),
    p5 ▸ normalizePath_pair vd_ko (validComp_toString_u32 id),
    p6 ▸ normalizePath_pair vd_kl (validComp_toString_u32 id),
    p7 ▸ normalizePath_pair vd_kl (validComp_baseKeys_u32 id)⟩

theorem flatTwoTierFiles_encodeDirFor (W : PEParams) {aA aB : Address}
    (hpair : ValidAddressPair aA aB) (st : PqParty) :
    FlatTwoTierFiles (encodeDirFor W aA aB st) := by
  intro f hf
  have hpeer := validCliAddress_of_pair hpair st.party.other
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  unfold encodeDirFor at hf; simp only [List.mem_append] at hf
  rcases hf with ((((((hf_hdr | hf_peer) | hf_sess) | hf_sig) | hf_ot) | hf_kot) | hf_klr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_hdr
    rcases hf_hdr with rfl | rfl | rfl
    · exact Or.inl ⟨"address", by decide, hp0.1⟩
    · exact Or.inl ⟨"identity-key-pair", by decide, hp0.2.1⟩
    · exact Or.inl ⟨"registration-id", by decide, hp0.2.2.1⟩
  · cases hp : st.peerId with
    | none => simp [hp] at hf_peer
    | some k =>
      simp only [hp, List.mem_singleton] at hf_peer; subst hf_peer
      exact Or.inr ⟨"identities", by decide, _, hp0.2.2.2.2.1⟩
  · cases hs : st.session with
    | none => simp [hs] at hf_sess
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, List.mem_singleton] at hf_sess; subst hf_sess
      exact Or.inr ⟨"sessions", by decide, _, hp0.2.2.2.2.2.1⟩
  · rw [List.mem_map] at hf_sig; rcases hf_sig with ⟨⟨i, _⟩, -, rfl⟩
    exact Or.inr ⟨"signed-pre-keys", by decide, _,
      (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.1⟩
  · rw [List.mem_map] at hf_ot; rcases hf_ot with ⟨⟨i, _⟩, -, rfl⟩
    exact Or.inr ⟨"one-time-pre-keys", by decide, _,
      (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.1⟩
  · rw [List.mem_map] at hf_kot; rcases hf_kot with ⟨⟨i, _⟩, -, rfl⟩
    exact Or.inr ⟨"one-time-kyber-pre-keys", by decide, _,
      (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.1⟩
  · rw [List.mem_flatten] at hf_klr; rcases hf_klr with ⟨sub, hsub, hfin⟩
    rw [List.mem_map] at hsub; rcases hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have hpi := normalizePath_encodeDirFor_paths hpeer i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
    rcases hfin with rfl | rfl
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by decide, _, hpi.2.2.2.2.2.2.2.2.2.1⟩
    · exact Or.inr ⟨"last-resort-kyber-pre-keys", by decide, _, hpi.2.2.2.2.2.2.2.2.2.2⟩

theorem flatTwoTierFiles_pqInputsFor (W : PEParams) {aA aB : Address}
    (hpair : ValidAddressPair aA aB) (st : PqParty) (cmd : Cmd)
    {extra : List (String × List (BitVec 8))} (hex : BundleFilesFlatRaw extra)
    (coins stdin : List (BitVec 8)) :
    FlatTwoTierFiles (pqInputsFor W aA aB st cmd extra coins stdin).files :=
  flatTwoTierFiles_append
    (flatTwoTierFiles_append (flatTwoTierFiles_encodeDirFor W hpair st)
      (flatTwoTierFiles_bundleFilesFlat hex))
    (flatTwoTierFiles_coins coins)

theorem loadableFiles_encodeDirFor {W : PEParams} {aA aB : Address} {st : PqParty}
    (hpair : ValidAddressPair aA aB) (hdom : PqxdhPartyInSpecDomainFor W aA aB st) :
    ∀ f ∈ encodeDirFor W aA aB st, LoadableFile f := by
  intro f hf
  have hlen : f.2.length ≤ MAX_LFS_FILESIZE := by
    have hlt := (hdom.2.1 f hf).1; unfold MAX_LFS_FILESIZE; omega
  refine ⟨?_, hlen⟩; apply loadablePath_of_validRel
  obtain ⟨va, vi, vr, _⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hpeer := validCliAddress_of_pair hpair st.party.other
  obtain ⟨p1, p2, _, _, _, _, _⟩ := store_file_prefixes_addr (addrOfParty aA aB st.party.other) 0#32
  unfold encodeDirFor at hf; simp only [List.mem_append] at hf
  rcases hf with ((((((hf_hdr | hf_peer) | hf_sess) | hf_sig) | hf_ot) | hf_kot) | hf_klr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_hdr
    rcases hf_hdr with rfl | rfl | rfl
    · exact validRelFilePath_single va
    · exact validRelFilePath_single vi
    · exact validRelFilePath_single vr
  · cases hp : st.peerId with
    | none => simp [hp] at hf_peer
    | some _ =>
      simp only [hp, List.mem_singleton] at hf_peer; subst hf_peer
      exact p1 ▸ validRelFilePath_pair vd_id (validComp_validCliName_mb hpeer)
  · cases hs : st.session with
    | none => simp [hs] at hf_sess
    | some xg =>
      rcases xg with ⟨_, _⟩; simp only [hs, List.mem_singleton] at hf_sess; subst hf_sess
      exact p2 ▸ validRelFilePath_pair vd_se (validComp_validCliAddressText_mb hpeer)
  · rw [List.mem_map] at hf_sig; rcases hf_sig with ⟨⟨i, _⟩, -, rfl⟩
    exact (store_file_prefixes_addr (addrOfParty aA aB st.party.other) i).2.2.1 ▸
      validRelFilePath_pair vd_sp (validComp_toString_u32 i)
  · rw [List.mem_map] at hf_ot; rcases hf_ot with ⟨⟨i, _⟩, -, rfl⟩
    exact (store_file_prefixes_addr (addrOfParty aA aB st.party.other) i).2.2.2.1 ▸
      validRelFilePath_pair vd_op (validComp_toString_u32 i)
  · rw [List.mem_map] at hf_kot; rcases hf_kot with ⟨⟨i, _⟩, -, rfl⟩
    exact (store_file_prefixes_addr (addrOfParty aA aB st.party.other) i).2.2.2.2.1 ▸
      validRelFilePath_pair vd_ko (validComp_toString_u32 i)
  · rw [List.mem_flatten] at hf_klr; rcases hf_klr with ⟨sub, hsub, hfin⟩
    rw [List.mem_map] at hsub; rcases hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have ps := store_file_prefixes_addr (addrOfParty aA aB st.party.other) i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
    rcases hfin with rfl | rfl
    · exact ps.2.2.2.2.2.1 ▸ validRelFilePath_pair vd_kl (validComp_toString_u32 i)
    · exact ps.2.2.2.2.2.2 ▸ validRelFilePath_pair vd_kl (validComp_baseKeys_u32 i)

/-! ### Direct `ReachablePqxdhSessionFor` Session-Cap Wrappers -/

theorem reachablePqxdhSessionWithAddrs_of_for {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    ReachablePqxdhSessionWithAddrs W (serializedAddressesFor uuidTryParse aA aB)
      (serializedAddressesFor uuidTryParse aB aA) me x g := by
  have hp : pqxdhSessionParamsWithAddrs W (serializedAddressesFor uuidTryParse aA aB)
      (serializedAddressesFor uuidTryParse aB aA) = pqxdhSessionParamsFor W aA aB := rfl
  induction hR with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact hp ▸ .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen (hp.symm ▸ hrec)

theorem reachPqFor_invCli {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    ReachPqInvCli W me x g :=
  reachPqWithAddrs_invCli (reachablePqxdhSessionWithAddrs_of_for hR)

theorem reachPqFor_topStateTight {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    TopStateTight W.C.F W.Q.K g.session.pqRatchetState :=
  reachPqWithAddrs_topStateTight (reachablePqxdhSessionWithAddrs_of_for hR)

theorem reachPqFor_pqLength_le_286196 {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    g.session.pqRatchetState.length ≤ 286196 :=
  reachPqWithAddrs_pqLength_le_286196 (reachablePqxdhSessionWithAddrs_of_for hR)

theorem reachPqFor_encodeRecordX_length_le_pq_add_923135 {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ g.session.pqRatchetState.length + 923135 :=
  reachPqWithAddrs_encodeRecordX_length_le_pq_add_923135 (reachablePqxdhSessionWithAddrs_of_for hR)

theorem reachPqFor_encodeRecordX_length_le_1209331 {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ 1209331 :=
  reachPqWithAddrs_encodeRecordX_length_le_1209331 (reachablePqxdhSessionWithAddrs_of_for hR)

theorem reachPqFor_encodeRecordX_length_lt_fileCapBytes {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length < fileCapBytes :=
  reachPqWithAddrs_encodeRecordX_length_lt_fileCapBytes (reachablePqxdhSessionWithAddrs_of_for hR)

theorem reachPqFor_encodeRecordX_length_le_fileCapBytes {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
  reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes (reachablePqxdhSessionWithAddrs_of_for hR)

theorem encodeDirFor_nonBaseKeys_length_le_fileCapBytes {W : PEParams} {aA aB : Address}
    {st : PqParty} (hpair : ValidAddressPair aA aB)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionFor W aA aB st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDirFor W aA aB st, (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes := by
  have hme := validCliAddress_of_pair hpair st.party
  have ht : (textBytes (addrOfParty aA aB st.party).text).length ≤ fileCapBytes := by
    rw [textBytes_validCliAddress hme, bytesOfString, List.length_map, String.length_toList]
    have hhi := (validCliAddress_text_length hme).2
    unfold fileCapBytes; omega
  have heq : encodeDirFor W aA aB st =
      encodeDirWithAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st := rfl
  rw [heq]
  exact encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen W
    (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) ht
    (serializedAddressesFor uuidTryParse aA aB) (serializedAddressesFor uuidTryParse aB aA) st
    (fun x g hs =>
      let ⟨g₀, hR₀, hs₀⟩ := hsess x g hs
      ⟨g₀, reachablePqxdhSessionWithAddrs_of_for hR₀, hs₀⟩)

end LibsignalBinary.Proofs.Cli.MainBridge2
