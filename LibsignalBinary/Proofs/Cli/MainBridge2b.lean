/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap

/-!
# CLI `DirValidRead`, `dirGetOpt`, & `SpkFileBounded` Bridge (`Cli.MainBridge2b`)

Proves `DirValidRead`, `dirGetOpt`, and `SpkFileBounded` (`spkDecodeSteps ≤ 5 ≤ 8`) bridge lemmas
on `cliProcessInputs (pqInputs W st ...)` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge2b

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open Carbon (cStringOfBytes)
open CryptoGames (Party)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey encodeKey encodeVarint encodeBytesField encodeUint32Field
  encodeVarint_ne_nil decodeKey_encodeKey mergeBytes_encode mergeUint32_encode
)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Uint32Field encodeProto3Fixed64Field
  le64 le64Bytes mergeFixed64
)
open CryptoVerification.E2E (
  PEParams djbKey kyberKey keyPairOf partyAddressName encodeRecordUnderExtras
)
open CryptoVerification.SignalSession (
  Address Cmd PqParty PqxdhPartyInSpecDomain
  partyDirs bundleDir fileCapBytes cliProcessInputs
  addressFile identityKeyPairFile registrationIdFile coinsFile
  identityFile sessionFile signedPreKeyFile oneTimePreKeyFile
  oneTimeKyberPreKeyFile lastResortKyberPreKeyFile baseKeysFile
  partyAddress textBytes le32 signedRecordBytes oneTimeRecordBytes kyberRecordBytes baseKeysBytes
  encodeDir pqInputs filesFold dirsFold
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (
  idKeyPair_encode_length_le_fileCapBytes le32_length_le_fileCapBytes
  identityKey_serialize_length_le_fileCapBytes signedRecordBytes_length_le_fileCapBytes
  kyberRecordBytes_length_le_fileCapBytes oneTimeRecordBytes_length_le_fileCapBytes
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress ValidAddressPair addrOfParty encodeDirFor pqInputsFor PqxdhPartyInSpecDomainFor
  textBytes_validCliAddress validCliAddress_text_length
  cStringOfBytes_validCliName cStringOfBytes_validCliAddress
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirLookup dirEffectivePath DirValidRead dirGetOpt
  spkDecodeSteps SpkFileBounded
  regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  file_cap_eq cStringOfBytes_pathBytes cStringOfBytes_decimalBytes cStringOfBytes_static
  normalizePath_single normalizePath_pair
  validComp_toString_u32 validComp_baseKeys_u32 validComp_storeDirs
  FlatTwoTierFiles revLookup revLookup_append IsFileQueryPath
  filesFold_entries_of_flat dirsFold_partyDirs_entries
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  u32_toString_inj partyAddress_A_text partyAddress_B_text
  validComp_partyAddressName validComp_partyAddressText validComp_rootFiles
  textBytes_partyAddress addressTextBytes_party cStringOfBytes_partyName cStringOfBytes_partyAddr
  validStoreKey_partyName validStoreKey_partyAddr
  validStoreKey_decimal_u32 validStoreKey_baseKeys_u32
  normalizePath_encodeDir_paths flatTwoTierFiles_pqInputs
  dirValidRead_root_of_flat dirValidRead_sec_of_flat
  revLookup_eq_none_of_forall revLookup_sec_root revLookup_sec_ne
  revLookup_map_nodup revLookup_klr_nodup baseKeysBytes_length
  validCliAddress_of_pair validComp_validCliName_mb validComp_validCliAddressText_mb
  addressTextBytes_validCliAddress validStoreKey_validCliName validStoreKey_validCliAddr
  normalizePath_encodeDirFor_paths flatTwoTierFiles_pqInputsFor
)

/-! ## 1. `DirValidRead` & Master `dirGetOpt` Lookup Equations on `pqInputs W st` -/

theorem dirGetOpt_eq_or (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8)) (ch : DirChanges) (nameBytes : List (BitVec 8)) :
    dirGetOpt entries dirBytes ch nameBytes =
      match dirLookup ch nameBytes with
      | some v => some v
      | none => dirGetOpt entries dirBytes [] nameBytes := by
  unfold dirGetOpt; cases dirLookup ch nameBytes <;> rfl

theorem dirValidRead_pqInputs {W : PEParams} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputs W st cmd extra coins stdin)
    (∀ ch : DirChanges,
      (∀ v, dirLookup ch addressFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch addressFileBytes) ∧
    (∀ ch : DirChanges,
      (∀ v, dirLookup ch idKeyPairFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch idKeyPairFileBytes) ∧
    (∀ ch : DirChanges,
      (∀ v, dirLookup ch regIdFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch regIdFileBytes) ∧
    (∀ (P : Party) (ch : DirChanges),
      (∀ v, dirLookup ch (bytesOfString (partyAddressName P)) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries identitiesDirBytes ch
        (bytesOfString (partyAddressName P))) ∧
    (∀ (P : Party) (ch : DirChanges),
      (∀ v, dirLookup ch (addressTextBytes (bytesOfString (partyAddressName P)) 1#8) = some v →
        v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries sessionsDirBytes ch
        (addressTextBytes (bytesOfString (partyAddressName P)) 1#8)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries signedPreKeysDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries oneTimePreKeysDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries oneTimeKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some v →
        v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries lastResortKyberDirBytes ch
        (decimalBytes id.toNat ++ baseKeysSuffixBytes)) := by
  dsimp only
  have hflat := flatTwoTierFiles_pqInputs W st cmd hextra_f coins stdin
  obtain ⟨vr_a, vr_i, vr_r, _⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide)
      hs.1 vr_a (by decide) ch hch
  · exact fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide)
      hs.2.1 vr_i (by decide) ch hch
  · exact fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide)
      hs.2.2.1 vr_r (by decide) ch hch
  · exact fun P ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.1 vd_id (by decide) (validStoreKey_partyName P) ch hch
  · exact fun P ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.1 vd_se (by decide) (validStoreKey_partyAddr P) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.1 vd_sp (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.1 vd_op (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.2.1 vd_ko (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.2.2.1 vd_kl (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.2.2.1 vd_kl (by decide) (validStoreKey_baseKeys_u32 id) ch hch

private theorem dirGetOpt_eval_at {i : ProcessInputs} {extraDirs : List String}
    (hdirs : i.dirs = partyDirs ++ extraDirs) (hextra_d : ∀ d ∈ extraDirs, d = bundleDir)
    (hflat : FlatTwoTierFiles i.files) {dirBytes nameBytes : List (BitVec 8)} {q : FsPath}
    (hq : normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = q)
    (hfq : IsFileQueryPath q) :
    dirGetOpt (initFsState i).entries dirBytes [] nameBytes =
      match revLookup i.files q with
      | none => some []
      | some bs => if bs.length ≤ fileCapBytes then some bs else none := by
  unfold dirGetOpt dirLookup
  obtain ⟨_, _, hnfq_base⟩ := dirsFold_partyDirs_entries extraDirs hextra_d
  obtain ⟨_, hfq_ent, _, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
  rw [hq, he_init, hfq_ent q hfq, hdirs, hnfq_base q hfq, file_cap_eq]
  cases revLookup i.files q <;> rfl

theorem dirGetOpt_pqInputs {W : PEParams} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hdom : PqxdhPartyInSpecDomain W st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputs W st cmd extra coins stdin)
    dirGetOpt (initFsState pi).entries [] [] addressFileBytes =
      some (bytesOfString (partyAddress st.party).text) ∧
    dirGetOpt (initFsState pi).entries [] [] idKeyPairFileBytes =
      some (IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ∧
    dirGetOpt (initFsState pi).entries [] [] regIdFileBytes =
      some (le32 st.me.regId) ∧
    dirGetOpt (initFsState pi).entries identitiesDirBytes []
        (bytesOfString (partyAddressName st.party.other)) =
      some (match st.peerId with | some k => k.serialize | none => []) ∧
    dirGetOpt (initFsState pi).entries sessionsDirBytes []
        (addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8) =
      some (match st.session with
        | some (x, g) => encodeRecordUnderExtras (fun _ => x) g
        | none => []) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries signedPreKeysDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.signed with
          | some k => signedRecordBytes W.C id k
          | none => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries oneTimePreKeysDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.oneTime with
          | some (some sk) => oneTimeRecordBytes W.C id sk
          | _ => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries oneTimeKyberDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.kyberOneTime with
          | some (some k) => kyberRecordBytes id k
          | _ => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries lastResortKyberDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.kyberLastResort with
          | some (k, _) => kyberRecordBytes id k
          | none => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries lastResortKyberDirBytes []
          (decimalBytes id.toNat ++ baseKeysSuffixBytes) =
        match List.lookup id st.kyberLastResort with
        | none => some []
        | some (_, seen) =>
          if 37 * seen.length ≤ fileCapBytes then some (baseKeysBytes seen) else none) := by
  dsimp only
  set pi := cliProcessInputs (pqInputs W st cmd extra coins stdin)
  have hflat : FlatTwoTierFiles pi.files := flatTwoTierFiles_pqInputs W st cmd hextra_f coins stdin
  obtain ⟨vr_a, vr_i, vr_r, _⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  have hp0 := normalizePath_encodeDir_paths st.party.other 0#32
  let lHdr : List (String × List (BitVec 8)) :=
    [(addressFile, textBytes (partyAddress st.party).text),
     (identityKeyPairFile, IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
     (registrationIdFile, le32 st.me.regId)]
  let lPeer : List (String × List (BitVec 8)) :=
    match st.peerId with
    | some k => [(identityFile (partyAddressName st.party.other), k.serialize)]
    | none => []
  let lSess : List (String × List (BitVec 8)) :=
    match st.session with
    | some (x, g) => [(sessionFile (partyAddress st.party.other), encodeRecordUnderExtras (fun _ => x) g)]
    | none => []
  let lSig := st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k))
  let lOt := st.oneTime.map (fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => []))
  let lKot := st.kyberOneTime.map (fun (i, k) =>
    (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => []))
  let lKlr := (st.kyberLastResort.map fun (i, k, seen) =>
    [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
  let lCoins : List (String × List (BitVec 8)) := [(coinsFile, coins)]
  have hfiles_eq : pi.files =
      (((((((lHdr ++ lPeer) ++ lSess) ++ lSig) ++ lOt) ++ lKot) ++ lKlr) ++ extra) ++ lCoins := rfl
  have hs_peer : ∀ f ∈ lPeer, ∃ s, normalizePath f.1 = ["identities", s] := by
    intro f hf; dsimp only [lPeer] at hf
    cases hp : st.peerId <;> simp [hp] at hf
    subst hf; exact ⟨_, hp0.2.2.2.2.1⟩
  have hs_sess : ∀ f ∈ lSess, ∃ s, normalizePath f.1 = ["sessions", s] := by
    intro f hf; dsimp only [lSess] at hf
    cases hse : st.session with
    | none => simp [hse] at hf
    | some xg =>
      rcases xg with ⟨x, g⟩; simp [hse] at hf; subst hf; exact ⟨_, hp0.2.2.2.2.2.1⟩
  have hs_sig : ∀ f ∈ lSig, ∃ s, normalizePath f.1 = ["signed-pre-keys", s] := by
    intro f hf; dsimp only [lSig] at hf; rw [List.mem_map] at hf
    rcases hf with ⟨⟨i, _⟩, -, rfl⟩
    exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.1⟩
  have hs_ot : ∀ f ∈ lOt, ∃ s, normalizePath f.1 = ["one-time-pre-keys", s] := by
    intro f hf; dsimp only [lOt] at hf; rw [List.mem_map] at hf
    rcases hf with ⟨⟨i, _⟩, -, rfl⟩
    exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.1⟩
  have hs_kot : ∀ f ∈ lKot, ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s] := by
    intro f hf; dsimp only [lKot] at hf; rw [List.mem_map] at hf
    rcases hf with ⟨⟨i, _⟩, -, rfl⟩
    exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.2.1⟩
  have hs_klr : ∀ f ∈ lKlr, ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s] := by
    intro f hf; dsimp only [lKlr] at hf; rw [List.mem_flatten] at hf
    rcases hf with ⟨sub, hsub, hfin⟩; rw [List.mem_map] at hsub
    rcases hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have hpi := normalizePath_encodeDir_paths .A i
    rcases List.mem_cons.mp hfin with rfl | hfin2
    · exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.1⟩
    · rw [List.mem_singleton] at hfin2; subst hfin2; exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.2⟩
  have hs_ext : ∀ f ∈ extra, ∃ s, normalizePath f.1 = ["bundle", s] :=
    fun f hf => (hextra_f f hf).1
  have hr_hdr_sec : ∀ sec sub, revLookup lHdr [sec, sub] = none := fun sec sub =>
    revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lHdr] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [hp0.1]; simp
      · rw [hp0.2.1]; simp
      · rw [hp0.2.2.1]; simp
  have hr_coins_sec : ∀ sec sub, revLookup lCoins [sec, sub] = none := fun sec sub =>
    revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lCoins] at hf; rw [List.mem_singleton] at hf; subst hf; rw [hp0.2.2.2.1]; simp
  have hr_root_tail : ∀ r : String, r ≠ "coins" →
      revLookup pi.files [r] = revLookup lHdr [r] := fun r hrc => by
    rw [hfiles_eq]
    have hc : revLookup lCoins [r] = none := revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lCoins] at hf; rw [List.mem_singleton] at hf; subst hf
      rw [hp0.2.2.2.1]; simp [Ne.symm hrc]
    simp only [revLookup_append, hc, revLookup_sec_root hs_ext, revLookup_sec_root hs_klr,
      revLookup_sec_root hs_kot, revLookup_sec_root hs_ot, revLookup_sec_root hs_sig,
      revLookup_sec_root hs_sess, revLookup_sec_root hs_peer, Option.none_or]
  have hfq_root : ∀ r ∈ ["address", "identity-key-pair", "registration-id"],
      IsFileQueryPath [r] := fun r hr => by
    refine ⟨by simp, fun d hd he => ?_, fun _ he => by simp at he⟩
    rw [List.singleton_inj] at he; subst he; revert r hr hd; decide
  have hfq_sec : ∀ sec ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
      "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"], ∀ sub,
      IsFileQueryPath [sec, sub] := fun sec hsec sub => by
    refine ⟨by simp, fun d _ he => by simp at he, fun _ he => ?_⟩
    injection he with h1 _; subst h1; revert hsec; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dirGetOpt_eval_at (q := ["address"]) rfl hextra_d hflat
      (by show normalizePath (cStringOfBytes addressFileBytes) = _; rw [hs.1]; exact normalizePath_single vr_a)
      (hfq_root "address" (by decide)), hr_root_tail "address" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.1, hp0.2.1, hp0.2.2.1, List.cons.injEq, eq_self, and_true,
      show "registration-id" ≠ "address" by decide,
      show "identity-key-pair" ≠ "address" by decide, ↓reduceIte, textBytes_partyAddress]
    have hlen : (bytesOfString (partyAddress st.party).text).length ≤ fileCapBytes := by
      cases st.party
      · rw [partyAddress_A_text]; decide
      · rw [partyAddress_B_text]; decide
    simp [hlen]
  · rw [dirGetOpt_eval_at (q := ["identity-key-pair"]) rfl hextra_d hflat
      (by show normalizePath (cStringOfBytes idKeyPairFileBytes) = _; rw [hs.2.1]; exact normalizePath_single vr_i)
      (hfq_root "identity-key-pair" (by decide)), hr_root_tail "identity-key-pair" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.2.1, hp0.2.2.1, List.cons.injEq, eq_self, and_true,
      show "registration-id" ≠ "identity-key-pair" by decide, ↓reduceIte,
      idKeyPair_encode_length_le_fileCapBytes]
  · rw [dirGetOpt_eval_at (q := ["registration-id"]) rfl hextra_d hflat
      (by show normalizePath (cStringOfBytes regIdFileBytes) = _; rw [hs.2.2.1]; exact normalizePath_single vr_r)
      (hfq_root "registration-id" (by decide)), hr_root_tail "registration-id" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.2.2.1, ↓reduceIte, le32_length_le_fileCapBytes]
  · have hq : normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes
        (bytesOfString (partyAddressName st.party.other)))) =
        ["identities", partyAddressName st.party.other] := by
      show normalizePath (cStringOfBytes (pathBytes identitiesDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.1, cStringOfBytes_partyName]
      exact normalizePath_pair vd_id (validComp_partyAddressName st.party.other)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "identities" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "identities" hs_ext (by decide),
      revLookup_sec_ne "identities" hs_klr (by decide),
      revLookup_sec_ne "identities" hs_kot (by decide),
      revLookup_sec_ne "identities" hs_ot (by decide),
      revLookup_sec_ne "identities" hs_sig (by decide),
      revLookup_sec_ne "identities" hs_sess (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    dsimp only [lPeer]
    cases hp : st.peerId with
    | none => rfl
    | some k =>
      simp only [revLookup, hp0.2.2.2.2.1, ↓reduceIte, identityKey_serialize_length_le_fileCapBytes]
  · have hq : normalizePath (cStringOfBytes (dirEffectivePath sessionsDirBytes
        (addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8))) =
        ["sessions", (partyAddress st.party.other).text] := by
      show normalizePath (cStringOfBytes (pathBytes sessionsDirBytes _)) = _
      rw [addressTextBytes_party, cStringOfBytes_pathBytes, hs.2.2.2.2.2.1, cStringOfBytes_partyAddr]
      exact normalizePath_pair vd_se (validComp_partyAddressText st.party.other)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "sessions" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "sessions" hs_ext (by decide),
      revLookup_sec_ne "sessions" hs_klr (by decide),
      revLookup_sec_ne "sessions" hs_kot (by decide),
      revLookup_sec_ne "sessions" hs_ot (by decide),
      revLookup_sec_ne "sessions" hs_sig (by decide),
      revLookup_sec_ne "sessions" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    dsimp only [lSess]
    cases hse : st.session with
    | none => rfl
    | some xg =>
      rcases xg with ⟨x, g⟩
      have hmem : (sessionFile (partyAddress st.party.other), encodeRecordUnderExtras (fun _ => x) g) ∈
          encodeDir W st := by
        unfold encodeDir; simp only [hse, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_singleton.mpr rfl)))))
      have hcap : (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
        (hdom.2.1 _ hmem).2 fun i he => by
          have hn := congrArg normalizePath he
          rw [hp0.2.2.2.2.2.1, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.2.2.2] at hn
          injection hn with h1 _; revert h1; decide
      simp only [revLookup, hp0.2.2.2.2.2.1, ↓reduceIte, hcap]
  · intro id
    have hpi := normalizePath_encodeDir_paths .A id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath signedPreKeysDirBytes
        (decimalBytes id.toNat))) = ["signed-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes signedPreKeysDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_sp (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "signed-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "signed-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup signedPreKeyFile (signedRecordBytes W.C)
      (fun a b he => by
        rw [(normalizePath_encodeDir_paths .A a).2.2.2.2.2.2.1,
            (normalizePath_encodeDir_paths .A b).2.2.2.2.2.2.1] at he
        injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.signed id hdom.2.2.1
    rw [← hpi.2.2.2.2.2.2.1, hmap]
    cases List.lookup id st.signed with
    | none => rfl
    | some k => simp only [Option.map, signedRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hpi := normalizePath_encodeDir_paths .A id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath oneTimePreKeysDirBytes
        (decimalBytes id.toNat))) = ["one-time-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes oneTimePreKeysDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_op (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "one-time-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "one-time-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup oneTimePreKeyFile
      (fun i (k : Option (List.Vector (BitVec 8) 32)) =>
        match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])
      (fun a b he => by
        rw [(normalizePath_encodeDir_paths .A a).2.2.2.2.2.2.2.1,
            (normalizePath_encodeDir_paths .A b).2.2.2.2.2.2.2.1] at he
        injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.oneTime id hdom.2.2.2.1
    rw [← hpi.2.2.2.2.2.2.2.1, hmap]
    rcases List.lookup id st.oneTime with _ | _ | sk
    · rfl
    · simp [fileCapBytes]
    · simp only [Option.map, oneTimeRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hpi := normalizePath_encodeDir_paths .A id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath oneTimeKyberDirBytes
        (decimalBytes id.toNat))) = ["one-time-kyber-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes oneTimeKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_ko (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "one-time-kyber-pre-keys" (by decide) _),
        hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup oneTimeKyberPreKeyFile
      (fun i (k : Option CryptoVerification.SignalSession.PqKyberKey) =>
        match k with | some k => kyberRecordBytes i k | none => [])
      (fun a b he => by
        rw [(normalizePath_encodeDir_paths .A a).2.2.2.2.2.2.2.2.1,
            (normalizePath_encodeDir_paths .A b).2.2.2.2.2.2.2.2.1] at he
        injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.kyberOneTime id hdom.2.2.2.2.1
    rw [← hpi.2.2.2.2.2.2.2.2.1, hmap]
    rcases List.lookup id st.kyberOneTime with _ | _ | k
    · rfl
    · simp [fileCapBytes]
    · simp only [Option.map, kyberRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes
        (decimalBytes id.toNat))) = ["last-resort-kyber-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes lastResortKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_kl (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq
          (hfq_sec "last-resort-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    rw [(revLookup_klr_nodup id st.kyberLastResort hdom.2.2.2.2.2).1]
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, seen⟩
    · rfl
    · simp only [Option.map, kyberRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes
        (decimalBytes id.toNat ++ baseKeysSuffixBytes))) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      show normalizePath (cStringOfBytes (pathBytes lastResortKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, MainBridge1.cStringOfBytes_append,
          hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hs.2.2.2.2.2.2.2.2.2.2.2.1]
      exact normalizePath_pair vd_kl (validComp_baseKeys_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq
          (hfq_sec "last-resort-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    rw [(revLookup_klr_nodup id st.kyberLastResort hdom.2.2.2.2.2).2]
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, seen⟩
    · rfl
    · dsimp only [Option.map]; rw [baseKeysBytes_length]

/-! ## 2. `SpkFileBounded` (`spkDecodeSteps ≤ 5 ≤ 8`) on `SignedPreKey` & `KyberPreKey` Stores -/

private def StepsLe (k : Nat) (m : SignedPreKeyRecordStructure) (bs : List (BitVec 8)) : Prop :=
  ∀ n, bs.length ≤ n → spkDecodeSteps n m bs ≤ k

private theorem stepsLe_nil (m : SignedPreKeyRecordStructure) : StepsLe 0 m [] := by
  intro n _; cases n <;> rfl

private theorem stepsLe_succ {k : Nat} {m : SignedPreKeyRecordStructure} {bs : List (BitVec 8)}
    (h : StepsLe k m bs) : StepsLe (k + 1) m bs :=
  fun n hn => Nat.le_succ_of_le (h n hn)

private theorem stepsLe_field (k t : Nat) (wt : WireType) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (m m' : SignedPreKeyRecordStructure) (body rest : List (BitVec 8))
    (hmerge : SignedPreKeyRecordStructure.mergeField m t wt (body ++ rest) = some (m', rest))
    (h : StepsLe k m' rest) :
    StepsLe (k + 1) m (encodeKey t wt ++ (body ++ rest)) := by
  intro n hn
  have hpos : 1 ≤ (encodeKey t wt).length := List.length_pos_iff.mpr (encodeVarint_ne_nil _)
  have hlen : 1 + rest.length ≤ (encodeKey t wt ++ (body ++ rest)).length := by
    simp only [List.length_append]; omega
  cases n with
  | zero => omega
  | succ fuel =>
    cases h_bs : encodeKey t wt ++ (body ++ rest) with
    | nil => rw [h_bs] at hlen; simp at hlen
    | cons b bs_tail =>
      unfold spkDecodeSteps
      rw [← h_bs, decodeKey_encodeKey t wt (body ++ rest) h1 h2]
      dsimp only; rw [hmerge]; dsimp only
      have hstep := h fuel (by omega)
      omega

private theorem mergeFixed64_encode (v : BitVec 64) (rest : List (BitVec 8)) :
    mergeFixed64 .sixtyFourBit (le64Bytes v ++ rest) = some (v, rest) := by
  unfold mergeFixed64 le64Bytes
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.cons_append, List.nil_append]
  congr 2; apply BitVec.eq_of_toNat_eq; unfold le64
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hv := v.isLt; omega

private theorem stepsLe_proto3_uint32 (k t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v : BitVec 32) (m m' : SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (hz : v = 0 → m = m')
    (hmerge : SignedPreKeyRecordStructure.mergeField m t .varint
      (encodeVarint (v.zeroExtend 64) ++ rest) = some (m', rest))
    (h : StepsLe k m' rest) :
    StepsLe (k + 1) m (encodeProto3Uint32Field t v ++ rest) := by
  unfold encodeProto3Uint32Field
  by_cases hv0 : v = 0
  · have hm := hz hv0; subst hm; simpa [hv0] using stepsLe_succ h
  · simp only [hv0, ↓reduceIte]
    simpa only [encodeUint32Field, List.append_assoc] using
      stepsLe_field k t .varint h1 h2 m m' (encodeVarint (v.zeroExtend 64)) rest hmerge h

private theorem stepsLe_proto3_bytes (k t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v : List (BitVec 8)) (m m' : SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (he : v = [] → m = m')
    (hmerge : SignedPreKeyRecordStructure.mergeField m t .lengthDelimited
      (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) = some (m', rest))
    (h : StepsLe k m' rest) :
    StepsLe (k + 1) m (encodeProto3BytesField t v ++ rest) := by
  unfold encodeProto3BytesField
  by_cases hv0 : v = []
  · have hm := he hv0; subst hm; simpa [hv0] using stepsLe_succ h
  · simp only [hv0, ↓reduceIte]
    simpa only [encodeBytesField, List.append_assoc] using
      stepsLe_field k t .lengthDelimited h1 h2 m m'
        (encodeVarint (BitVec.ofNat 64 v.length) ++ v) rest
        (by simpa only [List.append_assoc] using hmerge) h

private theorem stepsLe_proto3_fixed64 (k t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (v : BitVec 64) (m m' : SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (hz : v = 0 → m = m')
    (hmerge : SignedPreKeyRecordStructure.mergeField m t .sixtyFourBit
      (le64Bytes v ++ rest) = some (m', rest))
    (h : StepsLe k m' rest) :
    StepsLe (k + 1) m (encodeProto3Fixed64Field t v ++ rest) := by
  unfold encodeProto3Fixed64Field
  by_cases hv0 : v = 0
  · have hm := hz hv0; subst hm; simpa [hv0] using stepsLe_succ h
  · simp only [hv0, ↓reduceIte, List.append_assoc]
    exact stepsLe_field k t .sixtyFourBit h1 h2 m m' (le64Bytes v) rest hmerge h

theorem spkDecodeSteps_encode_le_five (m : SignedPreKeyRecordStructure)
    (hpub : m.publicKey.length < 2 ^ 64) (hpriv : m.privateKey.length < 2 ^ 64)
    (hsig : m.signature.length < 2 ^ 64) :
    spkDecodeSteps m.encode.length .empty m.encode ≤ 5 := by
  suffices hloop : StepsLe 5 .empty m.encode from hloop m.encode.length (le_refl _)
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.append_assoc]
  let s0 := SignedPreKeyRecordStructure.empty
  let s1 : SignedPreKeyRecordStructure := { s0 with id := m.id }
  let s2 : SignedPreKeyRecordStructure := { s1 with publicKey := m.publicKey }
  let s3 : SignedPreKeyRecordStructure := { s2 with privateKey := m.privateKey }
  let s4 : SignedPreKeyRecordStructure := { s3 with signature := m.signature }
  let s5 : SignedPreKeyRecordStructure := { s4 with timestamp := m.timestamp }
  have hs5 : s5 = m := by cases m; rfl
  rw [← List.append_nil (encodeProto3Fixed64Field 5 m.timestamp)]
  refine stepsLe_proto3_uint32 4 1 (by omega) (by omega) m.id s0 s1 _
    (fun hz => by simp [s0, s1, SignedPreKeyRecordStructure.empty, hz])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeUint32_encode]; rfl) ?_
  refine stepsLe_proto3_bytes 3 2 (by omega) (by omega) m.publicKey s1 s2 _
    (fun he => by simp [s0, s1, s2, SignedPreKeyRecordStructure.empty, he])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeBytes_encode m.publicKey _ hpub]; rfl) ?_
  refine stepsLe_proto3_bytes 2 3 (by omega) (by omega) m.privateKey s2 s3 _
    (fun he => by simp [s0, s1, s2, s3, SignedPreKeyRecordStructure.empty, he])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeBytes_encode m.privateKey _ hpriv]; rfl) ?_
  refine stepsLe_proto3_bytes 1 4 (by omega) (by omega) m.signature s3 s4 _
    (fun he => by simp [s0, s1, s2, s3, s4, SignedPreKeyRecordStructure.empty, he])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeBytes_encode m.signature _ hsig]; rfl) ?_
  refine stepsLe_proto3_fixed64 0 5 (by omega) (by omega) m.timestamp s4 s5 []
    (fun hz => by simp [s0, s1, s2, s3, s4, s5, SignedPreKeyRecordStructure.empty, hz])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeFixed64_encode]; rfl)
    (hs5 ▸ stepsLe_nil m)

theorem spkFileBounded_pqInputs {W : PEParams} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hdom : PqxdhPartyInSpecDomain W st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputs W st cmd extra coins stdin)
    (∀ id : BitVec 32,
      SpkFileBounded (initFsState pi).entries signedPreKeysDirBytes [] (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v = []) →
      SpkFileBounded (initFsState pi).entries oneTimeKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      dirLookup ch (decimalBytes id.toNat) = none →
      SpkFileBounded (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat)) := by
  dsimp only
  have hd := dirGetOpt_pqInputs (coins := coins) (stdin := stdin) hdom hextra_d hextra_f
  have hdjb_lt : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length < 2 ^ 64 := fun v => by
    unfold djbKey; rw [List.length_cons, List.Vector.toList_length]; omega
  have hkyb_lt : ∀ v : List.Vector (BitVec 8) 1568, (kyberKey v).length < 2 ^ 64 := fun v => by
    unfold kyberKey; rw [List.length_cons, List.Vector.toList_length]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro id bs hbs
    rw [hd.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
    cases List.lookup id st.signed with
    | none => dsimp only; decide
    | some k =>
      dsimp only; unfold signedRecordBytes
      exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hdjb_lt _)
        (by rw [List.Vector.toList_length]; omega) (by rw [List.Vector.toList_length]; omega)) (by omega)
  · intro id ch hch bs hbs
    rw [dirGetOpt_eq_or] at hbs
    cases hlk : dirLookup ch (decimalBytes id.toNat) with
    | some v =>
      rw [hlk, Option.some.injEq] at hbs; subst hbs; rw [hch v hlk]; decide
    | none =>
      rw [hlk, hd.2.2.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
      rcases List.lookup id st.kyberOneTime with _ | _ | k
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; unfold kyberRecordBytes
        exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hkyb_lt _)
          (by rw [List.length_cons, List.Vector.toList_length]; omega)
          (by rw [List.Vector.toList_length]; omega)) (by omega)
  · intro id ch hlk bs hbs
    rw [dirGetOpt_eq_or, hlk, hd.2.2.2.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, _⟩
    · dsimp only; decide
    · dsimp only; unfold kyberRecordBytes
      exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hkyb_lt _)
        (by rw [List.length_cons, List.Vector.toList_length]; omega)
        (by rw [List.Vector.toList_length]; omega)) (by omega)

/-! ## 3. Address-Parametric `*For` Generalizations (`pqInputsFor W aA aB st`) -/

theorem dirValidRead_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
    (∀ ch : DirChanges,
      (∀ v, dirLookup ch addressFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch addressFileBytes) ∧
    (∀ ch : DirChanges,
      (∀ v, dirLookup ch idKeyPairFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch idKeyPairFileBytes) ∧
    (∀ ch : DirChanges,
      (∀ v, dirLookup ch regIdFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch regIdFileBytes) ∧
    (∀ (a : Address), ValidCliAddress a → ∀ (ch : DirChanges),
      (∀ v, dirLookup ch (bytesOfString a.name) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries identitiesDirBytes ch (bytesOfString a.name)) ∧
    (∀ (a : Address), ValidCliAddress a → ∀ (ch : DirChanges),
      (∀ v, dirLookup ch (addressTextBytes (bytesOfString a.name) (BitVec.ofNat 8 a.device)) = some v →
        v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries sessionsDirBytes ch
        (addressTextBytes (bytesOfString a.name) (BitVec.ofNat 8 a.device))) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries signedPreKeysDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries oneTimePreKeysDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries oneTimeKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some v →
        v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries lastResortKyberDirBytes ch
        (decimalBytes id.toNat ++ baseKeysSuffixBytes)) := by
  dsimp only
  have hflat := flatTwoTierFiles_pqInputsFor W hpair st cmd hextra_f coins stdin
  obtain ⟨vr_a, vr_i, vr_r, _⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide)
      hs.1 vr_a (by decide) ch hch
  · exact fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide)
      hs.2.1 vr_i (by decide) ch hch
  · exact fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide)
      hs.2.2.1 vr_r (by decide) ch hch
  · exact fun a ha ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.1 vd_id (by decide) (validStoreKey_validCliName ha) ch hch
  · exact fun a ha ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.1 vd_se (by decide) (validStoreKey_validCliAddr ha) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.1 vd_sp (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.1 vd_op (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.2.1 vd_ko (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.2.2.1 vd_kl (by decide) (validStoreKey_decimal_u32 id) ch hch
  · exact fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide)
      (by decide) hs.2.2.2.2.2.2.2.2.2.1 vd_kl (by decide) (validStoreKey_baseKeys_u32 id) ch hch

theorem dirGetOpt_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
    let myAddr := addrOfParty aA aB st.party
    let peerAddr := addrOfParty aA aB st.party.other
    dirGetOpt (initFsState pi).entries [] [] addressFileBytes =
      some (bytesOfString myAddr.text) ∧
    dirGetOpt (initFsState pi).entries [] [] idKeyPairFileBytes =
      some (IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ∧
    dirGetOpt (initFsState pi).entries [] [] regIdFileBytes =
      some (le32 st.me.regId) ∧
    dirGetOpt (initFsState pi).entries identitiesDirBytes [] (bytesOfString peerAddr.name) =
      some (match st.peerId with | some k => k.serialize | none => []) ∧
    dirGetOpt (initFsState pi).entries sessionsDirBytes []
        (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)) =
      some (match st.session with
        | some (x, g) => encodeRecordUnderExtras (fun _ => x) g
        | none => []) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries signedPreKeysDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.signed with
          | some k => signedRecordBytes W.C id k
          | none => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries oneTimePreKeysDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.oneTime with
          | some (some sk) => oneTimeRecordBytes W.C id sk
          | _ => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries oneTimeKyberDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.kyberOneTime with
          | some (some k) => kyberRecordBytes id k
          | _ => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries lastResortKyberDirBytes [] (decimalBytes id.toNat) =
        some (match List.lookup id st.kyberLastResort with
          | some (k, _) => kyberRecordBytes id k
          | none => [])) ∧
    (∀ id : BitVec 32,
      dirGetOpt (initFsState pi).entries lastResortKyberDirBytes []
          (decimalBytes id.toNat ++ baseKeysSuffixBytes) =
        match List.lookup id st.kyberLastResort with
        | none => some []
        | some (_, seen) =>
          if 37 * seen.length ≤ fileCapBytes then some (baseKeysBytes seen) else none) := by
  dsimp only
  set pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
  set myAddr := addrOfParty aA aB st.party
  set peerAddr := addrOfParty aA aB st.party.other
  have hme : ValidCliAddress myAddr := validCliAddress_of_pair hpair st.party
  have hpeer : ValidCliAddress peerAddr := validCliAddress_of_pair hpair st.party.other
  have hflat : FlatTwoTierFiles pi.files := flatTwoTierFiles_pqInputsFor W hpair st cmd hextra_f coins stdin
  obtain ⟨vr_a, vr_i, vr_r, _⟩ := validComp_rootFiles
  obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  let lHdr : List (String × List (BitVec 8)) :=
    [(addressFile, textBytes myAddr.text),
     (identityKeyPairFile, IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
     (registrationIdFile, le32 st.me.regId)]
  let lPeer : List (String × List (BitVec 8)) :=
    match st.peerId with
    | some k => [(identityFile peerAddr.name, k.serialize)]
    | none => []
  let lSess : List (String × List (BitVec 8)) :=
    match st.session with
    | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
    | none => []
  let lSig := st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k))
  let lOt := st.oneTime.map (fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => []))
  let lKot := st.kyberOneTime.map (fun (i, k) =>
    (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => []))
  let lKlr := (st.kyberLastResort.map fun (i, k, seen) =>
    [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
  let lCoins : List (String × List (BitVec 8)) := [(coinsFile, coins)]
  have hfiles_eq : pi.files =
      (((((((lHdr ++ lPeer) ++ lSess) ++ lSig) ++ lOt) ++ lKot) ++ lKlr) ++ extra) ++ lCoins := rfl
  have hs_peer : ∀ f ∈ lPeer, ∃ s, normalizePath f.1 = ["identities", s] := by
    intro f hf; dsimp only [lPeer] at hf
    cases hp : st.peerId <;> simp [hp] at hf
    subst hf; exact ⟨_, hp0.2.2.2.2.1⟩
  have hs_sess : ∀ f ∈ lSess, ∃ s, normalizePath f.1 = ["sessions", s] := by
    intro f hf; dsimp only [lSess] at hf
    cases hse : st.session with
    | none => simp [hse] at hf
    | some xg =>
      rcases xg with ⟨x, g⟩; simp [hse] at hf; subst hf; exact ⟨_, hp0.2.2.2.2.2.1⟩
  have hs_sig : ∀ f ∈ lSig, ∃ s, normalizePath f.1 = ["signed-pre-keys", s] := by
    intro f hf; dsimp only [lSig] at hf; rw [List.mem_map] at hf
    rcases hf with ⟨⟨i, _⟩, -, rfl⟩
    exact ⟨_, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.1⟩
  have hs_ot : ∀ f ∈ lOt, ∃ s, normalizePath f.1 = ["one-time-pre-keys", s] := by
    intro f hf; dsimp only [lOt] at hf; rw [List.mem_map] at hf
    rcases hf with ⟨⟨i, _⟩, -, rfl⟩
    exact ⟨_, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.1⟩
  have hs_kot : ∀ f ∈ lKot, ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s] := by
    intro f hf; dsimp only [lKot] at hf; rw [List.mem_map] at hf
    rcases hf with ⟨⟨i, _⟩, -, rfl⟩
    exact ⟨_, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.1⟩
  have hs_klr : ∀ f ∈ lKlr, ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s] := by
    intro f hf; dsimp only [lKlr] at hf; rw [List.mem_flatten] at hf
    rcases hf with ⟨sub, hsub, hfin⟩; rw [List.mem_map] at hsub
    rcases hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have hpi := normalizePath_encodeDirFor_paths hpeer i
    rcases List.mem_cons.mp hfin with rfl | hfin2
    · exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.1⟩
    · rw [List.mem_singleton] at hfin2; subst hfin2; exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.2⟩
  have hs_ext : ∀ f ∈ extra, ∃ s, normalizePath f.1 = ["bundle", s] :=
    fun f hf => (hextra_f f hf).1
  have hr_hdr_sec : ∀ sec sub, revLookup lHdr [sec, sub] = none := fun sec sub =>
    revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lHdr] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [hp0.1]; simp
      · rw [hp0.2.1]; simp
      · rw [hp0.2.2.1]; simp
  have hr_coins_sec : ∀ sec sub, revLookup lCoins [sec, sub] = none := fun sec sub =>
    revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lCoins] at hf; rw [List.mem_singleton] at hf; subst hf; rw [hp0.2.2.2.1]; simp
  have hr_root_tail : ∀ r : String, r ≠ "coins" →
      revLookup pi.files [r] = revLookup lHdr [r] := fun r hrc => by
    rw [hfiles_eq]
    have hc : revLookup lCoins [r] = none := revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lCoins] at hf; rw [List.mem_singleton] at hf; subst hf
      rw [hp0.2.2.2.1]; simp [Ne.symm hrc]
    simp only [revLookup_append, hc, revLookup_sec_root hs_ext, revLookup_sec_root hs_klr,
      revLookup_sec_root hs_kot, revLookup_sec_root hs_ot, revLookup_sec_root hs_sig,
      revLookup_sec_root hs_sess, revLookup_sec_root hs_peer, Option.none_or]
  have hfq_root : ∀ r ∈ ["address", "identity-key-pair", "registration-id"],
      IsFileQueryPath [r] := fun r hr => by
    refine ⟨by simp, fun d hd he => ?_, fun _ he => by simp at he⟩
    rw [List.singleton_inj] at he; subst he; revert r hr hd; decide
  have hfq_sec : ∀ sec ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
      "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"], ∀ sub,
      IsFileQueryPath [sec, sub] := fun sec hsec sub => by
    refine ⟨by simp, fun d _ he => by simp at he, fun _ he => ?_⟩
    injection he with h1 _; subst h1; revert hsec; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dirGetOpt_eval_at (q := ["address"]) rfl hextra_d hflat
      (by show normalizePath (cStringOfBytes addressFileBytes) = _; rw [hs.1]; exact normalizePath_single vr_a)
      (hfq_root "address" (by decide)), hr_root_tail "address" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.1, hp0.2.1, hp0.2.2.1, List.cons.injEq, eq_self, and_true,
      show "registration-id" ≠ "address" by decide,
      show "identity-key-pair" ≠ "address" by decide, ↓reduceIte, textBytes_validCliAddress hme]
    have hlen : (bytesOfString myAddr.text).length ≤ fileCapBytes := by
      rw [bytesOfString, List.length_map, String.length_toList]
      have hhi := (validCliAddress_text_length hme).2
      unfold fileCapBytes; omega
    simp [hlen]
  · rw [dirGetOpt_eval_at (q := ["identity-key-pair"]) rfl hextra_d hflat
      (by show normalizePath (cStringOfBytes idKeyPairFileBytes) = _; rw [hs.2.1]; exact normalizePath_single vr_i)
      (hfq_root "identity-key-pair" (by decide)), hr_root_tail "identity-key-pair" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.2.1, hp0.2.2.1, List.cons.injEq, eq_self, and_true,
      show "registration-id" ≠ "identity-key-pair" by decide, ↓reduceIte,
      idKeyPair_encode_length_le_fileCapBytes]
  · rw [dirGetOpt_eval_at (q := ["registration-id"]) rfl hextra_d hflat
      (by show normalizePath (cStringOfBytes regIdFileBytes) = _; rw [hs.2.2.1]; exact normalizePath_single vr_r)
      (hfq_root "registration-id" (by decide)), hr_root_tail "registration-id" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.2.2.1, ↓reduceIte, le32_length_le_fileCapBytes]
  · have hq : normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes
        (bytesOfString peerAddr.name))) = ["identities", peerAddr.name] := by
      show normalizePath (cStringOfBytes (pathBytes identitiesDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.1, cStringOfBytes_validCliName hpeer]
      exact normalizePath_pair vd_id (validComp_validCliName_mb hpeer)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "identities" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "identities" hs_ext (by decide),
      revLookup_sec_ne "identities" hs_klr (by decide),
      revLookup_sec_ne "identities" hs_kot (by decide),
      revLookup_sec_ne "identities" hs_ot (by decide),
      revLookup_sec_ne "identities" hs_sig (by decide),
      revLookup_sec_ne "identities" hs_sess (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    dsimp only [lPeer]
    cases hp : st.peerId with
    | none => rfl
    | some k =>
      simp only [revLookup, hp0.2.2.2.2.1, ↓reduceIte, identityKey_serialize_length_le_fileCapBytes]
  · have hq : normalizePath (cStringOfBytes (dirEffectivePath sessionsDirBytes
        (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)))) =
        ["sessions", peerAddr.text] := by
      show normalizePath (cStringOfBytes (pathBytes sessionsDirBytes _)) = _
      rw [addressTextBytes_validCliAddress hpeer, cStringOfBytes_pathBytes, hs.2.2.2.2.2.1,
        cStringOfBytes_validCliAddress hpeer]
      exact normalizePath_pair vd_se (validComp_validCliAddressText_mb hpeer)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "sessions" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "sessions" hs_ext (by decide),
      revLookup_sec_ne "sessions" hs_klr (by decide),
      revLookup_sec_ne "sessions" hs_kot (by decide),
      revLookup_sec_ne "sessions" hs_ot (by decide),
      revLookup_sec_ne "sessions" hs_sig (by decide),
      revLookup_sec_ne "sessions" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    dsimp only [lSess]
    cases hse : st.session with
    | none => rfl
    | some xg =>
      rcases xg with ⟨x, g⟩
      have hmem : (sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g) ∈
          encodeDirFor W aA aB st := by
        unfold encodeDirFor; simp only [hse, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_singleton.mpr rfl)))))
      have hcap : (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
        (hdom.2.1 _ hmem).2 fun i he => by
          have hn := congrArg normalizePath he
          rw [hp0.2.2.2.2.2.1, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.2.2] at hn
          injection hn with h1 _; revert h1; decide
      simp only [revLookup, hp0.2.2.2.2.2.1, ↓reduceIte, hcap]
  · intro id
    have hpi := normalizePath_encodeDirFor_paths hpeer id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath signedPreKeysDirBytes
        (decimalBytes id.toNat))) = ["signed-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes signedPreKeysDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_sp (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "signed-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "signed-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup signedPreKeyFile (signedRecordBytes W.C)
      (fun a b he => by
        rw [(normalizePath_encodeDirFor_paths hpeer a).2.2.2.2.2.2.1,
            (normalizePath_encodeDirFor_paths hpeer b).2.2.2.2.2.2.1] at he
        injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.signed id hdom.2.2.1
    rw [← hpi.2.2.2.2.2.2.1, hmap]
    cases List.lookup id st.signed with
    | none => rfl
    | some k => simp only [Option.map, signedRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hpi := normalizePath_encodeDirFor_paths hpeer id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath oneTimePreKeysDirBytes
        (decimalBytes id.toNat))) = ["one-time-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes oneTimePreKeysDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_op (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "one-time-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "one-time-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup oneTimePreKeyFile
      (fun i (k : Option (List.Vector (BitVec 8) 32)) =>
        match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])
      (fun a b he => by
        rw [(normalizePath_encodeDirFor_paths hpeer a).2.2.2.2.2.2.2.1,
            (normalizePath_encodeDirFor_paths hpeer b).2.2.2.2.2.2.2.1] at he
        injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.oneTime id hdom.2.2.2.1
    rw [← hpi.2.2.2.2.2.2.2.1, hmap]
    rcases List.lookup id st.oneTime with _ | _ | sk
    · rfl
    · simp [fileCapBytes]
    · simp only [Option.map, oneTimeRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hpi := normalizePath_encodeDirFor_paths hpeer id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath oneTimeKyberDirBytes
        (decimalBytes id.toNat))) = ["one-time-kyber-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes oneTimeKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_ko (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "one-time-kyber-pre-keys" (by decide) _),
        hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup oneTimeKyberPreKeyFile
      (fun i (k : Option CryptoVerification.SignalSession.PqKyberKey) =>
        match k with | some k => kyberRecordBytes i k | none => [])
      (fun a b he => by
        rw [(normalizePath_encodeDirFor_paths hpeer a).2.2.2.2.2.2.2.2.1,
            (normalizePath_encodeDirFor_paths hpeer b).2.2.2.2.2.2.2.2.1] at he
        injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.kyberOneTime id hdom.2.2.2.2.1
    rw [← hpi.2.2.2.2.2.2.2.2.1, hmap]
    rcases List.lookup id st.kyberOneTime with _ | _ | k
    · rfl
    · simp [fileCapBytes]
    · simp only [Option.map, kyberRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes
        (decimalBytes id.toNat))) = ["last-resort-kyber-pre-keys", toString id.toNat] := by
      show normalizePath (cStringOfBytes (pathBytes lastResortKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
      exact normalizePath_pair vd_kl (validComp_toString_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq
          (hfq_sec "last-resort-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    rw [(revLookup_klr_nodup id st.kyberLastResort hdom.2.2.2.2.2).1]
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, seen⟩
    · rfl
    · simp only [Option.map, kyberRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes
        (decimalBytes id.toNat ++ baseKeysSuffixBytes))) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      show normalizePath (cStringOfBytes (pathBytes lastResortKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, MainBridge1.cStringOfBytes_append,
          hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hs.2.2.2.2.2.2.2.2.2.2.2.1]
      exact normalizePath_pair vd_kl (validComp_baseKeys_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq
          (hfq_sec "last-resort-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec,
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ext (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sig (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_peer (by decide),
      hr_hdr_sec, Option.none_or, Option.or_none]
    rw [(revLookup_klr_nodup id st.kyberLastResort hdom.2.2.2.2.2).2]
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, seen⟩
    · rfl
    · dsimp only [Option.map]; rw [baseKeysBytes_length]

theorem spkFileBounded_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
    (∀ id : BitVec 32,
      SpkFileBounded (initFsState pi).entries signedPreKeysDirBytes [] (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v = []) →
      SpkFileBounded (initFsState pi).entries oneTimeKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges),
      dirLookup ch (decimalBytes id.toNat) = none →
      SpkFileBounded (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat)) := by
  dsimp only
  have hd := dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f
  have hdjb_lt : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length < 2 ^ 64 := fun v => by
    unfold djbKey; rw [List.length_cons, List.Vector.toList_length]; omega
  have hkyb_lt : ∀ v : List.Vector (BitVec 8) 1568, (kyberKey v).length < 2 ^ 64 := fun v => by
    unfold kyberKey; rw [List.length_cons, List.Vector.toList_length]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro id bs hbs
    rw [hd.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
    cases List.lookup id st.signed with
    | none => dsimp only; decide
    | some k =>
      dsimp only; unfold signedRecordBytes
      exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hdjb_lt _)
        (by rw [List.Vector.toList_length]; omega) (by rw [List.Vector.toList_length]; omega)) (by omega)
  · intro id ch hch bs hbs
    rw [dirGetOpt_eq_or] at hbs
    cases hlk : dirLookup ch (decimalBytes id.toNat) with
    | some v =>
      rw [hlk, Option.some.injEq] at hbs; subst hbs; rw [hch v hlk]; decide
    | none =>
      rw [hlk, hd.2.2.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
      rcases List.lookup id st.kyberOneTime with _ | _ | k
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; unfold kyberRecordBytes
        exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hkyb_lt _)
          (by rw [List.length_cons, List.Vector.toList_length]; omega)
          (by rw [List.Vector.toList_length]; omega)) (by omega)
  · intro id ch hlk bs hbs
    rw [dirGetOpt_eq_or, hlk, hd.2.2.2.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, _⟩
    · dsimp only; decide
    · dsimp only; unfold kyberRecordBytes
      exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hkyb_lt _)
        (by rw [List.length_cons, List.Vector.toList_length]; omega)
        (by rw [List.Vector.toList_length]; omega)) (by omega)

end LibsignalBinary.Proofs.Cli.MainBridge2b
