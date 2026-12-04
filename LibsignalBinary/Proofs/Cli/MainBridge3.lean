/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseFmt1

/-!
# CLI Bundle Directory Parsing & `ReachablePqxdhSession` Clone Bounds (`Cli.MainBridge3`)

Proves `BundleAllValidRead`, `bundleReadFileOpt` lookup equations, `readBundleData?` ↔
`parseBundleDir` & `BundleReadWithinCap`, and `ReachablePqxdhSession` /
`ReachablePqxdhSessionFor` `SessionStructureCloneBounded` / amortized clone cost / `ChainsOk`
bounds for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge3

open Arm64
open Arm64.Process (bytesOfString initFsState)
open Carbon (cStringOfBytes)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  PublicKey IdentityKey ReceiverChain MessageKeyGenerator RatchetState GhostState maxMessageKeys
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields LocalIdentity RecordExtras ReachablePqxdhSession
  djbKey kyberKey encodeRecordUnderExtras
)
open CryptoVerification.SignalSession (
  Address PublicBundle PqParty
  stdioPaths partyDirs bundleDir fileCapBytes cliProcessInputs coinsFile
  le32 pqInputs publicBundleOf filesOf filesFold dirsFold
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (kemPublicKeyDecode PreKeyBundleData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes readU32LE splitId splitSigned)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (kemPublicKeyDecode_spec_normKyberKey)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes
  BundleFileValidRead BundleAllValidRead bundleReadFileOpt readBundleData?
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
  vecU8ClonePhysCost vecU8CloneSlotsCost
  optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  amortizedVecClonePhys amortizedVecCloneSlots
  amortizedMkClonePhys amortizedMkCloneSlots
  amortizedMkSliceClonePhys amortizedMkSliceCloneSlots
  amortizedVecMkClonePhys amortizedVecMkCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoMessageKeyCloneBounded ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Cli.Spec (
  BundleFilesFlatRaw BundleReadWithinCap bundleReadNames normDjbKey normKyberKey parseBundleDir
  pqSessionOf
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidAddressPair ReachablePqxdhSessionFor encodeDirFor pqInputsFor
  validAddressPair_partyAddress reachablePqxdhSessionFor_partyAddress_iff pqInputsFor_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  file_cap_eq cStringOfBytes_pathBytes cStringOfBytes_static ValidComp
  normalizePath_pair validRelFilePath_pair ancestorWalkErrno_pair validComp_storeDirs
  revLookup revLookup_append IsFileQueryPath isFileQueryPathB isFileQueryPathB_iff
  filesFold_entries_of_flat dirsFold_partyDirs_entries filesOf_eq_of_flat
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  validComp_bundleFiles validCliAddress_of_pair normalizePath_encodeDirFor_paths
  flatTwoTierFiles_encodeDirFor flatTwoTierFiles_pqInputsFor flatTwoTierFiles_bundleFilesFlat
  bundle_file_paths bundleFilesFlat_publicBundle revLookup_eq_none_of_forall
  reachPqFor_invCli reachPqFor_pqLength_le_286196 reachPqFor_encodeRecordX_length_le_1209331
)

/-! ## 1. `BundleAllValidRead` & `readBundleData?` ↔ `parseBundleDir` & `BundleReadWithinCap` -/

@[expose] def bundleDataOfFields (b : PreKeyBundleFields) (rDev : BitVec 8) : PreKeyBundleData where
  registrationId := b.regId
  deviceId := rDev
  preKeyId := b.opk.map (·.1)
  preKeyPublic := b.opk.map (fun (_, k) => ⟨k⟩)
  signedPreKeyId := b.spkId
  signedPreKeyPublic := ⟨b.spkPub⟩
  signedPreKeySig := b.spkSig.toList
  kyberPreKeyId := b.kpkId
  kyberPreKeyPublicRaw := b.kpkPub.toList
  kyberPreKeySig := b.kpkSig.toList
  identityKey := ⟨⟨b.idPub⟩⟩

@[expose] def publicBundleOfData (bd : PreKeyBundleData) : PublicBundle where
  identityKey := bd.identityKey.serialize
  registrationId := bd.registrationId
  signedId := bd.signedPreKeyId
  signedKey := bd.signedPreKeyPublic.serialize
  signedSig := bd.signedPreKeySig
  kyberId := bd.kyberPreKeyId
  kyberKey := 0x08#8 :: bd.kyberPreKeyPublicRaw
  kyberSig := bd.kyberPreKeySig
  oneTime := match bd.preKeyId, bd.preKeyPublic with
    | some id, some pk => some (id, pk.serialize)
    | _, _ => none

private theorem bundleFileValidRead_at {i : Arm64.Process.ProcessInputs}
    (hdirs : i.dirs = partyDirs ++ [bundleDir])
    (hflat : MainBridge1.FlatTwoTierFiles i.files) {nmBytes : List (BitVec 8)} {nmStr : String}
    (hlen : nmBytes.length ≤ 32) (hnul : 0#8 ∉ nmBytes)
    (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    BundleFileValidRead (initFsState i).entries (bytesOfString bundleDir) nmBytes := by
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  have hb_str : cStringOfBytes (bytesOfString bundleDir) = bundleDir :=
    MainBridge1.cStringOfBytes_bytesOfString (by decide)
  have hb_len : (bytesOfString bundleDir).length = 6 := by decide
  have hb_nul : 0#8 ∉ bytesOfString bundleDir := MainBridge1.bytesOfString_no_nul (by decide)
  have hp_str : cStringOfBytes (pathBytes (bytesOfString bundleDir) nmBytes) =
      bundleDir ++ "/" ++ nmStr := by rw [cStringOfBytes_pathBytes, hb_str, hstr]
  have hnorm : normalizePath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nmBytes)) =
      [bundleDir, nmStr] := by rw [hp_str]; exact normalizePath_pair vbd hcomp
  have hfq : IsFileQueryPath [bundleDir, nmStr] := by
    refine ⟨by simp, fun d _ he => by simp at he, fun _ he => ?_⟩
    injection he with h1 _; revert h1; decide
  obtain ⟨_, hbd_dir, hnfq_base⟩ := dirsFold_partyDirs_entries [bundleDir]
    (fun d hd => List.mem_singleton.mp hd)
  obtain ⟨hf_dirs, _, hf_ndir, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
  have hdir_ent : (initFsState i).entries [bundleDir] = some .dir := by
    rw [he_init]; exact hf_dirs bundleDir (by decide) (hdirs ▸ hbd_dir (List.mem_singleton.mpr rfl))
  unfold BundleFileValidRead; dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pathBytes; rw [List.length_append, List.length_append, hb_len, List.length_singleton]; omega
  · unfold pathBytes; simp only [List.mem_append, List.mem_singleton]
    rintro ((h1 | h2) | h3) <;> [exact hb_nul h1; (revert h2; decide); exact hnul h3]
  · rw [hp_str]; exact validRelFilePath_pair vbd hcomp
  · rw [hnorm, he_init]
    refine hf_ndir _ (fun d _ he => by simp at he) ?_
    rw [hdirs, hnfq_base _ hfq]; simp
  · rw [hp_str]; exact ancestorWalkErrno_pair { entries := (initFsState i).entries } vbd hcomp hdir_ent

theorem bundleAllValidRead_pqInitFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra) :
    BundleAllValidRead
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) := by
  have hflat := flatTwoTierFiles_pqInputsFor W hpair st (.init peer bundleDir) hextra_f coins stdin
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles
  have hs := cStringOfBytes_static
  exact ⟨bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.1 vb1,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.1 vb2,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb3,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb4,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vb5⟩

theorem bundleAllValidRead_pqInit {W : PEParams} {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_f : BundleFilesFlatRaw extra) :
    BundleAllValidRead
      (initFsState (cliProcessInputs (pqInputs W st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) := by
  rw [← pqInputsFor_partyAddress]
  exact bundleAllValidRead_pqInitFor validAddressPair_partyAddress hextra_f

private theorem revLookup_encodeDirFor_bundle (W : PEParams) {aA aB : Address}
    (hpair : ValidAddressPair aA aB) (st : PqParty) (nmStr : String) :
    revLookup (encodeDirFor W aA aB st) [bundleDir, nmStr] = none := by
  apply revLookup_eq_none_of_forall; intro f hf
  rcases flatTwoTierFiles_encodeDirFor W hpair st f hf with ⟨r, _, hr⟩ | ⟨sec, _, sub, hs⟩
  · rw [hr]; simp
  · rw [hs]; intro he; injection he with h1 _
    unfold encodeDirFor at hf; dsimp only at hf; simp only [List.mem_append] at hf
    have hpeer := validCliAddress_of_pair hpair st.party.other
    have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
    rcases hf with ((((((hf_h | hf_p) | hf_s) | hf_sg) | hf_ot) | hf_ko) | hf_kl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_h
      rcases hf_h with rfl | rfl | rfl <;> [rw [hp0.1] at hs; rw [hp0.2.1] at hs; rw [hp0.2.2.1] at hs] <;>
        simp at hs
    · cases hp : st.peerId <;> simp [hp] at hf_p; subst hf_p; rw [hp0.2.2.2.2.1] at hs
      injection hs with h2 _; subst h1; revert h2; decide
    · cases hse : st.session with
      | none => simp [hse] at hf_s
      | some xg =>
        rcases xg with ⟨x, g⟩; simp [hse] at hf_s; subst hf_s; rw [hp0.2.2.2.2.2.1] at hs
        injection hs with h2 _; subst h1; revert h2; decide
    · rw [List.mem_map] at hf_sg; rcases hf_sg with ⟨⟨i, _⟩, -, rfl⟩
      rw [(normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.1] at hs
      injection hs with h2 _; subst h1; revert h2; decide
    · rw [List.mem_map] at hf_ot; rcases hf_ot with ⟨⟨i, _⟩, -, rfl⟩
      rw [(normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.1] at hs
      injection hs with h2 _; subst h1; revert h2; decide
    · rw [List.mem_map] at hf_ko; rcases hf_ko with ⟨⟨i, _⟩, -, rfl⟩
      rw [(normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.1] at hs
      injection hs with h2 _; subst h1; revert h2; decide
    · rw [List.mem_flatten] at hf_kl; rcases hf_kl with ⟨subL, hsubL, hfin⟩
      rw [List.mem_map] at hsubL; rcases hsubL with ⟨⟨i, _, _⟩, -, rfl⟩
      have hpi := normalizePath_encodeDirFor_paths hpeer i
      rcases List.mem_cons.mp hfin with rfl | hfin2
      · rw [hpi.2.2.2.2.2.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
      · rw [List.mem_singleton] at hfin2; subst hfin2
        rw [hpi.2.2.2.2.2.2.2.2.2.2] at hs; injection hs with h2 _; subst h1; revert h2; decide

private theorem bundleReadFileOpt_atFor {i : Arm64.Process.ProcessInputs}
    {W : PEParams} {aA aB : Address} {st : PqParty} {extra : List (String × List (BitVec 8))}
    {coins : List (BitVec 8)}
    (hdirs : i.dirs = partyDirs ++ [bundleDir])
    (hfiles : i.files = encodeDirFor W aA aB st ++ extra ++ [(coinsFile, coins)])
    (hpair : ValidAddressPair aA aB)
    (hextra_f : BundleFilesFlatRaw extra) {nmBytes : List (BitVec 8)} {nmStr : String}
    (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    bundleReadFileOpt (initFsState i).entries (bytesOfString bundleDir) nmBytes =
      if ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []).length ≤ fileCapBytes then
        some ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD [])
      else none := by
  have hflat : MainBridge1.FlatTwoTierFiles i.files := by
    rw [hfiles]; exact flatTwoTierFiles_pqInputsFor W hpair st (.init aA bundleDir) hextra_f coins []
  have hflat_ex := flatTwoTierFiles_bundleFilesFlat hextra_f
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  have hb_str : cStringOfBytes (bytesOfString bundleDir) = bundleDir :=
    MainBridge1.cStringOfBytes_bytesOfString (by decide)
  have hnorm_p : normalizePath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nmBytes)) =
      [bundleDir, nmStr] := by
    rw [cStringOfBytes_pathBytes, hb_str, hstr]; exact normalizePath_pair vbd hcomp
  have hnorm_q : normalizePath (bundleDir ++ "/" ++ nmStr) = [bundleDir, nmStr] :=
    normalizePath_pair vbd hcomp
  have hfq : IsFileQueryPath [bundleDir, nmStr] := by
    refine ⟨by simp, fun d _ he => by simp at he, fun _ he => ?_⟩
    injection he with h1 _; revert h1; decide
  have hfqb : isFileQueryPathB [bundleDir, nmStr] = true := (isFileQueryPathB_iff _).mpr hfq
  have hnstd : [bundleDir, nmStr] ∉ stdioPaths.map normalizePath := fun hm => by
    have hhd : ∀ q ∈ stdioPaths.map normalizePath, q.head? ≠ some bundleDir := by decide
    exact hhd _ hm rfl
  obtain ⟨_, _, hnfq_base⟩ := dirsFold_partyDirs_entries [bundleDir]
    (fun d hd => List.mem_singleton.mp hd)
  obtain ⟨_, hfq_ent, _, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
  have hrev_inp : revLookup i.files [bundleDir, nmStr] = revLookup extra [bundleDir, nmStr] := by
    rw [hfiles]
    have hc : revLookup [(coinsFile, coins)] [bundleDir, nmStr] = none :=
      revLookup_eq_none_of_forall fun f hf => by
        rw [List.mem_singleton] at hf; subst hf
        rw [(normalizePath_encodeDirFor_paths (validCliAddress_of_pair hpair .A) 0#32).2.2.2.1]; simp
    rw [revLookup_append, revLookup_append, hc, revLookup_encodeDirFor_bundle W hpair st nmStr,
        Option.none_or, Option.or_none]
  have hfof : filesOf extra (bundleDir ++ "/" ++ nmStr) = revLookup extra [bundleDir, nmStr] := by
    rw [filesOf_eq_of_flat hflat_ex, hnorm_q]; simp [hnstd, hfqb]
  unfold bundleReadFileOpt
  rw [hnorm_p, he_init, hfq_ent _ hfq, hdirs, hnfq_base _ hfq, hrev_inp, hfof, file_cap_eq]
  cases revLookup extra [bundleDir, nmStr] with
  | none => simp [fileCapBytes]
  | some content => rfl

theorem bundleReadFileOpt_pqInitFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_f : BundleFilesFlatRaw extra) {nmBytes : List (BitVec 8)} {nmStr : String}
    (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    bundleReadFileOpt
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) nmBytes =
      if ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []).length ≤ fileCapBytes then
        some ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD [])
      else none :=
  bundleReadFileOpt_atFor rfl rfl hpair hextra_f hstr hcomp

theorem bundleReadFileOpt_pqInit {W : PEParams} {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_f : BundleFilesFlatRaw extra) {nmBytes : List (BitVec 8)} {nmStr : String}
    (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    bundleReadFileOpt
      (initFsState (cliProcessInputs (pqInputs W st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) nmBytes =
      if ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []).length ≤ fileCapBytes then
        some ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD [])
      else none := by
  rw [← pqInputsFor_partyAddress]
  exact bundleReadFileOpt_pqInitFor validAddressPair_partyAddress hextra_f hstr hcomp

private theorem deserialize_pk_normDjbKey (bs : List (BitVec 8)) :
    ((PublicKey.deserialize bs).toOption.map PublicKey.serialize) = normDjbKey bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    unfold PublicKey.deserialize PublicKey.serialize CryptoGames.LibsignalSession.djbType normDjbKey
    by_cases hb : b = 5#8
    · subst hb; by_cases hlen : 32 ≤ rest.length <;> simp [hlen, Except.toOption]
    · simp [hb, Except.toOption]

private theorem decode_ik_normDjbKey (bs : List (BitVec 8)) :
    ((decodeIdentityKey bs).toOption.map IdentityKey.serialize) = normDjbKey bs := by
  unfold decodeIdentityKey IdentityKey.serialize
  rw [← deserialize_pk_normDjbKey]; cases PublicKey.deserialize bs <;> rfl

private theorem kemDecode_toOption_normKyberKey (bs : List (BitVec 8)) :
    ((ParseDefs.kemPublicKeyDecode bs).toOption.map fun raw => 0x08#8 :: raw) = normKyberKey bs := by
  rw [← kemPublicKeyDecode_spec_normKyberKey]; cases ParseDefs.kemPublicKeyDecode bs <;> rfl

private theorem readU32LE_eq_spec (bs : List (BitVec 8)) :
    readU32LE bs = Spec.readU32LE bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> rfl

private theorem splitId_eq_spec (bs : List (BitVec 8)) :
    splitId bs = Spec.splitId bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> rfl

private theorem splitSigned_eq_spec (bs : List (BitVec 8)) :
    splitSigned bs = Spec.splitSigned bs := by
  unfold splitSigned Spec.splitSigned; rw [splitId_eq_spec]; cases Spec.splitId bs <;> rfl

theorem readBundleData?_eq_none_of_not_withinCapFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_f : BundleFilesFlatRaw extra)
    (hcap : ¬ BundleReadWithinCap (filesOf extra) bundleDir) (rDev : BitVec 8) :
    readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = none := by
  cases hrd : readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev with
  | none => rfl
  | some bd =>
    exfalso
    obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles
    have hs := cStringOfBytes_static
    have hr1 := bundleReadFileOpt_pqInitFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.1 vb1
    have hr2 := bundleReadFileOpt_pqInitFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hs.2.2.1 vb2
    have hr3 := bundleReadFileOpt_pqInitFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb3
    have hr4 := bundleReadFileOpt_pqInitFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb4
    have hr5 := bundleReadFileOpt_pqInitFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vb5
    unfold readBundleData? at hrd; dsimp only [bind] at hrd; simp only [Option.bind_eq_some_iff] at hrd
    rcases hrd with ⟨idBs, hid, _, _, regBs, hreg, _, _, spkF, hspk, _, _, kpkF, hkpk, _, _, opkF, hopk, _⟩
    rw [hr1] at hid; rw [hr2] at hreg; rw [hr3] at hspk; rw [hr4] at hkpk; rw [hr5] at hopk
    apply hcap; intro nm hnm
    simp only [bundleReadNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl
    · by_contra hgt; simp only [hgt, ↓reduceIte] at hid; cases hid
    · by_contra hgt; simp only [hgt, ↓reduceIte] at hreg; cases hreg
    · by_contra hgt; simp only [hgt, ↓reduceIte] at hspk; cases hspk
    · by_contra hgt; simp only [hgt, ↓reduceIte] at hkpk; cases hkpk
    · by_contra hgt; simp only [hgt, ↓reduceIte] at hopk; cases hopk

theorem readBundleData?_eq_none_of_not_withinCap {W : PEParams} {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_f : BundleFilesFlatRaw extra)
    (hcap : ¬ BundleReadWithinCap (filesOf extra) bundleDir) (rDev : BitVec 8) :
    readBundleData?
      (initFsState (cliProcessInputs (pqInputs W st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = none := by
  rw [← pqInputsFor_partyAddress]
  exact readBundleData?_eq_none_of_not_withinCapFor validAddressPair_partyAddress hextra_f hcap rDev

theorem readBundleData?_map_publicBundleFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_f : BundleFilesFlatRaw extra)
    (hcap : BundleReadWithinCap (filesOf extra) bundleDir) (rDev : BitVec 8) :
    (readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev).map publicBundleOfData =
      parseBundleDir (filesOf extra) bundleDir := by
  set entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles
  have hs := cStringOfBytes_static
  have hr1 : bundleReadFileOpt entries (bytesOfString bundleDir) idKeyFileBytes =
      some ((filesOf extra (bundleDir ++ "/" ++ "identity-key")).getD []) := by
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.1 vb1]; simp [hcap "identity-key" (by decide)]
  have hr2 : bundleReadFileOpt entries (bytesOfString bundleDir) regIdFileBytes =
      some ((filesOf extra (bundleDir ++ "/" ++ "registration-id")).getD []) := by
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.1 vb2]; simp [hcap "registration-id" (by decide)]
  have hr3 : bundleReadFileOpt entries (bytesOfString bundleDir) spkFileBytes =
      some ((filesOf extra (bundleDir ++ "/" ++ "signed-pre-key")).getD []) := by
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb3]; simp [hcap "signed-pre-key" (by decide)]
  have hr4 : bundleReadFileOpt entries (bytesOfString bundleDir) kpkFileBytes =
      some ((filesOf extra (bundleDir ++ "/" ++ "kyber-pre-key")).getD []) := by
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb4]; simp [hcap "kyber-pre-key" (by decide)]
  have hr5 : bundleReadFileOpt entries (bytesOfString bundleDir) opkFileBytes =
      some ((filesOf extra (bundleDir ++ "/" ++ "one-time-pre-key")).getD []) := by
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vb5]; simp [hcap "one-time-pre-key" (by decide)]
  unfold readBundleData? parseBundleDir
  rw [hr1, hr2, hr3, hr4, hr5]
  dsimp only [bind, pure]
  simp only [Option.bind_some, readU32LE_eq_spec, splitSigned_eq_spec, splitId_eq_spec]
  rw [← decode_ik_normDjbKey]
  cases (decodeIdentityKey ((filesOf extra (bundleDir ++ "/" ++ "identity-key")).getD [])).toOption with
  | none => rfl
  | some ik =>
    dsimp only [Option.map, Option.bind_some]
    cases Spec.readU32LE ((filesOf extra (bundleDir ++ "/" ++ "registration-id")).getD []) with
    | none => rfl
    | some regId =>
      dsimp only [Option.bind_some]
      cases Spec.splitSigned ((filesOf extra (bundleDir ++ "/" ++ "signed-pre-key")).getD []) with
      | none => rfl
      | some t_spk =>
        rcases t_spk with ⟨spkId, spkKeyRaw, spkSig⟩
        dsimp only [Option.bind_some]
        rw [← deserialize_pk_normDjbKey spkKeyRaw]
        cases Spec.splitSigned ((filesOf extra (bundleDir ++ "/" ++ "kyber-pre-key")).getD []) with
        | none => cases (PublicKey.deserialize spkKeyRaw).toOption <;> rfl
        | some t_kpk =>
          rcases t_kpk with ⟨kpkId, kpkKeyRaw, kpkSig⟩
          dsimp only [Option.bind_some]
          rw [← kemDecode_toOption_normKyberKey kpkKeyRaw]
          cases hopk_e : ((filesOf extra (bundleDir ++ "/" ++ "one-time-pre-key")).getD []).isEmpty with
          | true =>
            simp only [↓reduceIte, Option.bind_some]
            cases (PublicKey.deserialize spkKeyRaw).toOption <;>
              cases (ParseDefs.kemPublicKeyDecode kpkKeyRaw).toOption <;> rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases Spec.splitId ((filesOf extra (bundleDir ++ "/" ++ "one-time-pre-key")).getD []) with
            | none =>
              cases (PublicKey.deserialize spkKeyRaw).toOption <;>
                cases (ParseDefs.kemPublicKeyDecode kpkKeyRaw).toOption <;> rfl
            | some t_opk =>
              rcases t_opk with ⟨opkId, opkKeyRaw⟩
              dsimp only [Option.bind_some]
              rw [← deserialize_pk_normDjbKey opkKeyRaw]
              cases (PublicKey.deserialize opkKeyRaw).toOption <;>
                cases (PublicKey.deserialize spkKeyRaw).toOption <;>
                cases (ParseDefs.kemPublicKeyDecode kpkKeyRaw).toOption <;> rfl

theorem readBundleData?_map_publicBundle {W : PEParams} {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_f : BundleFilesFlatRaw extra)
    (hcap : BundleReadWithinCap (filesOf extra) bundleDir) (rDev : BitVec 8) :
    (readBundleData?
      (initFsState (cliProcessInputs (pqInputs W st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev).map publicBundleOfData =
      parseBundleDir (filesOf extra) bundleDir := by
  rw [← pqInputsFor_partyAddress]
  exact readBundleData?_map_publicBundleFor validAddressPair_partyAddress hextra_f hcap rDev

theorem readBundleData?_eq_none_of_parse_noneFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_f : BundleFilesFlatRaw extra)
    (hparse : parseBundleDir (filesOf extra) bundleDir = none) (rDev : BitVec 8) :
    readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = none := by
  by_cases hcap : BundleReadWithinCap (filesOf extra) bundleDir
  · have hm := readBundleData?_map_publicBundleFor (W := W) (aA := aA) (aB := aB) (st := st)
      (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hcap rDev
    rw [hparse] at hm; exact Option.map_eq_none_iff.mp hm
  · exact readBundleData?_eq_none_of_not_withinCapFor hpair hextra_f hcap rDev

theorem readBundleData?_eq_none_of_parse_none {W : PEParams} {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_f : BundleFilesFlatRaw extra)
    (hparse : parseBundleDir (filesOf extra) bundleDir = none) (rDev : BitVec 8) :
    readBundleData?
      (initFsState (cliProcessInputs (pqInputs W st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = none := by
  rw [← pqInputsFor_partyAddress]
  exact readBundleData?_eq_none_of_parse_noneFor validAddressPair_partyAddress hextra_f hparse rDev

private theorem publicKey_serialize_inj {a b : PublicKey} (h : a.serialize = b.serialize) : a = b := by
  rcases a with ⟨va⟩; rcases b with ⟨vb⟩
  unfold PublicKey.serialize at h; injection h with _ htl
  exact congrArg PublicKey.mk (Subtype.ext htl)

private theorem readBundleData?_shape {entries : FsPath → Option FsEntry}
    {bdir : List (BitVec 8)} {rDev : BitVec 8} {bd : PreKeyBundleData}
    (h : readBundleData? entries bdir rDev = some bd) :
    bd.deviceId = rDev ∧
    ((bd.preKeyId = none ∧ bd.preKeyPublic = none) ∨
      ∃ id pk, bd.preKeyId = some id ∧ bd.preKeyPublic = some pk) := by
  unfold readBundleData? at h
  dsimp only [bind] at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨idBs, _, ik, _, regBs, _, regId, _, spkF, _, ⟨spkId, spkKeyRaw, spkSig⟩, _,
    kpkF, _, ⟨kpkId, kpkKeyRaw, kpkSig⟩, _, opkF, _, hopk_rest⟩
  cases he : opkF.isEmpty with
  | true =>
    rw [he] at hopk_rest; dsimp only [bind] at hopk_rest
    simp only [↓reduceIte, Option.bind_some, Option.bind_eq_some_iff] at hopk_rest
    rcases hopk_rest with ⟨spkPk, _, kpkRaw, _, hbd⟩
    injection hbd with hbd'; subst hbd'
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | false =>
    rw [he] at hopk_rest; dsimp only [bind] at hopk_rest
    simp only [Bool.false_eq_true, ↓reduceIte] at hopk_rest
    cases hsp : splitId opkF with
    | none => simp [hsp] at hopk_rest
    | some t_opk =>
      rcases t_opk with ⟨oid, okRaw⟩
      simp only [hsp, Option.bind_some, Option.bind_eq_some_iff] at hopk_rest
      rcases hopk_rest with ⟨opkPk, _, spkPk, _, kpkRaw, _, hbd⟩
      injection hbd with hbd'; subst hbd'
      exact ⟨rfl, Or.inr ⟨oid, opkPk, rfl, rfl⟩⟩

theorem readBundleData?_eq_some_of_parse_publicBundleFor {W : PEParams} {aA aB : Address}
    {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    {b : PreKeyBundleFields}
    (hpair : ValidAddressPair aA aB)
    (hextra_f : BundleFilesFlatRaw extra)
    (hcap : BundleReadWithinCap (filesOf extra) bundleDir)
    (hparse : parseBundleDir (filesOf extra) bundleDir = some (publicBundleOf b))
    (rDev : BitVec 8) :
    readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = some (bundleDataOfFields b rDev) := by
  have hm := readBundleData?_map_publicBundleFor (W := W) (aA := aA) (aB := aB) (st := st)
    (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hcap rDev
  rw [hparse] at hm
  rcases hrd : readBundleData? _ _ rDev with _ | bd
  · rw [hrd] at hm; cases hm
  · rw [hrd, Option.map_some, Option.some.injEq] at hm
    obtain ⟨hdev, hopk_shape⟩ := readBundleData?_shape hrd
    unfold publicBundleOfData publicBundleOf at hm
    injection hm with hik hreg hsid hsk hssig hkid hkk hksig hot
    apply congrArg some
    cases bd with
    | mk rId dId pkId pkPub sId sPub sSig kId kRaw kSig idK =>
      dsimp only [bundleDataOfFields] at *
      have hidK : idK = ⟨⟨b.idPub⟩⟩ := by
        rcases idK with ⟨pk⟩; exact congrArg IdentityKey.mk (publicKey_serialize_inj hik)
      have hsPub : sPub = ⟨b.spkPub⟩ := publicKey_serialize_inj hsk
      have hkRaw : kRaw = b.kpkPub.toList := by unfold kyberKey at hkk; injection hkk
      have hopk_eq : pkId = b.opk.map (·.1) ∧ pkPub = b.opk.map (fun (_, k) => ⟨k⟩) := by
        rcases hopk_shape with ⟨rfl, rfl⟩ | ⟨oid, opk, rfl, rfl⟩
        · cases hb_opk : b.opk <;> [exact ⟨rfl, rfl⟩; (rw [hb_opk] at hot; simp at hot)]
        · cases hb_opk : b.opk with
          | none => rw [hb_opk] at hot; simp at hot
          | some ik_pair =>
            rcases ik_pair with ⟨bid, bk⟩
            rw [hb_opk] at hot; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hot
            exact ⟨congrArg some hot.1, congrArg some (publicKey_serialize_inj hot.2)⟩
      rw [hreg, hdev, hopk_eq.1, hopk_eq.2, hsid, hsPub, hssig, hkid, hkRaw, hksig, hidK]

theorem readBundleData?_eq_some_of_parse_publicBundle {W : PEParams} {st : PqParty} {peer : Address}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    {b : PreKeyBundleFields}
    (hextra_f : BundleFilesFlatRaw extra)
    (hcap : BundleReadWithinCap (filesOf extra) bundleDir)
    (hparse : parseBundleDir (filesOf extra) bundleDir = some (publicBundleOf b))
    (rDev : BitVec 8) :
    readBundleData?
      (initFsState (cliProcessInputs (pqInputs W st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = some (bundleDataOfFields b rDev) := by
  rw [← pqInputsFor_partyAddress]
  exact readBundleData?_eq_some_of_parse_publicBundleFor validAddressPair_partyAddress
    hextra_f hcap hparse rDev

theorem publicBundleOf_withinCap_and_parse (b : PreKeyBundleFields) :
    BundleReadWithinCap (filesOf ((publicBundleOf b).files bundleDir)) bundleDir ∧
    parseBundleDir (filesOf ((publicBundleOf b).files bundleDir)) bundleDir =
      some (publicBundleOf b) := by
  have hflat := flatTwoTierFiles_bundleFilesFlat (bundleFilesFlat_publicBundle b)
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles
  obtain ⟨bp1, bp2, bp3, bp4, bp5⟩ := bundle_file_paths
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  have hn1 : normalizePath (bundleDir ++ "/identity-key") = [bundleDir, "identity-key"] := by rw [bp1]; exact normalizePath_pair vbd vb1
  have hn2 : normalizePath (bundleDir ++ "/registration-id") = [bundleDir, "registration-id"] := by rw [bp2]; exact normalizePath_pair vbd vb2
  have hn3 : normalizePath (bundleDir ++ "/signed-pre-key") = [bundleDir, "signed-pre-key"] := by rw [bp3]; exact normalizePath_pair vbd vb3
  have hn4 : normalizePath (bundleDir ++ "/kyber-pre-key") = [bundleDir, "kyber-pre-key"] := by rw [bp4]; exact normalizePath_pair vbd vb4
  have hn5 : normalizePath (bundleDir ++ "/one-time-pre-key") = [bundleDir, "one-time-pre-key"] := by rw [bp5]; exact normalizePath_pair vbd vb5
  have hf_at : ∀ p nm, normalizePath p = [bundleDir, nm] → isFileQueryPathB [bundleDir, nm] = true →
      [bundleDir, nm] ∉ stdioPaths.map normalizePath →
      filesOf ((publicBundleOf b).files bundleDir) p = revLookup ((publicBundleOf b).files bundleDir) [bundleDir, nm] :=
    fun p nm hn hfq hst => by rw [filesOf_eq_of_flat hflat p, hn]; simp [hst, hfq]
  have hf1 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "identity-key")).getD [] = djbKey b.idPub := by
    rw [← bp1, hf_at _ _ hn1 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf
    cases b.opk <;> simp [Option.map, revLookup, hn1, hn2, hn3, hn4, hn5]
  have hf2 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "registration-id")).getD [] = le32 b.regId := by
    rw [← bp2, hf_at _ _ hn2 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf
    cases b.opk <;> simp [Option.map, revLookup, hn2, hn3, hn4, hn5]
  have hf3 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "signed-pre-key")).getD [] =
      le32 b.spkId ++ djbKey b.spkPub ++ b.spkSig.toList := by
    rw [← bp3, hf_at _ _ hn3 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf
    cases b.opk <;> simp [Option.map, revLookup, hn3, hn4, hn5]
  have hf4 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "kyber-pre-key")).getD [] =
      le32 b.kpkId ++ kyberKey b.kpkPub ++ b.kpkSig.toList := by
    rw [← bp4, hf_at _ _ hn4 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf
    cases b.opk <;> simp [Option.map, revLookup, hn4, hn5]
  have hf5 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "one-time-pre-key")).getD [] =
      match b.opk with | some (id, k) => le32 id ++ djbKey k | none => [] := by
    rw [← bp5, hf_at _ _ hn5 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf
    cases b.opk <;> [simp [Option.map, revLookup, hn1, hn2, hn3, hn4];
      (rename_i ik; rcases ik with ⟨id, k⟩; simp [Option.map, revLookup, hn5])]
  have hdjb_len : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun v => by simp [djbKey]
  have hkyb_len : (kyberKey b.kpkPub).length = 1569 := by simp [kyberKey]
  have hle_len : ∀ x : BitVec 32, (le32 x).length = 4 := fun _ => rfl
  constructor
  · intro nm hnm
    simp only [bundleReadNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl
    · rw [hf1, hdjb_len]; unfold fileCapBytes; omega
    · rw [hf2, hle_len]; unfold fileCapBytes; omega
    · rw [hf3, List.length_append, List.length_append, hle_len, hdjb_len, List.Vector.toList_length]; unfold fileCapBytes; omega
    · rw [hf4, List.length_append, List.length_append, hle_len, hkyb_len, List.Vector.toList_length]; unfold fileCapBytes; omega
    · rw [hf5]; cases b.opk <;> [(unfold fileCapBytes; simp);
        (rename_i ik; rcases ik with ⟨id, k⟩; rw [List.length_append, hle_len, hdjb_len]; unfold fileCapBytes; omega)]
  · have hndjb : ∀ v : List.Vector (BitVec 8) 32, normDjbKey (djbKey v) = some (djbKey v) := fun v => by
      unfold djbKey normDjbKey
      have hl : v.toList.length = 32 := List.Vector.toList_length v
      simp [hl, List.take_of_length_le (Nat.le_of_eq hl)]
    have hnkyb : normKyberKey (kyberKey b.kpkPub) = some (kyberKey b.kpkPub) := by
      unfold kyberKey normKyberKey
      have hl : b.kpkPub.toList.length = 1568 := List.Vector.toList_length b.kpkPub
      simp [hl]
    have hof_le : ∀ x : BitVec 32,
        Spec.ofLe32 (x.extractLsb' 0 8) (x.extractLsb' 8 8)
          (x.extractLsb' 16 8) (x.extractLsb' 24 8) = x :=
      fun x => Carbon.Pure.word32OfBytesLE_leBytes32 x
    have hread_le32 : ∀ x : BitVec 32, Spec.readU32LE (le32 x) = some x :=
      fun x => congrArg some (hof_le x)
    have hsplit_id : ∀ (x : BitVec 32) (rest : List (BitVec 8)),
        Spec.splitId (le32 x ++ rest) = some (x, rest) := fun x rest => by
      unfold le32 Spec.splitId
      simp only [List.cons_append, List.nil_append, hof_le x]
    have hsplit_sig : ∀ (x : BitVec 32) (key : List (BitVec 8)) (sig : List.Vector (BitVec 8) 64),
        Spec.splitSigned (le32 x ++ key ++ sig.toList) = some (x, key, sig.toList) :=
      fun x key sig => by
        rw [List.append_assoc]; unfold Spec.splitSigned
        rw [hsplit_id x (key ++ sig.toList)]
        have hs : sig.toList.length = 64 := List.Vector.toList_length sig
        have hlen : (key ++ sig.toList).length = key.length + 64 := by rw [List.length_append, hs]
        have hge : 64 ≤ (key ++ sig.toList).length := by omega
        have hsub : (key ++ sig.toList).length - 64 = key.length := by omega
        simp only [hge, ↓reduceIte, hsub, List.take_left', List.drop_left']
    unfold parseBundleDir; dsimp only [bind, pure]
    simp only [hf1, hf2, hf3, hf4, hf5, hndjb, hnkyb, hread_le32, hsplit_sig, Option.bind_some]
    unfold publicBundleOf
    cases hob : b.opk with
    | none => simp
    | some ik =>
      rcases ik with ⟨id, k⟩
      have hne_opk : (le32 id ++ djbKey k).isEmpty = false := by unfold le32; rfl
      simp only [hne_opk, Bool.false_eq_true, ↓reduceIte, hsplit_id, hndjb, Option.bind_some, Option.map]

/-! ## 2. `ReachablePqxdhSession` Session-Structure, Clone Cost, & `ChainsOk` Bounds -/

theorem reachPqFor_chainsOk {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x : RecordExtras} {g₀ : GhostState (List (BitVec 8))} {rs : RatchetState}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀)
    (hrs : rs.receiverChains = g₀.session.receiverChains) :
    ChainsOk rs := by
  have inv := reachPqFor_invCli hR
  unfold ChainsOk; rw [hrs]; intro rc hrc
  obtain ⟨_, _, hlen, hseed⟩ := inv.receiverChains_inv rc hrc
  exact ⟨hlen, fun k hk he => by have hs := hseed k hk; rw [he] at hs; simp at hs⟩

theorem reachPq_chainsOk {W : PEParams} {me : LocalIdentity} {x : RecordExtras}
    {g₀ : GhostState (List (BitVec 8))} {rs : RatchetState}
    (hR : ReachablePqxdhSession W me x g₀) (hrs : rs.receiverChains = g₀.session.receiverChains) :
    ChainsOk rs :=
  reachPqFor_chainsOk (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hrs

theorem reachPqFor_encodeRecord_le_1209331_of_eq {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ 1209331 := by
  have hEq : encodeRecordUnderExtras (fun _ => x) g = encodeRecordUnderExtras (fun _ => x) g₀ := by
    unfold encodeRecordUnderExtras; rw [hsess]
  rw [hEq]; exact reachPqFor_encodeRecordX_length_le_1209331 hR

theorem reachPq_encodeRecord_le_1209331_of_eq {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSession W me x g₀) (hsess : g₀.session = g.session) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ 1209331 :=
  reachPqFor_encodeRecord_le_1209331_of_eq (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hsess

private theorem mkSlice_clone_ofGenerator :
    ∀ (mks : List MessageKeyGenerator),
      (∀ mk ∈ mks, mk.seed.length = 32) →
      (∀ pm ∈ mks.map ProtoMessageKeyData.ofGenerator, ProtoMessageKeyCloneBounded pm) ∧
      amortizedMkSliceClonePhys (mks.map ProtoMessageKeyData.ofGenerator) = 2048 * mks.length ∧
      amortizedMkSliceCloneSlots (mks.map ProtoMessageKeyData.ofGenerator) = mks.length
  | [], _ => ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | mk :: rest, hseed => by
    obtain ⟨ih_b, ih_p, ih_s⟩ := mkSlice_clone_ofGenerator rest (fun x hx => hseed x (List.mem_cons_of_mem _ hx))
    have hs32 : mk.seed.length = 32 := hseed mk (List.mem_cons_self ..)
    refine ⟨?_, ?_, ?_⟩
    · intro pm hpm; rw [List.map_cons, List.mem_cons] at hpm; rcases hpm with rfl | hpm
      · unfold ProtoMessageKeyCloneBounded ProtoMessageKeyData.ofGenerator MAX_MALLOC_REQ; simp [hs32]
      · exact ih_b pm hpm
    · simp only [List.map_cons, amortizedMkSliceClonePhys, ih_p, List.length_cons,
        amortizedMkClonePhys, amortizedVecClonePhys, ProtoMessageKeyData.ofGenerator,
        List.length_nil, hs32, show ¬ (32 = 0) by decide, show 32 ≤ 64 by decide, ↓reduceIte]; omega
    · simp only [List.map_cons, amortizedMkSliceCloneSlots, ih_s, List.length_cons,
        amortizedMkCloneSlots, amortizedVecCloneSlots, ProtoMessageKeyData.ofGenerator,
        List.length_nil, hs32, show ¬ (32 = 0) by decide, show 32 ≤ 64 by decide, ↓reduceIte]; omega

private theorem recvChain_clone_bounds (rc : ReceiverChain)
    (h1 : rc.senderRatchetKey.serialize.length = 33)
    (h2 : ∀ ck, rc.chainKey = some ck → (keyToBytes32 ck.key).length = 32)
    (h3 : rc.messageKeys.length ≤ maxMessageKeys)
    (h4 : ∀ mk ∈ rc.messageKeys, mk.seed.length = 32) :
    ProtoChainCloneBounded (.ofReceiverChain rc) ∧
    amortizedProtoChainClonePhys (.ofReceiverChain rc) ≤ 5650608 ∧
    amortizedProtoChainCloneSlots (.ofReceiverChain rc) ≤ 2192 := by
  obtain ⟨hmk_b, hmk_p, hmk_s⟩ := mkSlice_clone_ofGenerator rc.messageKeys h4
  have hm_max : maxMessageKeys = 2000 := rfl
  have hm32 : mallocPhysCost 32 = 132608 := by decide
  have hm33 : mallocPhysCost 33 = 132656 := by decide
  have hv_sl : ∀ bs, vecU8CloneSlotsCost bs ≤ 64 := fun bs => by
    unfold vecU8CloneSlotsCost; split <;> [exact Nat.zero_le _; exact mallocSlotsCost_le_const _]
  refine ⟨?_, ?_, ?_⟩
  · unfold ProtoChainCloneBounded ProtoChainData.ofReceiverChain; dsimp only
    refine ⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; simp, ?_,
      by rw [List.length_map]; unfold MAX_MALLOC_REQ; omega, hmk_b⟩
    cases hck : rc.chainKey <;> [trivial; (dsimp only [Option.map, ProtoChainKeyData.ofChainKey]; rw [h2 _ hck]; decide)]
  · unfold amortizedProtoChainClonePhys ProtoChainData.ofReceiverChain; dsimp only
    have hp_srk : vecU8ClonePhysCost rc.senderRatchetKey.serialize = 132656 := by
      unfold vecU8ClonePhysCost; rw [h1]; simp [hm33]
    have hp_priv : vecU8ClonePhysCost [] = 0 := rfl
    have hp_ck : optChainKeyClonePhysCost (rc.chainKey.map .ofChainKey) ≤ 132608 := by
      cases hck : rc.chainKey <;> [exact Nat.zero_le _;
        (dsimp only [Option.map, optChainKeyClonePhysCost, ProtoChainKeyData.ofChainKey];
         unfold vecU8ClonePhysCost; rw [h2 _ hck]; simp [hm32])]
    have hp_mks : amortizedVecMkClonePhys (rc.messageKeys.map .ofGenerator) ≤ 5385344 := by
      unfold amortizedVecMkClonePhys; rw [List.length_map, hmk_p]
      split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear (104 * rc.messageKeys.length); omega)]
    omega
  · unfold amortizedProtoChainCloneSlots ProtoChainData.ofReceiverChain; dsimp only
    have hs_ck : optChainKeyCloneSlotsCost (rc.chainKey.map .ofChainKey) ≤ 64 := by
      cases rc.chainKey <;> [exact Nat.zero_le _; exact hv_sl _]
    have hs_mks : amortizedVecMkCloneSlots (rc.messageKeys.map .ofGenerator) ≤ 2064 := by
      unfold amortizedVecMkCloneSlots; rw [List.length_map, hmk_s]
      split <;> [exact Nat.zero_le _; (have := mallocSlotsCost_le_const (104 * rc.messageKeys.length); omega)]
    have := hv_sl rc.senderRatchetKey.serialize; have : vecU8CloneSlotsCost [] = 0 := rfl; omega

private theorem recvChains_slice_clone :
    ∀ (rcs : List ReceiverChain),
      (∀ rc ∈ rcs, rc.senderRatchetKey.serialize.length = 33 ∧
        (∀ ck, rc.chainKey = some ck → (keyToBytes32 ck.key).length = 32) ∧
        rc.messageKeys.length ≤ maxMessageKeys ∧ (∀ mk ∈ rc.messageKeys, mk.seed.length = 32)) →
      (∀ ch ∈ rcs.map ProtoChainData.ofReceiverChain, ProtoChainCloneBounded ch) ∧
      amortizedChainSliceClonePhys (rcs.map ProtoChainData.ofReceiverChain) ≤ 5650608 * rcs.length ∧
      amortizedChainSliceCloneSlots (rcs.map ProtoChainData.ofReceiverChain) ≤ 2192 * rcs.length
  | [], _ => ⟨(fun _ h => nomatch h), Nat.zero_le _, Nat.zero_le _⟩
  | rc :: rest, hinv => by
    obtain ⟨ih_b, ih_p, ih_s⟩ := recvChains_slice_clone rest (fun x hx => hinv x (List.mem_cons_of_mem _ hx))
    obtain ⟨h1, h2, h3, h4⟩ := hinv rc (List.mem_cons_self ..)
    obtain ⟨hb, hp, hs⟩ := recvChain_clone_bounds rc h1 h2 h3 h4
    refine ⟨fun ch hch => by rw [List.map_cons, List.mem_cons] at hch; exact hch.elim (· ▸ hb) (ih_b ch),
      by simp only [List.map_cons, amortizedChainSliceClonePhys, List.length_cons]; omega,
      by simp only [List.map_cons, amortizedChainSliceCloneSlots, List.length_cons]; omega⟩

theorem reachPqFor_session_clone_bounds {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧ sd.pqRatchetState.length ≤ 286196 ∧
    sd.localIdentityPublic.length = 33 ∧ sd.remoteIdentityPublic.length = 33 ∧
    ¬ sd.remoteIdentityPublic.isEmpty ∧ sd.receiverChains.length ≤ 5 ∧
    (∀ ch ∈ sd.receiverChains, ch.messageKeys.length ≤ 2000) ∧
    x.pending.timestamp = 0#64 ∧ x.localRegistrationId = me.regId ∧
    x.aliceBaseKey.length = 33 ∧ x.pending.baseKey.serialize = x.aliceBaseKey ∧
    (∀ k, x.kyber = some k → k.ciphertext.length = 1569) := by
  dsimp only
  have hsd_eq : ProtoSessionData.ofSession (pqSessionOf x g) =
      ProtoSessionData.ofSession (pqSessionOf x g₀) := by unfold ProtoSessionData.ofSession pqSessionOf; rw [hsess]
  rw [hsd_eq]
  have inv := reachPqFor_invCli hR
  have hpq_sd : (ProtoSessionData.ofSession (pqSessionOf x g₀)).pqRatchetState.length ≤ 286196 :=
    reachPqFor_pqLength_le_286196 hR
  set sd := ProtoSessionData.ofSession (pqSessionOf x g₀)
  obtain ⟨rem, hrem⟩ := inv.remoteIdentity_some
  have hrem_len : sd.remoteIdentityPublic.length = 33 := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; exact inv.remoteIdentity_len rem hrem
  have hloc_len : sd.localIdentityPublic.length = 33 := inv.localIdentity_len
  have hrk_len : sd.rootKey.length = 32 := inv.rootKey_len
  have habk_len : sd.aliceBaseKey.length = 33 := inv.aliceBaseKey_len
  have hm32 : mallocPhysCost 32 = 132608 := by decide
  have hm33 : mallocPhysCost 33 = 132656 := by decide
  have hm1569 : mallocPhysCost 1569 = 206384 := by decide
  obtain ⟨hrc_b, hrc_p, hrc_s⟩ := recvChains_slice_clone g₀.session.receiverChains inv.receiverChains_inv
  have hrc_len5 : g₀.session.receiverChains.length ≤ 5 := inv.receiverChains_len
  have hv_sl : ∀ bs, vecU8CloneSlotsCost bs ≤ 64 := fun bs => by
    unfold vecU8CloneSlotsCost; split <;> [exact Nat.zero_le _; exact mallocSlotsCost_le_const _]
  have hsc : (match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) ∧
      amortizedOptChainClonePhys sd.senderChain ≤ 397872 ∧ amortizedOptChainCloneSlots sd.senderChain ≤ 192 := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
    cases hsc0 : g₀.session.senderChain with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some sc =>
      obtain ⟨hl1, hl2, hl3⟩ := inv.senderChain_inv sc hsc0
      dsimp only [Option.map, ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey,
        ProtoChainCloneBounded, amortizedOptChainClonePhys, amortizedProtoChainClonePhys,
        amortizedOptChainCloneSlots, amortizedProtoChainCloneSlots,
        optChainKeyClonePhysCost, optChainKeyCloneSlotsCost, amortizedVecMkClonePhys, amortizedVecMkCloneSlots]
      have : vecU8ClonePhysCost sc.ratchetKey.publicKey.serialize = 132656 := by unfold vecU8ClonePhysCost; rw [hl1]; simp [hm33]
      have : vecU8ClonePhysCost sc.ratchetKey.privateKey.bytes.toList = 132608 := by unfold vecU8ClonePhysCost; rw [hl2]; simp [hm32]
      have : vecU8ClonePhysCost (keyToBytes32 sc.chainKey.key) = 132608 := by unfold vecU8ClonePhysCost; rw [hl3]; simp [hm32]
      have := hv_sl sc.ratchetKey.publicKey.serialize; have := hv_sl sc.ratchetKey.privateKey.bytes.toList
      have := hv_sl (keyToBytes32 sc.chainKey.key)
      refine ⟨⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega,
        by unfold MAX_MALLOC_REQ; simp, fun _ h => nomatch h⟩,
        by simp only [List.length_nil, ↓reduceIte]; omega, by simp only [List.length_nil, ↓reduceIte]; omega⟩
  have hppk : (match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) ∧
      optPendingPreKeyClonePhysCost sd.pendingPreKey ≤ 132656 ∧ optPendingPreKeyCloneSlotsCost sd.pendingPreKey ≤ 64 := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; split_ifs
    · dsimp only [Option.map, ProtoPendingPreKeyData.ofModel, optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost]
      have hl := inv.pending_baseKey_len
      have : vecU8ClonePhysCost x.pending.baseKey.serialize = 132656 := by unfold vecU8ClonePhysCost; rw [hl]; simp [hm33]
      exact ⟨by unfold MAX_MALLOC_REQ; omega, by omega, hv_sl _⟩
    · exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
  have hpkpk : (match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
      optPendingKyberClonePhysCost sd.pendingKyberPreKey ≤ 206384 ∧ optPendingKyberCloneSlotsCost sd.pendingKyberPreKey ≤ 64 := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; split_ifs
    · cases hky : x.kyber with
      | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
      | some ky =>
        dsimp only [Option.map, ProtoPendingKyberData.ofModel, optPendingKyberClonePhysCost, optPendingKyberCloneSlotsCost]
        have hl := inv.kyber_ciphertext_len ky hky
        have : vecU8ClonePhysCost ky.ciphertext = 206384 := by unfold vecU8ClonePhysCost; rw [hl]; simp [hm1569]
        exact ⟨by unfold MAX_MALLOC_REQ; omega, by omega, hv_sl _⟩
    · exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega,
    hsc.1, by dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [List.length_map]; unfold MAX_MALLOC_REQ; omega,
    hrc_b, hppk.1, hpkpk.1, by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega⟩, ?_, ?_,
    hpq_sd, hloc_len, hrem_len, fun he => by rw [List.isEmpty_iff] at he; rw [he] at hrem_len; simp at hrem_len,
    by dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [List.length_map]; exact hrc_len5,
    fun ch hch => by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf] at hch; rw [List.mem_map] at hch
      rcases hch with ⟨rc, hrc, rfl⟩; dsimp only [ProtoChainData.ofReceiverChain]; rw [List.length_map]
      exact (inv.receiverChains_inv rc hrc).2.2.1,
    inv.pending_timestamp_eq, inv.localRegistrationId_eq, inv.aliceBaseKey_len,
    inv.pending_baseKey_serialize, inv.kyber_ciphertext_len⟩
  · unfold amortizedSessionClonePhysCost
    have : vecU8ClonePhysCost sd.localIdentityPublic = 132656 := by unfold vecU8ClonePhysCost; rw [hloc_len]; simp [hm33]
    have : vecU8ClonePhysCost sd.remoteIdentityPublic = 132656 := by unfold vecU8ClonePhysCost; rw [hrem_len]; simp [hm33]
    have : vecU8ClonePhysCost sd.rootKey = 132608 := by unfold vecU8ClonePhysCost; rw [hrk_len]; simp [hm32]
    have : vecU8ClonePhysCost sd.aliceBaseKey = 132656 := by unfold vecU8ClonePhysCost; rw [habk_len]; simp [hm33]
    have : vecU8ClonePhysCost sd.pqRatchetState ≤ 1367540 := by
      unfold vecU8ClonePhysCost; split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear sd.pqRatchetState.length; omega)]
    have : amortizedVecChainClonePhys sd.receiverChains ≤ 29334904 := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; unfold amortizedVecChainClonePhys; rw [List.length_map]
      split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear (104 * g₀.session.receiverChains.length); omega)]
    have := hsc.2.1; have := hppk.2.1; have := hpkpk.2.1; omega
  · unfold amortizedSessionCloneSlotsCost
    have : amortizedVecChainCloneSlots sd.receiverChains ≤ 11024 := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; unfold amortizedVecChainCloneSlots; rw [List.length_map]
      split <;> [exact Nat.zero_le _; (have := mallocSlotsCost_le_const (104 * g₀.session.receiverChains.length); omega)]
    have := hv_sl sd.localIdentityPublic; have := hv_sl sd.remoteIdentityPublic; have := hv_sl sd.rootKey
    have := hv_sl sd.aliceBaseKey; have := hv_sl sd.pqRatchetState
    have := hsc.2.2; have := hppk.2.2; have := hpkpk.2.2; omega

theorem reachPq_session_clone_bounds {W : PEParams} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSession W me x g₀) (hsess : g₀.session = g.session) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧ sd.pqRatchetState.length ≤ 286196 ∧
    sd.localIdentityPublic.length = 33 ∧ sd.remoteIdentityPublic.length = 33 ∧
    ¬ sd.remoteIdentityPublic.isEmpty ∧ sd.receiverChains.length ≤ 5 ∧
    (∀ ch ∈ sd.receiverChains, ch.messageKeys.length ≤ 2000) ∧
    x.pending.timestamp = 0#64 ∧ x.localRegistrationId = me.regId ∧
    x.aliceBaseKey.length = 33 ∧ x.pending.baseKey.serialize = x.aliceBaseKey ∧
    (∀ k, x.kyber = some k → k.ciphertext.length = 1569) :=
  reachPqFor_session_clone_bounds (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hsess

end LibsignalBinary.Proofs.Cli.MainBridge3
