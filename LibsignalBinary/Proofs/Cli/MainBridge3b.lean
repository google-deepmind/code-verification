/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.RecordCodecs.RoundTrip
import LibsignalBinary.Proofs.Runtime.Utf8Core

/-!
# CLI `Stores` Evaluators & Store Commits (`fsView` ↔ `filesOf`) Bridge (`Cli.MainBridge3b`)

Proves `StoresDefs` ↔ `ExtDepsStoresLayout` alignment, pure `Stores` directory/record evaluation
equations (`storesEval_pqInputsFor`, `evalMarkKyberUsed_pqInputsFor`, and legacy `.A/.B`
corollaries), and `CommitStoresValid` & `fsView` ↔ `filesOf` commit theorems
(`commit_stores_core_for`, `commit_peer_session_fsView_for`, and legacy corollaries) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge3b

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open Carbon (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey GhostState)
open CryptoVerification.LibsignalProtoCodec (decodeKey encodeKey encodeBytesField)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  PreKeyRecord SignedPreKeyRecord KyberPreKeyRecord encodeProto3BytesField
)
open CryptoVerification.E2E (
  PEParams PreKeyMessageFields RecordExtras
  djbKey kyberKey keyPairOf partyAddressName encodeRecordUnderExtras
)
open CryptoVerification.SignalSession (
  Address Cmd PqKyberKey PqParty PqxdhPartyInSpecDomain
  stdioPaths partyDirs bundleDir fileCapBytes cliProcessInputs fsView
  addressFile identityKeyPairFile registrationIdFile coinsFile
  identityFile sessionFile signedPreKeyFile oneTimePreKeyFile
  oneTimeKyberPreKeyFile lastResortKyberPreKeyFile baseKeysFile
  partyAddress textBytes le32 signedRecordBytes oneTimeRecordBytes kyberRecordBytes baseKeysBytes
  encodeDir pqInputs markKyberUsed filesOf
)
open LibsignalBinary.Proofs.Runtime.Defs (utf8Validate utf8ValidateAux)
open LibsignalBinary.Proofs.Runtime.Utf8Core (utf8ValidateAux_step_ascii)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes StoresState)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  baseKeysSuffixBytes lastResortKyberDirBytes
  hasChunk37 evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
  evalGetSignedPreKey evalGetPreKey evalGetKyberPreKey evalMarkKyberUsed
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitStoresValid commitStoresEntries)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress?)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress ValidAddressPair addrOfParty encodeDirFor pqInputsFor PqxdhPartyInSpecDomainFor
  validCliAddress_partyAddress validAddressPair_partyAddress addrOfParty_partyAddress
  encodeDirFor_partyAddress pqInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validCliAddress_text_ascii cStringOfBytes_validCliName cStringOfBytes_validCliAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  ext_pathBytes_eq cStringOfBytes_decimalBytes cStringOfBytes_pathBytes cStringOfBytes_static
  normalizePath_pair validComp_toString_u32 validComp_baseKeys_u32 validComp_storeDirs
  revLookup revLookup_append isFileQueryPathB filesOf_eq_of_flat
  storesChangesToFiles StoresCommitBounded commitStoresValid_and_fsView
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  validCliAddress_of_pair validComp_validCliName_mb validComp_validCliAddressText_mb
  addressTextBytes_validCliAddress parseCliAddress_validCliAddress
  validStoreKey_validCliName validStoreKey_validCliAddr
  normalizePath_encodeDir_paths normalizePath_encodeDirFor_paths
  flatTwoTierFiles_encodeDirFor flatTwoTierFiles_pqInputsFor
  revLookup_eq_none_of_forall revLookup_sec_root revLookup_sec_ne baseKeysBytes_length
)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirGetOpt_pqInputsFor)

/-! ## 1. `StoresDefs` ↔ `ExtDepsStoresLayout` Alignment & Pure `Stores` Evaluators -/

theorem ext_dirEffectivePath_eq (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.dirEffectivePath d n = StoresDefs.dirEffectivePath d n := by
  unfold ExtDepsStoresLayout.dirEffectivePath StoresDefs.dirEffectivePath; rw [ext_pathBytes_eq]

theorem ext_dirValidRead_nil (entries : FsPath → Option FsEntry) (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.DirValidRead entries d [] n = StoresDefs.DirValidRead entries d [] n := by
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead
    ExtDepsStoresLayout.dirLookup StoresDefs.dirLookup
  rw [ext_dirEffectivePath_eq]

theorem ext_dirGetOpt_nil (entries : FsPath → Option FsEntry) (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.dirGetOpt entries d [] n = StoresDefs.dirGetOpt entries d [] n := by
  unfold ExtDepsStoresLayout.dirGetOpt StoresDefs.dirGetOpt
    ExtDepsStoresLayout.dirLookup StoresDefs.dirLookup
  rw [ext_dirEffectivePath_eq]
  cases entries (normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath d n))) <;> rfl

private theorem ext_spkDecodeSteps_eq :
    ∀ (fuel : Nat) (rec : SignedPreKeyRecordStructure) (bs : List (BitVec 8)),
      ExtDepsStoresLayout.spkDecodeSteps fuel rec bs = StoresDefs.spkDecodeSteps fuel rec bs
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | fuel + 1, rec, b :: rest => by
    unfold ExtDepsStoresLayout.spkDecodeSteps StoresDefs.spkDecodeSteps
    cases decodeKey (b :: rest) with
    | none => rfl
    | some tw =>
      rcases tw with ⟨⟨tag, wt⟩, r1⟩; dsimp only
      cases SignedPreKeyRecordStructure.mergeField rec tag wt r1 with
      | none => rfl
      | some rn => exact congrArg (1 + ·) (ext_spkDecodeSteps_eq fuel rn.1 rn.2)

theorem ext_spkFileBounded_nil (entries : FsPath → Option FsEntry) (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.SpkFileBounded entries d [] n ↔ StoresDefs.SpkFileBounded entries d [] n := by
  unfold ExtDepsStoresLayout.SpkFileBounded StoresDefs.SpkFileBounded
  simp only [ext_dirGetOpt_nil, ext_spkDecodeSteps_eq]

private theorem proto3Bytes2_ne_nil {bs : List (BitVec 8)} (h : bs ≠ []) :
    encodeProto3BytesField 2 bs ≠ [] := by
  unfold encodeProto3BytesField; simp only [h, ↓reduceIte]
  have hk : encodeKey 2 .lengthDelimited = [18#8] := rfl
  unfold encodeBytesField; dsimp only; rw [hk]; simp

theorem spkEncode_ne_nil {m : SignedPreKeyRecordStructure} (hpub : m.publicKey ≠ []) :
    m.encode ≠ [] := by
  unfold SignedPreKeyRecordStructure.encode; intro he
  exact proto3Bytes2_ne_nil hpub
    (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2

theorem preKeyEncode_ne_nil {m : PreKeyRecordStructure} (hpub : m.publicKey ≠ []) :
    m.encode ≠ [] := by
  unfold PreKeyRecordStructure.encode; intro he
  exact proto3Bytes2_ne_nil hpub (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2

theorem leBytes32_eq_le32 (x : BitVec 32) : leBytes32 x = le32 x := rfl

private theorem chunk37_beq {s1 s2 : BitVec 32} {b1 b2 : List.Vector (BitVec 8) 32} :
    (le32 s1 ++ djbKey b1 == le32 s2 ++ djbKey b2) = decide ((s1, b1) = (s2, b2)) := by
  by_cases h : (s1, b1) = (s2, b2)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]; intro he
    obtain ⟨hs, hb⟩ := List.append_inj he (rfl : (le32 s1).length = (le32 s2).length)
    have hr : ∀ x : BitVec 32, Spec.readU32LE (le32 x) = some x :=
      fun x => congrArg some (Carbon.Pure.word32OfBytesLE_leBytes32 x)
    have hs_eq : s1 = s2 := by
      have hsp := congrArg Spec.readU32LE hs; rw [hr, hr, Option.some.injEq] at hsp; exact hsp
    have hb_eq : b1 = b2 := by unfold djbKey at hb; injection hb with _ htl; exact Subtype.ext htl
    exact h (Prod.ext hs_eq hb_eq)

theorem hasChunk37_baseKeysBytes (seen : List (BitVec 32 × List.Vector (BitVec 8) 32))
    (sid : BitVec 32) (bk : List.Vector (BitVec 8) 32) :
    hasChunk37 (baseKeysBytes seen) (le32 sid ++ djbKey bk) = decide ((sid, bk) ∈ seen) := by
  induction seen with
  | nil => unfold baseKeysBytes hasChunk37; simp
  | cons sb rest ih =>
    rcases sb with ⟨s, b⟩
    have h37 : (le32 s ++ djbKey b).length = 37 := by
      rw [List.length_append, show (le32 s).length = 4 from rfl]
      unfold djbKey; rw [List.length_cons, List.Vector.toList_length]
    have hbs : baseKeysBytes ((s, b) :: rest) = (le32 s ++ djbKey b) ++ baseKeysBytes rest := rfl
    rw [hbs]; conv_lhs => unfold hasChunk37
    have hne : (le32 s ++ djbKey b) ++ baseKeysBytes rest ≠ [] := by unfold le32; simp
    cases hcons : (le32 s ++ djbKey b) ++ baseKeysBytes rest with
    | nil => exact absurd hcons hne
    | cons hd tl =>
      dsimp only
      have hlen_ge : ¬ ((hd :: tl).length < 37) := by rw [← hcons, List.length_append, h37]; omega
      simp only [hlen_ge, ↓reduceDIte]
      rw [← hcons, List.take_left' h37, List.drop_left' h37, chunk37_beq, ih]
      by_cases heq : (sid, bk) = (s, b)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have hne' : (s, b) ≠ (sid, bk) := Ne.symm heq; simp [heq, hne']

private theorem utf8ValidateAux_ascii : ∀ (bs : List (BitVec 8)) (idx : Nat),
    (∀ b ∈ bs, b.toNat < 0x80) → utf8ValidateAux idx bs = none
  | [], _, _ => by unfold utf8ValidateAux; rfl
  | b :: rest, idx, h => by
    rw [utf8ValidateAux_step_ascii (h b (List.mem_cons_self ..))]
    exact utf8ValidateAux_ascii rest (idx + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem storesEval_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
    let myAddr := addrOfParty aA aB st.party
    let peerAddr := addrOfParty aA aB st.party.other
    resolveOwnAddress? entries [] = some (bytesOfString myAddr.name, BitVec.ofNat 8 myAddr.device) ∧
    evalGetIdentityKeyPair entries [] =
      some (⟨(keyPairOf W.C st.me.idPriv).publicKey⟩, (keyPairOf W.C st.me.idPriv).privateKey) ∧
    evalGetLocalRegId entries [] = some st.me.regId ∧
    evalPeerIdentity entries [] (bytesOfString peerAddr.name) =
      some st.peerId ∧
    (∀ id : BitVec 32,
      evalGetSignedPreKey entries [] id =
        (List.lookup id st.signed).map fun k =>
          ⟨id, djbKey (keyPairOf W.C k.priv).publicKey.bytes,
           k.priv.toList, k.sig.toList, k.timestamp⟩) ∧
    (∀ id : BitVec 32,
      evalGetPreKey entries [] id =
        match List.lookup id st.oneTime with
        | some (some sk) =>
          some ⟨⟨id, djbKey (keyPairOf W.C sk).publicKey.bytes, sk.toList⟩⟩
        | _ => none) ∧
    (∀ id : BitVec 32,
      evalGetKyberPreKey entries [] [] id =
        (match List.lookup id st.kyberOneTime with
         | some (some k) => some k
         | _ => Option.map Prod.fst (List.lookup id st.kyberLastResort)).map fun (k : PqKyberKey) =>
          ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩) := by
  dsimp only
  have hd := dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f
  have hdec_ik : ∀ k : IdentityKey, ExtDepsProtocolLayout.decodeIdentityKey k.serialize = .ok k :=
    CryptoVerification.RecordCodecs.decodeIdentityKey_serialize
  have hdjb_lt : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length < 2 ^ 64 :=
    fun v => by unfold djbKey; rw [List.length_cons, List.Vector.toList_length]; decide
  have hkyb_lt : ∀ v : List.Vector (BitVec 8) 1568, (kyberKey v).length < 2 ^ 64 :=
    fun v => by unfold kyberKey; rw [List.length_cons, List.Vector.toList_length]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold resolveOwnAddress?; rw [hd.1]; dsimp only
    have hme := validCliAddress_of_pair hpair st.party
    have hasc : ∀ b ∈ bytesOfString (addrOfParty aA aB st.party).text, b.toNat < 0x80 := by
      intro b hb; unfold bytesOfString at hb; rw [List.mem_map] at hb
      rcases hb with ⟨c, hc, rfl⟩
      have hlt := (validCliAddress_text_ascii hme c hc).2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
    unfold utf8Validate
    rw [utf8ValidateAux_ascii _ 0 hasc, parseCliAddress_validCliAddress hme]
  · unfold evalGetIdentityKeyPair ExtDepsStoresLayout.tryFromIdentityKeyPair
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.idKeyPairFileBytes =
      StoresDefs.idKeyPairFileBytes from rfl, hd.2.1]; dsimp only
    let ikpS : IdentityKeyPairStructure :=
      ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩
    rw [IdentityKeyPairStructure.decode_encode ikpS (hdjb_lt _)
      (by show st.me.idPriv.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]
    dsimp only [ikpS, bind, Except.bind, pure, Except.pure]
    have hser_ik : djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes =
        (⟨(keyPairOf W.C st.me.idPriv).publicKey⟩ : IdentityKey).serialize := rfl
    rw [hser_ik, hdec_ik ⟨(keyPairOf W.C st.me.idPriv).publicKey⟩]; dsimp only
    unfold ExtDepsStoresLayout.deserializePrivateKey
    have hpriv_len : st.me.idPriv.toList.length = 32 := List.Vector.toList_length _
    simp only [hpriv_len, ↓reduceDIte, Except.toOption]
    have hvec : (⟨st.me.idPriv.toList, hpriv_len⟩ : List.Vector (BitVec 8) 32) = st.me.idPriv :=
      Subtype.ext rfl
    rw [hvec]; rfl
  · unfold evalGetLocalRegId
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.regIdFileBytes =
      StoresDefs.regIdFileBytes from rfl, hd.2.2.1]
    exact congrArg some (Carbon.Pure.word32OfBytesLE_leBytes32 st.me.regId)
  · unfold evalPeerIdentity
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.identitiesDirBytes =
      StoresDefs.identitiesDirBytes from rfl, hd.2.2.2.1]
    cases st.peerId with
    | none => rfl
    | some k =>
      dsimp only
      have hne : k.serialize ≠ [] := by unfold IdentityKey.serialize PublicKey.serialize; simp
      cases hk : k.serialize with
      | nil => exact absurd hk hne
      | cons b rest => dsimp only; rw [← hk, hdec_ik k]; rfl
  · intro id; unfold evalGetSignedPreKey
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.signedPreKeysDirBytes =
      StoresDefs.signedPreKeysDirBytes from rfl, hd.2.2.2.2.2.1 id]
    cases List.lookup id st.signed with
    | none => rfl
    | some k =>
      dsimp only
      have hne : signedRecordBytes W.C id k ≠ [] := spkEncode_ne_nil (by unfold djbKey; simp)
      cases hs : signedRecordBytes W.C id k with
      | nil => exact absurd hs hne
      | cons b rest =>
        dsimp only; rw [← hs]; unfold signedRecordBytes SignedPreKeyRecord.deserialize
        rw [SignedPreKeyRecordStructure.decode_encode _ (hdjb_lt _)
          (by show k.priv.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)
          (by show k.sig.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]; rfl
  · intro id; unfold evalGetPreKey
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimePreKeysDirBytes =
      StoresDefs.oneTimePreKeysDirBytes from rfl, hd.2.2.2.2.2.2.1 id]
    rcases List.lookup id st.oneTime with _ | _ | sk
    · rfl
    · rfl
    · dsimp only
      have hne : oneTimeRecordBytes W.C id sk ≠ [] := preKeyEncode_ne_nil (by unfold djbKey; simp)
      cases hs : oneTimeRecordBytes W.C id sk with
      | nil => exact absurd hs hne
      | cons b rest =>
        dsimp only; rw [← hs]; unfold oneTimeRecordBytes PreKeyRecord.deserialize
        rw [PreKeyRecordStructure.decode_encode _ (hdjb_lt _)
          (by show sk.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]; rfl
  · intro id; unfold evalGetKyberPreKey; dsimp only
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimeKyberDirBytes =
      StoresDefs.oneTimeKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.1 id]
    have hdes : ∀ k : PqKyberKey,
        kyberRecordBytes id k ≠ [] ∧
        KyberPreKeyRecord.deserialize (kyberRecordBytes id k) =
          .ok ⟨⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩⟩ := fun k => by
      refine ⟨spkEncode_ne_nil (by unfold kyberKey; simp), ?_⟩
      unfold kyberRecordBytes KyberPreKeyRecord.deserialize
      rw [SignedPreKeyRecordStructure.decode_encode _ (hkyb_lt _)
        (by show (0x08#8 :: k.sec.toList).length < 2 ^ 64; rw [List.length_cons, List.Vector.toList_length]; decide)
        (by show k.sig.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]
    have hlr_eval :
        (match ExtDepsStoresLayout.dirGetOpt
            (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
            lastResortKyberDirBytes [] (decimalBytes id.toNat) with
         | none | some [] => none
         | some bs => (KyberPreKeyRecord.deserialize bs).toOption.map (·.signedPreKey)) =
        (Option.map Prod.fst (List.lookup id st.kyberLastResort)).map fun (k : PqKyberKey) =>
          ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩ := by
      rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.lastResortKyberDirBytes =
        StoresDefs.lastResortKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.2.1 id]
      rcases List.lookup id st.kyberLastResort with _ | ⟨klr, _⟩
      · rfl
      · dsimp only; obtain ⟨hne, hok⟩ := hdes klr
        cases hs : kyberRecordBytes id klr with
        | nil => exact absurd hs hne
        | cons b rest => dsimp only; rw [← hs, hok]; rfl
    rcases List.lookup id st.kyberOneTime with _ | _ | k
    · exact hlr_eval
    · exact hlr_eval
    · dsimp only; obtain ⟨hne, hok⟩ := hdes k
      cases hs : kyberRecordBytes id k with
      | nil => exact absurd hs hne
      | cons b rest => dsimp only; rw [← hs, hok]; rfl

theorem storesEval_pqInputs {W : PEParams} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hdom : PqxdhPartyInSpecDomain W st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let entries := (initFsState (cliProcessInputs (pqInputs W st cmd extra coins stdin))).entries
    resolveOwnAddress? entries [] = some (bytesOfString (partyAddressName st.party), 1#8) ∧
    evalGetIdentityKeyPair entries [] =
      some (⟨(keyPairOf W.C st.me.idPriv).publicKey⟩, (keyPairOf W.C st.me.idPriv).privateKey) ∧
    evalGetLocalRegId entries [] = some st.me.regId ∧
    evalPeerIdentity entries [] (bytesOfString (partyAddressName st.party.other)) =
      some st.peerId ∧
    (∀ id : BitVec 32,
      evalGetSignedPreKey entries [] id =
        (List.lookup id st.signed).map fun k =>
          ⟨id, djbKey (keyPairOf W.C k.priv).publicKey.bytes,
           k.priv.toList, k.sig.toList, k.timestamp⟩) ∧
    (∀ id : BitVec 32,
      evalGetPreKey entries [] id =
        match List.lookup id st.oneTime with
        | some (some sk) =>
          some ⟨⟨id, djbKey (keyPairOf W.C sk).publicKey.bytes, sk.toList⟩⟩
        | _ => none) ∧
    (∀ id : BitVec 32,
      evalGetKyberPreKey entries [] [] id =
        (match List.lookup id st.kyberOneTime with
         | some (some k) => some k
         | _ => Option.map Prod.fst (List.lookup id st.kyberLastResort)).map fun (k : PqKyberKey) =>
          ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩) := by
  have h := storesEval_pqInputsFor (W := W) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := st) (cmd := cmd) (extra := extra) (coins := coins) (stdin := stdin)
    validAddressPair_partyAddress (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
    hextra_d hextra_f
  have hme_n : (addrOfParty (partyAddress .A) (partyAddress .B) st.party).name =
      partyAddressName st.party := by cases st.party <;> rfl
  have hme_d : BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) st.party).device =
      1#8 := by cases st.party <;> rfl
  have hpe_n : (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).name =
      partyAddressName st.party.other := by cases st.party <;> rfl
  simpa only [pqInputsFor_partyAddress, hme_n, hme_d, hpe_n] using h

theorem evalMarkKyberUsed_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) (m : PreKeyMessageFields)
    (hhas_kpk : (match List.lookup m.kpkId st.kyberOneTime with
      | some (some k) => some k
      | _ => Option.map Prod.fst (List.lookup m.kpkId st.kyberLastResort)).isSome = true) :
    let entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
    let res := evalMarkKyberUsed entries [] [] m.kpkId m.spkId ⟨m.baseKey⟩
    match markKyberUsed st m with
    | none => res.1 = false
    | some _ =>
      res.1 = true ∧
      ((∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
          res.2 = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
       ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          res.2 = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
            baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))]))) := by
  dsimp only
  have hd := dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f
  set entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
  by_cases hhas_ot : ∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k)
  · rcases hhas_ot with ⟨k, hkot⟩
    have hmk : (markKyberUsed st m).isSome = true := by unfold markKyberUsed; rw [hkot]; rfl
    have hres : evalMarkKyberUsed entries [] [] m.kpkId m.spkId ⟨m.baseKey⟩ =
        (true, [(decimalBytes m.kpkId.toNat, [])], []) := by
      unfold evalMarkKyberUsed; dsimp only
      rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimeKyberDirBytes =
        StoresDefs.oneTimeKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.1 m.kpkId, hkot]; dsimp only
      have hne : kyberRecordBytes m.kpkId k ≠ [] := spkEncode_ne_nil (by unfold kyberKey; simp)
      cases hs : kyberRecordBytes m.kpkId k with
      | nil => exact absurd hs hne
      | cons b rest => rfl
    cases hm : markKyberUsed st m with
    | none => rw [hm] at hmk; cases hmk
    | some _ => rw [hres]; exact ⟨rfl, Or.inl ⟨k, hkot, rfl⟩⟩
  · have hnot : ∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k) := fun k hk => hhas_ot ⟨k, hk⟩
    have hd_ot : ExtDepsStoresLayout.dirGetOpt entries ExtDepsStoresLayout.oneTimeKyberDirBytes []
        (decimalBytes m.kpkId.toNat) = some [] := by
      rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimeKyberDirBytes =
        StoresDefs.oneTimeKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.1 m.kpkId]
      rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;>
        [rfl; rfl; exact absurd hlk (hnot k)]
    have hlr_ex : ∃ klr seen, List.lookup m.kpkId st.kyberLastResort = some (klr, seen) := by
      rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k
      · rw [hlk] at hhas_kpk
        rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨klr, seen⟩ <;>
          [simp [hlr] at hhas_kpk; exact ⟨klr, seen, rfl⟩]
      · rw [hlk] at hhas_kpk
        rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨klr, seen⟩ <;>
          [simp [hlr] at hhas_kpk; exact ⟨klr, seen, rfl⟩]
      · exact absurd hlk (hnot k)
    rcases hlr_ex with ⟨klr, seen, hlr⟩
    have hmk_eq : markKyberUsed st m =
        if 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
        else some { st with kyberLastResort := st.kyberLastResort.map fun (i, k, s) =>
          if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) } := by
      unfold markKyberUsed
      rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;>
        [rw [hlr]; rw [hlr]; exact absurd hlk (hnot k)]
    rw [hmk_eq]
    unfold evalMarkKyberUsed; dsimp only; rw [hd_ot]; dsimp only
    rw [ext_dirGetOpt_nil,
      show ExtDepsStoresLayout.lastResortKyberDirBytes = StoresDefs.lastResortKyberDirBytes from rfl,
      show ExtDepsStoresLayout.baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes from rfl,
      hd.2.2.2.2.2.2.2.2.2 m.kpkId, hlr]; dsimp only
    by_cases hcap : 37 * seen.length ≤ fileCapBytes
    · have hgt : ¬ (37 * seen.length > fileCapBytes) := by omega
      have hmod : ((baseKeysBytes seen).length % 37 != 0) = false := by rw [baseKeysBytes_length]; simp
      have hused : leBytes32 m.spkId ++ (⟨m.baseKey⟩ : PublicKey).serialize =
          le32 m.spkId ++ djbKey m.baseKey := by rw [leBytes32_eq_le32]; rfl
      simp only [hcap, ↓reduceIte, hgt, false_or, hmod, Bool.false_eq_true,
        hused, hasChunk37_baseKeysBytes]
      by_cases hmem : (m.spkId, m.baseKey) ∈ seen
      · simp [hmem]
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
        have happ : baseKeysBytes seen ++ (le32 m.spkId ++ djbKey m.baseKey) =
            baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]) := by
          unfold baseKeysBytes; rw [List.map_append, List.flatten_append]; simp
        rw [happ]; exact ⟨trivial, Or.inr ⟨hnot, klr, seen, rfl, hcap, hmem, rfl⟩⟩
    · have hgt : 37 * seen.length > fileCapBytes := by omega
      simp [hcap, hgt]

theorem evalMarkKyberUsed_pqInputs {W : PEParams} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hdom : PqxdhPartyInSpecDomain W st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) (m : PreKeyMessageFields)
    (hhas_kpk : (match List.lookup m.kpkId st.kyberOneTime with
      | some (some k) => some k
      | _ => Option.map Prod.fst (List.lookup m.kpkId st.kyberLastResort)).isSome = true) :
    let entries := (initFsState (cliProcessInputs (pqInputs W st cmd extra coins stdin))).entries
    let res := evalMarkKyberUsed entries [] [] m.kpkId m.spkId ⟨m.baseKey⟩
    match markKyberUsed st m with
    | none => res.1 = false
    | some _ =>
      res.1 = true ∧
      ((∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
          res.2 = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
       ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          res.2 = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
            baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))]))) := by
  have h := evalMarkKyberUsed_pqInputsFor (W := W) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := st) (cmd := cmd) (extra := extra) (coins := coins) (stdin := stdin)
    validAddressPair_partyAddress (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
    hextra_d hextra_f m hhas_kpk
  simpa only [pqInputsFor_partyAddress] using h

/-! ## 2. `CommitStoresValid` & `fsView` ↔ `filesOf` Core Commit Theorem -/

private theorem opt_or_idem_right {α : Type} (a b : Option α) : (a.or b).or b = a.or b := by
  cases a <;> cases b <;> rfl

theorem norm_store_paths_for {peer : Address} (hpeer : ValidCliAddress peer) (id : BitVec 32) :
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.identitiesDirBytes
      (bytesOfString peer.name))) = ["identities", peer.name] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.sessionsDirBytes
      (addressTextBytes (bytesOfString peer.name) (BitVec.ofNat 8 peer.device)))) =
      ["sessions", peer.text] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.oneTimePreKeysDirBytes
      (decimalBytes id.toNat))) = ["one-time-pre-keys", toString id.toNat] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.oneTimeKyberDirBytes
      (decimalBytes id.toNat))) = ["one-time-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.lastResortKyberDirBytes
      (decimalBytes id.toNat ++ baseKeysSuffixBytes))) =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  have hs := cStringOfBytes_static
  obtain ⟨vd_id, vd_se, _, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.1, cStringOfBytes_validCliName hpeer]
    exact normalizePath_pair vd_id (validComp_validCliName_mb hpeer)
  · show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _
    rw [addressTextBytes_validCliAddress hpeer, cStringOfBytes_pathBytes, hs.2.2.2.2.2.1,
      cStringOfBytes_validCliAddress hpeer]
    exact normalizePath_pair vd_se (validComp_validCliAddressText_mb hpeer)
  · show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
    exact normalizePath_pair vd_op (validComp_toString_u32 id)
  · show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]
    exact normalizePath_pair vd_ko (validComp_toString_u32 id)
  · show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.1,
      MainBridge1.cStringOfBytes_append, cStringOfBytes_decimalBytes,
      show baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes from rfl, hs.2.2.2.2.2.2.2.2.2.2.2.1]
    exact normalizePath_pair vd_kl (validComp_baseKeys_u32 id)

theorem norm_store_paths (other : Party) (id : BitVec 32) :
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.identitiesDirBytes
      (bytesOfString (partyAddressName other)))) = ["identities", partyAddressName other] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.sessionsDirBytes
      (addressTextBytes (bytesOfString (partyAddressName other)) 1#8))) =
      ["sessions", (partyAddress other).text] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.oneTimePreKeysDirBytes
      (decimalBytes id.toNat))) = ["one-time-pre-keys", toString id.toNat] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.oneTimeKyberDirBytes
      (decimalBytes id.toNat))) = ["one-time-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.lastResortKyberDirBytes
      (decimalBytes id.toNat ++ baseKeysSuffixBytes))) =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  have h := norm_store_paths_for (validCliAddress_partyAddress other) id
  have hn : (partyAddress other).name = partyAddressName other := by cases other <;> rfl
  have hd : BitVec.ofNat 8 (partyAddress other).device = 1#8 := by cases other <;> rfl
  simpa only [hn, hd] using h

@[expose] def encSignedList (W : PEParams)
    (xs : List (BitVec 32 × CryptoVerification.SignalSession.PqSignedKey)) :
    List (String × List (BitVec 8)) :=
  xs.map fun x => (signedPreKeyFile x.1, signedRecordBytes W.C x.1 x.2)

@[expose] def encOtList (W : PEParams)
    (xs : List (BitVec 32 × Option (List.Vector (BitVec 8) 32))) :
    List (String × List (BitVec 8)) :=
  xs.map fun x => (oneTimePreKeyFile x.1, x.2.elim [] (oneTimeRecordBytes W.C x.1))

@[expose] def encKotList (xs : List (BitVec 32 × Option PqKyberKey)) :
    List (String × List (BitVec 8)) :=
  xs.map fun x => (oneTimeKyberPreKeyFile x.1, x.2.elim [] (kyberRecordBytes x.1))

@[expose] def encKlrList
    (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32))) :
    List (String × List (BitVec 8)) :=
  (xs.map fun x => [(lastResortKyberPreKeyFile x.1, kyberRecordBytes x.1 x.2.1),
    (baseKeysFile x.1, baseKeysBytes x.2.2)]).flatten

private theorem encodeDirFor_eq_lists (W : PEParams) (aA aB : Address) (st : PqParty) :
    encodeDirFor W aA aB st =
      [(addressFile, textBytes (addrOfParty aA aB st.party).text),
       (identityKeyPairFile, IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
       (registrationIdFile, le32 st.me.regId)] ++
      (match st.peerId with
       | some k => [(identityFile (addrOfParty aA aB st.party.other).name, k.serialize)]
       | none => []) ++
      (match st.session with
       | some (x, g) => [(sessionFile (addrOfParty aA aB st.party.other), encodeRecordUnderExtras (fun _ => x) g)]
       | none => []) ++
      encSignedList W st.signed ++ encOtList W st.oneTime ++
      encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort := by
  unfold encodeDirFor encSignedList encOtList encKotList encKlrList
  dsimp only
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_) rfl
  · congr 1; funext ⟨i, k⟩; cases k <;> rfl
  · congr 1; funext ⟨i, k⟩; cases k <;> rfl

private theorem exists_mem_of_revLookup_some :
    ∀ {l : List (String × List (BitVec 8))} {q : FsPath} {v : List (BitVec 8)},
      revLookup l q = some v → ∃ f ∈ l, normalizePath f.1 = q
  | [], _, _, h => by cases h
  | f :: rest, q, v, h => by
    unfold revLookup at h
    cases hr : revLookup rest q with
    | some w =>
      obtain ⟨g, hg, hq⟩ := exists_mem_of_revLookup_some hr
      exact ⟨g, List.mem_cons_of_mem _ hg, hq⟩
    | none =>
      rw [hr] at h; dsimp only at h
      split at h
      · exact ⟨f, List.mem_cons_self .., ‹_›⟩
      · cases h

private theorem sec_signed (W : PEParams) (xs : List (BitVec 32 × CryptoVerification.SignalSession.PqSignedKey)) :
    ∀ f ∈ encSignedList W xs, ∃ s, normalizePath f.1 = ["signed-pre-keys", s] := by
  intro f hf; unfold encSignedList at hf; rw [List.mem_map] at hf; rcases hf with ⟨⟨i, _⟩, -, rfl⟩
  exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.1⟩

private theorem sec_opk (W : PEParams) (xs : List (BitVec 32 × Option (List.Vector (BitVec 8) 32))) :
    ∀ f ∈ encOtList W xs, ∃ s, normalizePath f.1 = ["one-time-pre-keys", s] := by
  intro f hf; unfold encOtList at hf; rw [List.mem_map] at hf; rcases hf with ⟨⟨i, _⟩, -, rfl⟩
  exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.1⟩

private theorem sec_kot (xs : List (BitVec 32 × Option PqKyberKey)) :
    ∀ f ∈ encKotList xs, ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s] := by
  intro f hf; unfold encKotList at hf; rw [List.mem_map] at hf; rcases hf with ⟨⟨i, _⟩, -, rfl⟩
  exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.2.1⟩

private theorem sec_klr
    (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32))) :
    ∀ f ∈ encKlrList xs, ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s] := by
  intro f hf; unfold encKlrList at hf; rw [List.mem_flatten] at hf; rcases hf with ⟨subL, hsubL, hfin⟩
  rw [List.mem_map] at hsubL; rcases hsubL with ⟨⟨i, _, _⟩, -, rfl⟩
  have hpi := normalizePath_encodeDir_paths .A i
  rcases List.mem_cons.mp hfin with rfl | hfin2
  · exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.1⟩
  · rw [List.mem_singleton] at hfin2; subst hfin2; exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.2⟩

theorem commit_stores_core_for {pi : ProcessInputs}
    {W : PEParams} {aA aB : Address} {st st_mid : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins : List (BitVec 8)}
    {cOt cLr cOpk : List (List (BitVec 8) × List (BitVec 8))}
    {idA : IdentityKey} {x' : RecordExtras} {g' : GhostState (List (BitVec 8))}
    {serBs : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdirs : pi.dirs = partyDirs ++ (match cmd with | .init _ dir => [dir] | _ => []))
    (hfiles : pi.files = encodeDirFor W aA aB st ++ extra ++ [(coinsFile, coins)])
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE)
    (hmid_hdr : st_mid.party = st.party ∧ st_mid.me = st.me ∧ st_mid.signed = st.signed)
    (hkot_bnd : cOt.length ≤ 1 ∧ ∀ kv ∈ cOt, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hklr_bnd : cLr.length ≤ 1 ∧ ∀ kv ∈ cLr, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hopk_bnd : cOpk.length ≤ 1 ∧ ∀ kv ∈ cOpk, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hkot_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt,
      ∃ sub, normalizePath f.1 = ["one-time-kyber-pre-keys", sub])
    (hklr_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr,
      ∃ sub, normalizePath f.1 = ["last-resort-kyber-pre-keys", sub])
    (hopk_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk,
      ∃ sub, normalizePath f.1 = ["one-time-pre-keys", sub])
    (hopk_rev : ∀ q, revLookup (encOtList W st_mid.oneTime) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) q).or
        (revLookup (encOtList W st.oneTime) q))
    (hkyb_rev : ∀ q, revLookup (encKotList st_mid.kyberOneTime ++ encKlrList st_mid.kyberLastResort) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt ++
          MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) q).or
        (revLookup (encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort) q)) :
    let peerAddr := addrOfParty aA aB st.party.other
    let stStores : StoresState := {
      identityOwn := [], signed := [], pubDir := []
      identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)]
      kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk
      sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
    let st_new : PqParty := { st_mid with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs ∧
    (∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } q =
        filesOf (pi.files ++ encodeDirFor W aA aB st_new) q) ∧
    (serBs = encodeRecordUnderExtras (fun _ => x') g' →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
        filesOf (pi.files ++ encodeDirFor W aA aB st_new)) := by
  dsimp only
  set peerAddr := addrOfParty aA aB st.party.other
  set stStores : StoresState := {
    identityOwn := [], signed := [], pubDir := []
    identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)]
    kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk
    sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
  set st_new : PqParty := { st_mid with peerId := some idA, session := some (x', g') }
  have hpeer : ValidCliAddress peerAddr := validCliAddress_of_pair hpair st.party.other
  have hflat : MainBridge1.FlatTwoTierFiles pi.files := by
    rw [hfiles]; exact flatTwoTierFiles_pqInputsFor W hpair st cmd hextra_f coins []
  have hbnd : StoresCommitBounded stStores := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, hkot_bnd.2, hklr_bnd.2, hopk_bnd.2, ?_⟩
    · unfold MainExecDefs.totalStoresEntries; dsimp only [stStores]
      have := hkot_bnd.1; have := hklr_bnd.1; have := hopk_bnd.1
      simp only [List.length_singleton, List.length_nil]; omega
    · intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_validCliName hpeer, by unfold PublicKey.serialize FS_SAFE_MAX_FILESIZE; simp⟩
    · intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_validCliAddr hpeer, hser_len⟩
  obtain ⟨hcv, hflat_ch, hfs⟩ := commitStoresValid_and_fsView hdirs hextra_d hflat hbnd
  have hflat_rhs := MainBridge1.flatTwoTierFiles_append hflat (flatTwoTierFiles_encodeDirFor W hpair st_new)
  have hflat_lhs := MainBridge1.flatTwoTierFiles_append hflat hflat_ch
  obtain ⟨hn_id, hn_se, _, _, _⟩ := norm_store_paths_for hpeer 0#32
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  have hch_sec : ∀ f ∈ storesChangesToFiles stStores,
      ∃ sec ∈ ["identities", "sessions", "one-time-pre-keys",
        "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"], ∃ sub,
      normalizePath f.1 = [sec, sub] := by
    intro f hf; unfold storesChangesToFiles at hf; dsimp only [stStores] at hf
    simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.nil_append,
      List.append_nil, List.mem_append] at hf
    rcases hf with (((hf1 | hf2) | hf3) | hf4) | hf5
    · simp at hf1; subst hf1; exact ⟨"identities", by decide, _, hn_id⟩
    · obtain ⟨sub, h⟩ := hkot_sec f hf2; exact ⟨"one-time-kyber-pre-keys", by decide, sub, h⟩
    · obtain ⟨sub, h⟩ := hklr_sec f hf3; exact ⟨"last-resort-kyber-pre-keys", by decide, sub, h⟩
    · obtain ⟨sub, h⟩ := hopk_sec f hf4; exact ⟨"one-time-pre-keys", by decide, sub, h⟩
    · simp at hf5; subst hf5; exact ⟨"sessions", by decide, _, hn_se⟩
  have hse_at : fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs := by
    rw [hfs, filesOf_eq_of_flat hflat_lhs (sessionFile peerAddr), hp0.2.2.2.2.2.1]
    have hns : ["sessions", peerAddr.text] ∉ stdioPaths.map normalizePath := fun hm => by
      have hhd : ∀ q ∈ stdioPaths.map normalizePath, q.head? ≠ some "sessions" := by decide
      exact hhd _ hm rfl
    have hfq : isFileQueryPathB ["sessions", peerAddr.text] = true :=
      (MainBridge1.isFileQueryPathB_iff _).mpr
        ⟨by simp, fun d _ he => by simp at he, fun _ he => by injection he with h1 _; revert h1; decide⟩
    simp only [hns, ↓reduceIte, hfq, revLookup_append]
    unfold storesChangesToFiles; dsimp only [stStores]
    simp [revLookup_append, MainBridge1.dirChangesToFiles, revLookup, hn_se]
  have hpointwise : ∀ p : String,
      (normalizePath p ≠ ["sessions", peerAddr.text] ∨
        serBs = encodeRecordUnderExtras (fun _ => x') g') →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } p =
        filesOf (pi.files ++ encodeDirFor W aA aB st_new) p := by
    intro p hcond
    rw [hfs, filesOf_eq_of_flat hflat_lhs p, filesOf_eq_of_flat hflat_rhs p]
    by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
    · simp [hstd]
    · simp only [hstd, ↓reduceIte]
      by_cases hfq : isFileQueryPathB (normalizePath p) = true
      · simp only [hfq, ↓reduceIte, revLookup_append]
        set q := normalizePath p
        by_cases hq_cb : q = ["coins"] ∨ ∃ sub, q = ["bundle", sub]
        · have hc1 : revLookup (storesChangesToFiles stStores) q = none :=
            revLookup_eq_none_of_forall fun f hf => by
              obtain ⟨sec, hsec, sub, hfn⟩ := hch_sec f hf; rw [hfn]
              rcases hq_cb with hqc | ⟨_, hqb⟩
              · rw [hqc]; simp
              · rw [hqb]; intro he; injection he with h1 _; subst h1; revert hsec; decide
          have hc2 : revLookup (encodeDirFor W aA aB st_new) q = none := by
            rw [encodeDirFor_eq_lists]; dsimp only [st_new]; rw [hmid_hdr.1]
            repeat rw [revLookup_append]
            rcases hq_cb with hqc | ⟨bsub, hqb⟩
            · rw [hqc, revLookup_sec_root (sec_klr _), revLookup_sec_root (sec_kot _),
                revLookup_sec_root (sec_opk W _), revLookup_sec_root (sec_signed W _)]
              simp [revLookup, peerAddr, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1]
            · rw [hqb, revLookup_sec_ne "bundle" (sec_klr _) (by decide),
                revLookup_sec_ne "bundle" (sec_kot _) (by decide),
                revLookup_sec_ne "bundle" (sec_opk W _) (by decide),
                revLookup_sec_ne "bundle" (sec_signed W _) (by decide)]
              simp [revLookup, peerAddr, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1]
          rw [hc1, hc2]
        · have hinp_rev : revLookup pi.files q = revLookup (encodeDirFor W aA aB st) q := by
            rw [hfiles]
            have hco : revLookup [(coinsFile, coins)] q = none :=
              revLookup_eq_none_of_forall fun f hf => by
                rw [List.mem_singleton] at hf; subst hf; rw [hp0.2.2.2.1]
                exact fun he => hq_cb (Or.inl he.symm)
            have hex : revLookup extra q = none :=
              revLookup_eq_none_of_forall fun f hf => by
                obtain ⟨sub, hfn⟩ := (hextra_f f hf).1; rw [hfn]
                exact fun he => hq_cb (Or.inr ⟨sub, he.symm⟩)
            rw [revLookup_append, revLookup_append, hco, hex, Option.none_or, Option.none_or]
          rw [hinp_rev]
          suffices hsec_eq : revLookup (encodeDirFor W aA aB st_new) q =
              (revLookup (storesChangesToFiles stStores) q).or (revLookup (encodeDirFor W aA aB st) q) by
            rw [hsec_eq, opt_or_idem_right]
          rw [encodeDirFor_eq_lists W aA aB st_new, encodeDirFor_eq_lists W aA aB st]
          unfold storesChangesToFiles; dsimp only [st_new, stStores]
          rw [hmid_hdr.1, hmid_hdr.2.1, hmid_hdr.2.2]
          have hnil1 : MainBridge1.dirChangesToFiles [] [] = [] := rfl
          have hnil2 : MainBridge1.dirChangesToFiles StoresDefs.signedPreKeysDirBytes [] = [] := rfl
          have hnil3 : MainBridge1.dirChangesToFiles MainExecDefs.pubDirBytes [] = [] := rfl
          rw [hnil1, hnil2, hnil3, List.nil_append, List.append_nil, List.append_nil]
          have hgrp : ∀ a b c d e f g : List (String × List (BitVec 8)),
              a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c ++ d ++ e) ++ (f ++ g) := by
            intros; simp [List.append_assoc]
          rw [hgrp, hgrp]
          rw [revLookup_append (_ ++ _ ++ _ ++ _ ++ _) (_ ++ _), hkyb_rev q]
          rw [revLookup_append (_ ++ _ ++ _ ++ _) _, hopk_rev q]
          repeat rw [revLookup_append]
          have htail_miss : ∀ sec0 sub0, sec0 ∈ ["identities", "sessions"] →
              revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt) [sec0, sub0] = none ∧
              revLookup (MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) [sec0, sub0] = none ∧
              revLookup (encKotList st.kyberOneTime) [sec0, sub0] = none ∧
              revLookup (encKlrList st.kyberLastResort) [sec0, sub0] = none ∧
              revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) [sec0, sub0] = none ∧
              revLookup (encOtList W st.oneTime) [sec0, sub0] = none ∧
              revLookup (encSignedList W st.signed) [sec0, sub0] = none := by
            intro sec0 sub0 hsec0
            have hn_ko : "one-time-kyber-pre-keys" ≠ sec0 := by intro h; subst h; revert hsec0; decide
            have hn_kl : "last-resort-kyber-pre-keys" ≠ sec0 := by intro h; subst h; revert hsec0; decide
            have hn_op : "one-time-pre-keys" ≠ sec0 := by intro h; subst h; revert hsec0; decide
            have hn_sg : "signed-pre-keys" ≠ sec0 := by intro h; subst h; revert hsec0; decide
            exact ⟨revLookup_sec_ne sec0 hkot_sec hn_ko, revLookup_sec_ne sec0 hklr_sec hn_kl,
              revLookup_sec_ne sec0 (sec_kot _) hn_ko, revLookup_sec_ne sec0 (sec_klr _) hn_kl,
              revLookup_sec_ne sec0 hopk_sec hn_op, revLookup_sec_ne sec0 (sec_opk W _) hn_op,
              revLookup_sec_ne sec0 (sec_signed W _) hn_sg⟩
          by_cases hq_se : q = ["sessions", peerAddr.text]
          · rcases hcond with hne_se | rfl
            · exact absurd hq_se hne_se
            · rw [hq_se]
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ :=
                htail_miss "sessions" peerAddr.text (by decide)
              rw [m1, m2, m3, m4, m5, m6, m7]
              simp [MainBridge1.dirChangesToFiles, revLookup, peerAddr, hn_se, hp0.2.2.2.2.2.1]
          · by_cases hq_id : q = ["identities", peerAddr.name]
            · rw [hq_id]
              obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ :=
                htail_miss "identities" peerAddr.name (by decide)
              rw [m1, m2, m3, m4, m5, m6, m7]
              simp [MainBridge1.dirChangesToFiles, revLookup, IdentityKey.serialize, peerAddr,
                hn_id, hn_se, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1]
            · have hp_n1 : revLookup [(identityFile peerAddr.name, idA.serialize)] q = none := by
                simp [revLookup, hp0.2.2.2.2.1, Ne.symm hq_id]
              have hp_n2 : revLookup [(sessionFile peerAddr,
                  encodeRecordUnderExtras (fun _ => x') g')] q = none := by
                simp [revLookup, hp0.2.2.2.2.2.1, Ne.symm hq_se]
              have hp_o1 : revLookup (match st.peerId with
                  | some k => [(identityFile peerAddr.name, k.serialize)]
                  | none => []) q = none := by
                cases st.peerId <;> simp [revLookup, hp0.2.2.2.2.1, Ne.symm hq_id]
              have hp_o2 : revLookup (match st.session with
                  | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
                  | none => []) q = none := by
                cases st.session with
                | none => rfl
                | some xg => rcases xg with ⟨x, g⟩; simp [revLookup, hp0.2.2.2.2.2.1, Ne.symm hq_se]
              have hch_id : revLookup (MainBridge1.dirChangesToFiles StoresDefs.identitiesDirBytes
                  [(bytesOfString peerAddr.name, idA.publicKey.serialize)]) q = none := by
                simp [MainBridge1.dirChangesToFiles, revLookup, hn_id, Ne.symm hq_id]
              have hch_se : revLookup (MainBridge1.dirChangesToFiles StoresDefs.sessionsDirBytes
                  [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)]) q = none := by
                simp [MainBridge1.dirChangesToFiles, revLookup, hn_se, Ne.symm hq_se]
              dsimp only [peerAddr] at hp_n1 hp_n2 hp_o1 hp_o2
              rw [hp_n1, hp_n2, hp_o1, hp_o2, hch_id, hch_se]
              cases h_copk : revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) q with
              | none => simp only [Option.none_or, Option.or_none, Option.or_assoc]
              | some v =>
                obtain ⟨f, hf, hfq⟩ := exists_mem_of_revLookup_some h_copk
                obtain ⟨sub, hsub⟩ := hopk_sec f hf
                have hq_op : q = ["one-time-pre-keys", sub] := hfq.symm.trans hsub
                rw [hq_op, revLookup_sec_ne "one-time-pre-keys" hklr_sec (by decide),
                  revLookup_sec_ne "one-time-pre-keys" hkot_sec (by decide),
                  revLookup_sec_ne "one-time-pre-keys" (sec_klr _) (by decide),
                  revLookup_sec_ne "one-time-pre-keys" (sec_kot _) (by decide)]
                simp only [Option.none_or, Option.or_none, Option.some_or]
      · simp only [Bool.not_eq_true] at hfq; simp [hfq]
  exact ⟨hcv, hse_at,
    fun p hne => hpointwise p (Or.inl (by rwa [hp0.2.2.2.2.2.1] at hne)),
    fun hser => funext fun p => hpointwise p (Or.inr hser)⟩

theorem commit_stores_core {pi : ProcessInputs}
    {W : PEParams} {st st_mid : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins : List (BitVec 8)}
    {cOt cLr cOpk : List (List (BitVec 8) × List (BitVec 8))}
    {idA : IdentityKey} {x' : RecordExtras} {g' : GhostState (List (BitVec 8))}
    {serBs : List (BitVec 8)}
    (hdirs : pi.dirs = partyDirs ++ (match cmd with | .init _ dir => [dir] | _ => []))
    (hfiles : pi.files = encodeDir W st ++ extra ++ [(coinsFile, coins)])
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE)
    (hmid_hdr : st_mid.party = st.party ∧ st_mid.me = st.me ∧ st_mid.signed = st.signed)
    (hkot_bnd : cOt.length ≤ 1 ∧ ∀ kv ∈ cOt, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hklr_bnd : cLr.length ≤ 1 ∧ ∀ kv ∈ cLr, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hopk_bnd : cOpk.length ≤ 1 ∧ ∀ kv ∈ cOpk, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hkot_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt,
      ∃ sub, normalizePath f.1 = ["one-time-kyber-pre-keys", sub])
    (hklr_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr,
      ∃ sub, normalizePath f.1 = ["last-resort-kyber-pre-keys", sub])
    (hopk_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk,
      ∃ sub, normalizePath f.1 = ["one-time-pre-keys", sub])
    (hopk_rev : ∀ q, revLookup (encOtList W st_mid.oneTime) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) q).or
        (revLookup (encOtList W st.oneTime) q))
    (hkyb_rev : ∀ q, revLookup (encKotList st_mid.kyberOneTime ++ encKlrList st_mid.kyberLastResort) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt ++
          MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) q).or
        (revLookup (encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort) q)) :
    let stStores : StoresState := {
      identityOwn := [], signed := [], pubDir := []
      identityPeers := [(bytesOfString (partyAddressName st.party.other), idA.publicKey.serialize)]
      kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk
      sessions := [(addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8, serBs)] }
    let st_new : PqParty := { st_mid with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile (partyAddress st.party.other)) = some serBs ∧
    (∀ q, normalizePath q ≠ normalizePath (sessionFile (partyAddress st.party.other)) →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } q =
        filesOf (pi.files ++ encodeDir W st_new) q) ∧
    (serBs = encodeRecordUnderExtras (fun _ => x') g' →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
        filesOf (pi.files ++ encodeDir W st_new)) := by
  have hfiles' : pi.files = encodeDirFor W (partyAddress .A) (partyAddress .B) st ++ extra ++
      [(coinsFile, coins)] := by rwa [encodeDirFor_partyAddress]
  have h := commit_stores_core_for (idA := idA) (x' := x') (g' := g')
    validAddressPair_partyAddress hdirs hfiles' hextra_d hextra_f
    hser_len hmid_hdr hkot_bnd hklr_bnd hopk_bnd hkot_sec hklr_sec hopk_sec hopk_rev hkyb_rev
  have hpe_a : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
      partyAddress st.party.other := addrOfParty_partyAddress _
  have hpe_n : (partyAddress st.party.other).name = partyAddressName st.party.other := by
    cases st.party <;> rfl
  have hpe_d : BitVec.ofNat 8 (partyAddress st.party.other).device = 1#8 := by
    cases st.party <;> rfl
  simpa only [hpe_a, hpe_n, hpe_d, encodeDirFor_partyAddress] using h

theorem commit_peer_session_fsView_for {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (idA : IdentityKey) (x' : RecordExtras) (g' : GhostState (List (BitVec 8)))
    (hrec_len : (encodeRecordUnderExtras (fun _ => x') g').length ≤ FS_SAFE_MAX_FILESIZE) :
    let inp := pqInputsFor W aA aB st cmd extra coins stdin
    let pi := cliProcessInputs inp
    let peerAddr := addrOfParty aA aB st.party.other
    let stStores : StoresState := {
      identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [], oneTime := [], pubDir := []
      identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)]
      sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device),
        encodeRecordUnderExtras (fun _ => x') g')] }
    let st_new : PqParty := { st with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
      filesOf (inp.files ++ encodeDirFor W aA aB st_new) := by
  have hc := commit_stores_core_for (pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))
    (W := W) (aA := aA) (aB := aB) (st := st) (st_mid := st) (cmd := cmd) (extra := extra) (coins := coins)
    (cOt := []) (cLr := []) (cOpk := []) (idA := idA) (x' := x') (g' := g')
    hpair rfl rfl hextra_d hextra_f hrec_len ⟨rfl, rfl, rfl⟩
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩ ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ => rfl) (fun _ => rfl)
  exact ⟨hc.1, hc.2.2.2 rfl⟩

theorem commit_peer_session_fsView {W : PEParams} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (idA : IdentityKey) (x' : RecordExtras) (g' : GhostState (List (BitVec 8)))
    (hrec_len : (encodeRecordUnderExtras (fun _ => x') g').length ≤ FS_SAFE_MAX_FILESIZE) :
    let inp := pqInputs W st cmd extra coins stdin
    let pi := cliProcessInputs inp
    let stStores : StoresState := {
      identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [], oneTime := [], pubDir := []
      identityPeers := [(bytesOfString (partyAddressName st.party.other), idA.publicKey.serialize)]
      sessions := [(addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8,
        encodeRecordUnderExtras (fun _ => x') g')] }
    let st_new : PqParty := { st with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
      filesOf (inp.files ++ encodeDir W st_new) := by
  have h := commit_peer_session_fsView_for (W := W) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := st) (cmd := cmd) (extra := extra) (coins := coins) (stdin := stdin)
    validAddressPair_partyAddress hextra_d hextra_f idA x' g' hrec_len
  have hpe_n : (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).name =
      partyAddressName st.party.other := by cases st.party <;> rfl
  have hpe_d : BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).device =
      1#8 := by cases st.party <;> rfl
  simpa only [pqInputsFor_partyAddress, encodeDirFor_partyAddress, hpe_n, hpe_d] using h

end LibsignalBinary.Proofs.Cli.MainBridge3b
