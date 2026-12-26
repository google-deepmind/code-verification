/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# Sibling `Stores` Vtables, Boxed Futures, & Pure Evaluators (`Cli.ExtDepsStoresLayout`)

Address representation bridges (`CliAddressOwn` ↔ `ProtocolAddressOwn`), `.rodata` trait/future
vtables, pure directory/record evaluators, and `Poll::Ready` / `Box<dyn Future>` ownership
predicates (`rfl`-aligned with `Cli.StoresDefs` and `Cli.StoresSessionPreKey1`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout

open Arm64
open AsmCore (S_IRUSR)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec ValidRelFilePath cStringOfBytes
  fsResolveTargetIno? fsTreePathHasMode
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  sepExists_intro sepExists_elim sepConj_assoc sepConj_mono sepConj_mono_right
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtom ObjDataAtom RODataAtomLoaded
  checkRODataRelocs relocSiteAt roDataAtomLoaded_bounds roDataAtomLoaded_extract_abs64
)
open CryptoGames.LibsignalSession (
  PublicKey PrivateKey IdentityKey SignalProtocolError
)
open CryptoVerification.LibsignalProtoCodec (decodeKey)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
  PreKeyRecord SignedPreKeyRecord KyberPreKeyRecord
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  IdentityKeyAt IdentityKeyPairAt ProtocolAddressOwn
  PreKeyRecordOwn SessionRecordRawOwn
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1
  cliHrmLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes addressTextBytes
  CliAddressOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_34Atom
  lanon_003f00a79e91920624d59726495b7b90_35Atom
  lanon_003f00a79e91920624d59726495b7b90_36Atom
  lanon_003f00a79e91920624d59726495b7b90_37Atom
  lanon_003f00a79e91920624d59726495b7b90_38Atom
  lanon_003f00a79e91920624d59726495b7b90_80Atom
  lanon_003f00a79e91920624d59726495b7b90_81Atom
  lanon_003f00a79e91920624d59726495b7b90_82Atom
  lanon_003f00a79e91920624d59726495b7b90_83Atom
  lanon_003f00a79e91920624d59726495b7b90_84Atom
  lanon_003f00a79e91920624d59726495b7b90_85Atom
  lanon_003f00a79e91920624d59726495b7b90_86Atom
  lanon_003f00a79e91920624d59726495b7b90_87Atom
  lanon_003f00a79e91920624d59726495b7b90_89Atom
  lanon_003f00a79e91920624d59726495b7b90_91Atom
  lanon_003f00a79e91920624d59726495b7b90_92Atom
  lanon_003f00a79e91920624d59726495b7b90_94Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom
  rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom
  rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom
  rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom
)

/-! ## 1. `CliAddressOwn` ↔ `ProtocolAddressOwn` Representation Bridge -/

private def assembleLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

private theorem truncate8_assembleLe32 (b0 b1 b2 b3 : BitVec 8) :
    (assembleLe32 b0 b1 b2 b3).truncate 8 = b0 := by
  unfold assembleLe32
  apply BitVec.eq_of_toNat_eq
  simp
  omega

private theorem leBytes32_assembleLe32 (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (assembleLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  unfold assembleLe32 leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- Converts `CliAddressOwn` (`u8` `DeviceId` + `7` B padding) into `ProtocolAddressOwn` (`u32`
whose low byte `.truncate 8` equals `devId` + `4` B padding). -/
theorem cliAddressOwn_to_protocolAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢
      ∃ₛ dev32 : BitVec 32,
        ⌜dev32.truncate 8 = devId⌝ ∗ ProtocolAddressOwn block ptr dq nameBytes dev32 := by
  unfold CliAddressOwn ProtocolAddressOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hlen⟩
  rcases pad7 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, pad4⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hlen4 : pad4.length = 4 := by simp at hlen; omega
    let dev32 := assembleLe32 devId b1 b2 b3
    refine Entails.trans ?_
      (sepExists_intro (fun d => ⌜d.truncate 8 = devId⌝ ∗
        ∃ₛ p4 : List (BitVec 8),
          ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ p4.length = 4⌝ ∗
          _ ∗ ptsToU32 (ptr + 24#64) dq d ∗ ptsTo (ptr + 28#64) dq p4) dev32)
    apply pure_sepConj_intro_left (truncate8_assembleLe32 devId b1 b2 b3)
    refine Entails.trans ?_
      (sepExists_intro (fun p4 =>
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ p4.length = 4⌝ ∗
        _ ∗ ptsToU32 (ptr + 24#64) dq dev32 ∗ ptsTo (ptr + 28#64) dq p4) pad4)
    apply pure_sepConj_intro_left ⟨hbnd, hlen4⟩
    apply sepConj_mono_right
    have h25 : ptr + 25#64 = (ptr + 24#64) + 1#64 := by bv_omega
    have h28 : ptr + 28#64 = (ptr + 24#64) + 4#64 := by bv_omega
    unfold ptsToU8 ptsToU32
    rw [h25, h28, leBytes32_assembleLe32 devId b1 b2 b3]
    have hb_r : ([b1, b2, b3] : List (BitVec 8)).length + pad4.length ≤ 2 ^ 64 := by
      simp [hlen4]
    have hb_l : ([devId] : List (BitVec 8)).length + ([b1, b2, b3] : List (BitVec 8)).length ≤ 2 ^ 64 := by
      change 1 + 3 ≤ 2 ^ 64; decide
    change (ptsTo (ptr + 24#64) dq [devId] ∗
        ptsTo ((ptr + 24#64) + 1#64) dq ([b1, b2, b3] ++ pad4)) ⊢
      ptsTo (ptr + 24#64) dq ([devId] ++ [b1, b2, b3]) ∗
      ptsTo ((ptr + 24#64) + 4#64) dq pad4
    rw [ptsTo_append hb_r, ptsTo_append hb_l]
    have h1 : BitVec.ofNat 64 ([devId] : List (BitVec 8)).length = 1#64 := rfl
    have h3 : ((ptr + 24#64) + 1#64) + BitVec.ofNat 64 ([b1, b2, b3] : List (BitVec 8)).length =
        (ptr + 24#64) + 4#64 := by
      change ((ptr + 24#64) + 1#64) + 3#64 = (ptr + 24#64) + 4#64; bv_omega
    rw [h1, h3, sepConj_assoc]
    exact Entails.rfl

/-- Inverse conversion returning `ProtocolAddressOwn` back into `CliAddressOwn`. -/
theorem protocolAddressOwn_to_cliAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) :
    ProtocolAddressOwn block ptr dq nameBytes dev32 ⊢
      CliAddressOwn block ptr dq nameBytes (dev32.truncate 8) := by
  unfold ProtocolAddressOwn CliAddressOwn
  apply sepExists_elim; intro pad4
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hlen4⟩
  let pad7 := (leBytes32 dev32).drop 1 ++ pad4
  refine Entails.trans ?_
    (sepExists_intro (fun p7 =>
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ p7.length = 7⌝ ∗
      _ ∗ ptsToU8 (ptr + 24#64) dq (dev32.truncate 8) ∗ ptsTo (ptr + 25#64) dq p7) pad7)
  apply pure_sepConj_intro_left ⟨hbnd, by simp [pad7, leBytes32, hlen4]⟩
  apply sepConj_mono_right
  have h25 : ptr + 25#64 = (ptr + 24#64) + 1#64 := by bv_omega
  have h28 : ptr + 28#64 = (ptr + 24#64) + 4#64 := by bv_omega
  unfold ptsToU8 ptsToU32
  rw [h25, h28]
  have hle0 : leBytes32 dev32 = [dev32.truncate 8] ++ (leBytes32 dev32).drop 1 := by
    unfold leBytes32
    simp only [List.drop_succ_cons, List.drop_zero, List.singleton_append, List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    simp
  have hb4 : (leBytes32 dev32).length + pad4.length ≤ 2 ^ 64 := by
    simp [leBytes32, hlen4]
  have hb1 : ([dev32.truncate 8] : List (BitVec 8)).length + pad7.length ≤ 2 ^ 64 := by
    simp [pad7, leBytes32, hlen4]
  have hl4 : BitVec.ofNat 64 (leBytes32 dev32).length = 4#64 := rfl
  have hl1 : BitVec.ofNat 64 ([dev32.truncate 8] : List (BitVec 8)).length = 1#64 := rfl
  rw [← hl4, ← ptsTo_append hb4, hle0, List.append_assoc]
  change ptsTo (ptr + 24#64) dq ([dev32.truncate 8] ++ pad7) ⊢ _
  rw [ptsTo_append hb1, hl1]
  exact Entails.rfl

/-! ## 2. `Stores` Mangled Symbols, Vtable Atoms, & `.rodata` Vtable Predicates -/

@[expose] def loadSessionSym : String :=
  "_RNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session"
@[expose] def storeSessionSym : String :=
  "_RNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session"
@[expose] def getIdentityKeyPairSym : String :=
  "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair"
@[expose] def getLocalRegistrationIdSym : String :=
  "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id"
@[expose] def saveIdentitySym : String :=
  "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity"
@[expose] def isTrustedIdentitySym : String :=
  "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity"
@[expose] def getIdentitySym : String :=
  "_RNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity"
@[expose] def getSignedPreKeySym : String :=
  "_RNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key"
@[expose] def getPreKeySym : String :=
  "_RNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key"
@[expose] def removePreKeySym : String :=
  "_RNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key"
@[expose] def getKyberPreKeySym : String :=
  "_RNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key"
@[expose] def markKyberPreKeyUsedSym : String :=
  "_RNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used"

abbrev sessionStoreVtAtom := lanon_003f00a79e91920624d59726495b7b90_34Atom
abbrev identityStoreVtAtom := lanon_003f00a79e91920624d59726495b7b90_35Atom
abbrev preKeyStoreVtAtom := lanon_003f00a79e91920624d59726495b7b90_36Atom
abbrev signedPreKeyStoreVtAtom := lanon_003f00a79e91920624d59726495b7b90_37Atom
abbrev kyberPreKeyStoreVtAtom := lanon_003f00a79e91920624d59726495b7b90_38Atom

abbrev cliDropGlueGetIdentityClosureAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtBI_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0EBKAtom

abbrev getIdentityFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_80Atom
abbrev saveIdentityFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_81Atom
abbrev isTrustedIdentityFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_82Atom
abbrev getIdentityKeyPairFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_83Atom
abbrev getLocalRegistrationIdFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_84Atom
abbrev loadSessionFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_85Atom
abbrev storeSessionFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_86Atom
abbrev getSignedPreKeyFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_87Atom
abbrev getPreKeyFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_89Atom
abbrev removePreKeyFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_91Atom
abbrev getKyberPreKeyFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_92Atom
abbrev markKyberPreKeyUsedFutVtAtom := lanon_003f00a79e91920624d59726495b7b90_94Atom

abbrev getIdentityPollAtom := rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom
abbrev saveIdentityPollAtom := rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom
abbrev isTrustedIdentityPollAtom := rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom
abbrev getIdentityKeyPairPollAtom := rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom
abbrev getLocalRegistrationIdPollAtom := rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom
abbrev loadSessionPollAtom := rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom
abbrev storeSessionPollAtom := rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom
abbrev getSignedPreKeyPollAtom := rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom
abbrev getPreKeyPollAtom := rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom
abbrev removePreKeyPollAtom := rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom
abbrev getKyberPreKeyPollAtom := rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom
abbrev markKyberPreKeyUsedPollAtom := rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom

/-- `rfl`-aligned with `StoresSessionPreKey1.DynFutureVtableLoaded`. -/
@[expose] def DynFutureVtableLoaded (pl : LinkPlacement) (vtAtom : ObjDataAtom)
    (pollAtom : CodeAtom) (futSize : Nat) : SepProp :=
  let vtAddr := pl.atomAddr vtAtom.id
  ⌜vtAddr.toNat % 8 = 0 ∧ vtAddr.toNat + 32 ≤ 2 ^ 48⌝ ∗
  ptsToU64 vtAddr .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
  ptsToU64 (vtAddr + 0x08#64) .discarded (BitVec.ofNat 64 futSize) ∗
  ptsToU64 (vtAddr + 0x10#64) .discarded 8#64 ∗
  ptsToU64 (vtAddr + 0x18#64) .discarded (pl.atomAddr pollAtom.id)

/-- `rfl`-aligned with `StoresDrop1.noopRetSpec`. -/
@[expose] def noopRetSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames noopRetSpec

/-- Trait vtable `.rodata` alignment, 48-bit bounds, and method pointers (`34Atom..38Atom`). -/
@[expose] def StoresTraitVtablesLoaded (pl : LinkPlacement) : SepProp :=
  let vt34 := pl.atomAddr sessionStoreVtAtom.id
  let vt35 := pl.atomAddr identityStoreVtAtom.id
  let vt36 := pl.atomAddr preKeyStoreVtAtom.id
  let vt37 := pl.atomAddr signedPreKeyStoreVtAtom.id
  let vt38 := pl.atomAddr kyberPreKeyStoreVtAtom.id
  ⌜vt34.toNat % 8 = 0 ∧ vt34.toNat + 40 ≤ 2 ^ 48 ∧
    vt35.toNat % 8 = 0 ∧ vt35.toNat + 64 ≤ 2 ^ 48 ∧
    vt36.toNat % 8 = 0 ∧ vt36.toNat + 48 ≤ 2 ^ 48 ∧
    vt37.toNat % 8 = 0 ∧ vt37.toNat + 40 ≤ 2 ^ 48 ∧
    vt38.toNat % 8 = 0 ∧ vt38.toNat + 48 ≤ 2 ^ 48⌝ ∗
  ptsToU64 (vt34 + 0x18#64) .discarded (pl.symAddr loadSessionSym) ∗
  ptsToU64 (vt34 + 0x20#64) .discarded (pl.symAddr storeSessionSym) ∗
  ptsToU64 (vt35 + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym) ∗
  ptsToU64 (vt35 + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym) ∗
  ptsToU64 (vt35 + 0x28#64) .discarded (pl.symAddr saveIdentitySym) ∗
  ptsToU64 (vt35 + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) ∗
  ptsToU64 (vt35 + 0x38#64) .discarded (pl.symAddr getIdentitySym) ∗
  ptsToU64 (vt36 + 0x18#64) .discarded (pl.symAddr getPreKeySym) ∗
  ptsToU64 (vt36 + 0x28#64) .discarded (pl.symAddr removePreKeySym) ∗
  ptsToU64 (vt37 + 0x18#64) .discarded (pl.symAddr getSignedPreKeySym) ∗
  ptsToU64 (vt38 + 0x18#64) .discarded (pl.symAddr getKyberPreKeySym) ∗
  ptsToU64 (vt38 + 0x28#64) .discarded (pl.symAddr markKyberPreKeyUsedSym)

private theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx]
    (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  (Entails.of_eq (pers_dup ctx)).trans (sepConj_mono ha hb)

private theorem rodata_reloc_sym64 (pl : LinkPlacement) (vtAtom : ObjDataAtom)
    (off : Nat) (sym : String)
    (hok : checkRODataRelocs vtAtom = true := by decide)
    (hrel : relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom pl ⊢
      ptsToU64 (pl.atomAddr vtAtom.id + BitVec.ofNat 64 off) .discarded (pl.symAddr sym) := by
  have h := roDataAtomLoaded_extract_abs64 vtAtom pl off (.sym sym false) 0 hok hrel
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

/-- Extracts all 12 `Stores` trait method vtable slots and bounds from `CliMainCoreLoadedCtx pl`. -/
theorem stores_trait_vtables_of_mainCore_ctx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliMainCoreLoadedCtx pl) :
    ctx ⊢ StoresTraitVtablesLoaded pl := by
  have hmain : ctx ⊢ CliMainDataCtxPart1 pl :=
    Entails.trans hctx (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)
  have h34 : ctx ⊢ RODataAtomLoaded sessionStoreVtAtom pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h35 : ctx ⊢ RODataAtomLoaded identityStoreVtAtom pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h36 : ctx ⊢ RODataAtomLoaded preKeyStoreVtAtom pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h37 : ctx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have h38 : ctx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom pl :=
    Entails.trans hmain (by unfold CliMainDataCtxPart1; sep_cancel)
  have hb34 : ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ :=
    Entails.trans h34 (roDataAtomLoaded_bounds sessionStoreVtAtom pl)
  have hb35 : ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ :=
    Entails.trans h35 (roDataAtomLoaded_bounds identityStoreVtAtom pl)
  have hb36 : ctx ⊢ ⌜(pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ :=
    Entails.trans h36 (roDataAtomLoaded_bounds preKeyStoreVtAtom pl)
  have hb37 : ctx ⊢ ⌜(pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ :=
    Entails.trans h37 (roDataAtomLoaded_bounds signedPreKeyStoreVtAtom pl)
  have hb38 : ctx ⊢ ⌜(pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ :=
    Entails.trans h38 (roDataAtomLoaded_bounds kyberPreKeyStoreVtAtom pl)
  have hbAll := pers_pair hb34 (pers_pair hb35 (pers_pair hb36 (pers_pair hb37 hb38)))
  have hbPure : ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48⌝ := by
    refine Entails.trans hbAll ?_
    apply pure_sepConj_elim_left; intro p1
    apply pure_sepConj_elim_left; intro p2
    apply pure_sepConj_elim_left; intro p3
    apply pure_sepConj_elim_left; intro p4
    apply AtomSep.pure_elim; intro p5
    exact pure_intro ⟨p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2⟩
  unfold StoresTraitVtablesLoaded; dsimp only
  refine pers_pair hbPure ?_
  refine pers_pair (Entails.trans h34 (rodata_reloc_sym64 pl sessionStoreVtAtom 0x18 loadSessionSym)) ?_
  refine pers_pair (Entails.trans h34 (rodata_reloc_sym64 pl sessionStoreVtAtom 0x20 storeSessionSym)) ?_
  refine pers_pair (Entails.trans h35 (rodata_reloc_sym64 pl identityStoreVtAtom 0x18 getIdentityKeyPairSym)) ?_
  refine pers_pair (Entails.trans h35 (rodata_reloc_sym64 pl identityStoreVtAtom 0x20 getLocalRegistrationIdSym)) ?_
  refine pers_pair (Entails.trans h35 (rodata_reloc_sym64 pl identityStoreVtAtom 0x28 saveIdentitySym)) ?_
  refine pers_pair (Entails.trans h35 (rodata_reloc_sym64 pl identityStoreVtAtom 0x30 isTrustedIdentitySym)) ?_
  refine pers_pair (Entails.trans h35 (rodata_reloc_sym64 pl identityStoreVtAtom 0x38 getIdentitySym)) ?_
  refine pers_pair (Entails.trans h36 (rodata_reloc_sym64 pl preKeyStoreVtAtom 0x18 getPreKeySym)) ?_
  refine pers_pair (Entails.trans h36 (rodata_reloc_sym64 pl preKeyStoreVtAtom 0x28 removePreKeySym)) ?_
  refine pers_pair (Entails.trans h37 (rodata_reloc_sym64 pl signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym)) ?_
  refine pers_pair (Entails.trans h38 (rodata_reloc_sym64 pl kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym)) ?_
  exact Entails.trans h38 (rodata_reloc_sym64 pl kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)

/-- Extracts all 12 `Stores` trait method vtable slots and bounds from `CliHrmLoadedCtx pl`. -/
theorem stores_trait_vtables_of_hrm_ctx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ StoresTraitVtablesLoaded pl :=
  stores_trait_vtables_of_mainCore_ctx (cliHrmLoadedCtx_to_mainCore hctx)

/-! ## 3. Pure `Stores` Directory & Record Evaluators (`rfl`-Aligned with `Cli.StoresDefs`) -/

@[expose] def deserializePrivateKey (bs : List (BitVec 8)) : Except SignalProtocolError PrivateKey :=
  if h : bs.length = 32 then .ok ⟨CryptoGames.Ratchet.clampScalar ⟨bs, h⟩⟩
  else .error (.badKeyLength bs.length)

@[expose] def tryFromIdentityKeyPair (bs : List (BitVec 8)) :
    Except SignalProtocolError (IdentityKey × PrivateKey) :=
  match IdentityKeyPairStructure.decode bs with
  | none => .error .invalidProtobufEncoding
  | some s => do
    let ik ← decodeIdentityKey s.publicKey
    let sk ← deserializePrivateKey s.privateKey
    pure (ik, sk)

@[expose] def dirLookup :
    List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) → Option (List (BitVec 8))
  | [], _ => none
  | (k, v) :: rest, name => if k = name then some v else dirLookup rest name

@[expose] def dirUpsert :
    List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) → List (BitVec 8) →
    List (List (BitVec 8) × List (BitVec 8))
  | [], name, val => [(name, val)]
  | (k, v) :: rest, name, val =>
    if k = name then (k, val) :: rest else (k, v) :: dirUpsert rest name val

@[expose] def dirEffectivePath (dirBytes nameBytes : List (BitVec 8)) : List (BitVec 8) :=
  if dirBytes.isEmpty then nameBytes else pathBytes dirBytes nameBytes

@[expose] def DirValidRead (tree : FsTree)
    (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Prop :=
  match dirLookup changed nameBytes with
  | some v => v.length ≤ FILE_CAP
  | none =>
    let eff := dirEffectivePath dirBytes nameBytes
    let norm := normalizePath (cStringOfBytes eff)
    dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
    eff.length < 4096 ∧
    0#8 ∉ eff ∧
    ValidRelFilePath (cStringOfBytes eff) ∧
    match tree.entries norm with
    | none =>
      fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
        (cStringOfBytes eff) (followLast := true)) = some none
    | some (.file _) =>
      fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
        (cStringOfBytes eff) (followLast := true)) = some (tree.lookupName norm) ∧
      fsTreePathHasMode tree norm S_IRUSR = true
    | some .dir | some (.opaqueFile _) | some (.symlink _) | some (.opaqueSymlink _) => False

@[expose] def dirGetOpt (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Option (List (BitVec 8)) :=
  match dirLookup changed nameBytes with
  | some v => some v
  | none =>
    match entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes))) with
    | none => some []
    | some (.file content) => if content.length ≤ FILE_CAP then some content else none
    | some .dir | some (.opaqueFile _) | some (.symlink _) | some (.opaqueSymlink _) => none

@[expose] def hasChunk37 : List (BitVec 8) → List (BitVec 8) → Bool
  | [], _ => false
  | seen, used =>
    if _h : seen.length < 37 then false
    else if seen.take 37 == used then true
    else hasChunk37 (seen.drop 37) used
termination_by seen _ => seen.length
decreasing_by
  have hpos : 0 < seen.length := by cases seen <;> simp_all
  simp; omega

@[expose] def regIdFileBytes : List (BitVec 8) :=
  [0x72#8, 0x65#8, 0x67#8, 0x69#8, 0x73#8, 0x74#8, 0x72#8, 0x61#8,
   0x74#8, 0x69#8, 0x6f#8, 0x6e#8, 0x2d#8, 0x69#8, 0x64#8]
@[expose] def idKeyPairFileBytes : List (BitVec 8) :=
  [0x69#8, 0x64#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8, 0x74#8, 0x79#8,
   0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x2d#8, 0x70#8, 0x61#8, 0x69#8, 0x72#8]
@[expose] def baseKeysSuffixBytes : List (BitVec 8) :=
  [0x2e#8, 0x62#8, 0x61#8, 0x73#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]
@[expose] def identitiesDirBytes : List (BitVec 8) :=
  [0x69#8, 0x64#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8, 0x74#8, 0x69#8, 0x65#8, 0x73#8]
@[expose] def sessionsDirBytes : List (BitVec 8) :=
  [0x73#8, 0x65#8, 0x73#8, 0x73#8, 0x69#8, 0x6f#8, 0x6e#8, 0x73#8]
@[expose] def signedPreKeysDirBytes : List (BitVec 8) :=
  [0x73#8, 0x69#8, 0x67#8, 0x6e#8, 0x65#8, 0x64#8, 0x2d#8, 0x70#8,
   0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]
@[expose] def oneTimePreKeysDirBytes : List (BitVec 8) :=
  [0x6f#8, 0x6e#8, 0x65#8, 0x2d#8, 0x74#8, 0x69#8, 0x6d#8, 0x65#8,
   0x2d#8, 0x70#8, 0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]
@[expose] def oneTimeKyberDirBytes : List (BitVec 8) :=
  [0x6f#8, 0x6e#8, 0x65#8, 0x2d#8, 0x74#8, 0x69#8, 0x6d#8, 0x65#8,
   0x2d#8, 0x6b#8, 0x79#8, 0x62#8, 0x65#8, 0x72#8, 0x2d#8, 0x70#8,
   0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]
@[expose] def lastResortKyberDirBytes : List (BitVec 8) :=
  [0x6c#8, 0x61#8, 0x73#8, 0x74#8, 0x2d#8, 0x72#8, 0x65#8, 0x73#8,
   0x6f#8, 0x72#8, 0x74#8, 0x2d#8, 0x6b#8, 0x79#8, 0x62#8, 0x65#8,
   0x72#8, 0x2d#8, 0x70#8, 0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

@[expose] def evalLoadSession
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)) :=
  match dirGetOpt entries sessionsDirBytes changed (addressTextBytes nameBytes devId) with
  | none => none
  | some [] => some none
  | some bs => (sessDec bs).map some

@[expose] def evalPeerIdentity (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Option (Option IdentityKey) :=
  match dirGetOpt entries identitiesDirBytes changed nameBytes with
  | none => none
  | some [] => some none
  | some bs => (decodeIdentityKey bs).toOption.map some

@[expose] def evalGetIdentityKeyPair (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    Option (IdentityKey × PrivateKey) :=
  match dirGetOpt entries [] changed idKeyPairFileBytes with
  | none => none
  | some bs => (tryFromIdentityKeyPair bs).toOption

@[expose] def evalGetLocalRegId (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) : Option (BitVec 32) :=
  match dirGetOpt entries [] changed regIdFileBytes with
  | some [b0, b1, b2, b3] => some (b3 ++ b2 ++ b1 ++ b0)
  | _ => none

@[expose] def evalGetSignedPreKey (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    Option SignedPreKeyRecordStructure :=
  match dirGetOpt entries signedPreKeysDirBytes changed (decimalBytes id.toNat) with
  | none | some [] => none
  | some bs => (SignedPreKeyRecord.deserialize bs).toOption.map (·.signedPreKey)

@[expose] def spkDecodeSteps : Nat → SignedPreKeyRecordStructure → List (BitVec 8) → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | fuel + 1, rec, bs =>
    match decodeKey bs with
    | none => 1
    | some ((tag, wt), rest) =>
      match SignedPreKeyRecordStructure.mergeField rec tag wt rest with
      | none => 1
      | some (rec', nextBs) => 1 + spkDecodeSteps fuel rec' nextBs

@[expose] def SpkFileBounded (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8)) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Prop :=
  ∀ bs, dirGetOpt entries dirBytes changed nameBytes = some bs →
    spkDecodeSteps bs.length .empty bs ≤ 5

@[expose] def evalGetPreKey (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    Option PreKeyRecord :=
  match dirGetOpt entries oneTimePreKeysDirBytes changed (decimalBytes id.toNat) with
  | none | some [] => none
  | some bs => (PreKeyRecord.deserialize bs).toOption

@[expose] def evalGetKyberPreKey (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    Option SignedPreKeyRecordStructure :=
  let fn := decimalBytes id.toNat
  match dirGetOpt entries oneTimeKyberDirBytes chOt fn with
  | none => none
  | some [] =>
    match dirGetOpt entries lastResortKyberDirBytes chLr fn with
    | none | some [] => none
    | some bs => (KyberPreKeyRecord.deserialize bs).toOption.map (·.signedPreKey)
  | some bs =>
    match KyberPreKeyRecord.deserialize bs with
    | .ok r => some r.signedPreKey
    | .error _ => none

@[expose] def evalMarkKyberUsed (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) :
    Bool × List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) :=
  let fn := decimalBytes id.toNat
  match dirGetOpt entries oneTimeKyberDirBytes chOt fn with
  | none => (false, chOt, chLr)
  | some (_ :: _) => (true, dirUpsert chOt fn [], chLr)
  | some [] =>
    let bkFile := fn ++ baseKeysSuffixBytes
    match dirGetOpt entries lastResortKyberDirBytes chLr bkFile with
    | none => (false, chOt, chLr)
    | some seen =>
      let used := leBytes32 signedId ++ baseKey.serialize
      if seen.length % 37 != 0 then (false, chOt, chLr)
      else if hasChunk37 seen used then (false, chOt, chLr)
      else (true, chOt, dirUpsert chLr bkFile (seen ++ used))

/-! ## 4. Boxed Future & `Poll::Ready` Return Layouts (`rfl`-Aligned with `Cli.StoresDefs`) -/

@[expose] def OptIdentityKeyAt (ptr : BitVec 64) (dq : Dfrac)
    (opt : Option IdentityKey) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜ptr.toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU8 ptr dq 0#8 ∗ ptsTo (ptr + 1#64) dq tail32
  | some ik =>
    ⌜ptr.toNat + 33 ≤ 2 ^ 64⌝ ∗
    ptsToU8 ptr dq 1#8 ∗ IdentityKeyAt (ptr + 1#64) dq ik

@[expose] def PollReadyIdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optKp : Option (IdentityKey × PrivateKey)) : SepProp :=
  match optKp with
  | some (ik, sk) =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr .full 0#8 ∗
      IdentityKeyPairAt (sretPtr + 1#64) .full ik sk ∗
      ptsTo (sretPtr + 65#64) .full pad7
  | none =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr .full 1#8 ∗
      ptsTo (sretPtr + 1#64) .full pad7 ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail16

@[expose] def PollReadyPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optRec : Option PreKeyRecord) : SepProp :=
  match optRec with
  | some rec =>
    PreKeyRecordOwn block sretPtr .full rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id
  | none =>
    ⌜sretPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full

@[expose] def PollReadySignedPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optRec : Option SignedPreKeyRecordStructure) : SepProp :=
  match optRec with
  | some rec => SignedPreKeyRecordStructureOwn block sretPtr .full rec
  | none =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail32

@[expose] def LoadSessionPollResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData))) : SepProp :=
  match res with
  | some (some (prev, curr)) => SessionRecordRawOwn block sretPtr .full prev curr
  | some none =>
    ∃ₛ tail360 : List (BitVec 8),
      ⌜sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ tail360.length = 360⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full tail360
  | none =>
    ∃ₛ tail312 : List (BitVec 8),
      ⌜sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ tail312.length = 312⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail312

@[expose] def PollReadyBoolResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option Bool) : SepProp :=
  match opt with
  | some b =>
    ∃ₛ tail39 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail39.length = 39⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU8 (sretPtr + 8#64) .full (if b then 1#8 else 0#8) ∗
      ptsTo (sretPtr + 9#64) .full tail39
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

@[expose] def PollReadyU32ResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | some id =>
    ∃ₛ tail36 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail36.length = 36⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU32 (sretPtr + 8#64) .full id ∗
      ptsTo (sretPtr + 12#64) .full tail36
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

@[expose] def PollReadyOptIkResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option (Option IdentityKey)) : SepProp :=
  ResultNeg2AnyErrOwn block 33 OptIdentityKeyAt sretPtr .full opt

@[expose] def BoxedFuture16SelfOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr : BitVec 64) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU8 (futPtr + 8#64) .full state ∗
  ptsToUninit (futPtr + 9#64) 7 ∗
  block futPtr 16

@[expose] def BoxedFuture16IdOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr : BitVec 64) (id : BitVec 32) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU32 (futPtr + 8#64) .full id ∗
  ptsToU8 (futPtr + 12#64) .full state ∗
  ptsToUninit (futPtr + 13#64) 3 ∗
  block futPtr 16

@[expose] def BoxedFuture24AddrOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr : BitVec 64) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full addrPtr ∗
  ptsToU8 (futPtr + 16#64) .full state ∗
  ptsToUninit (futPtr + 17#64) 7 ∗
  block futPtr 24

@[expose] def BoxedFuture32Ptr3Own (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr arg2Ptr : BitVec 64) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full addrPtr ∗
  ptsToU64 (futPtr + 16#64) .full arg2Ptr ∗
  ptsToU8 (futPtr + 24#64) .full state ∗
  ptsToUninit (futPtr + 25#64) 7 ∗
  block futPtr 32

@[expose] def BoxedFuture32TrustOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full addrPtr ∗
  ptsToU64 (futPtr + 16#64) .full keyPtr ∗
  ptsToU8 (futPtr + 24#64) .full state ∗
  ptsToU8 (futPtr + 25#64) .full dir ∗
  ptsToUninit (futPtr + 26#64) 6 ∗
  block futPtr 32

@[expose] def BoxedFuture32MarkKyberOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full baseKeyPtr ∗
  ptsToU32 (futPtr + 16#64) .full id ∗
  ptsToU32 (futPtr + 20#64) .full signedId ∗
  ptsToU8 (futPtr + 24#64) .full state ∗
  ptsToUninit (futPtr + 25#64) 7 ∗
  block futPtr 32

end LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
