/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Stores1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import LibsignalBinary.Proofs.Cli.StoresIdentity2
import LibsignalBinary.Proofs.Cli.StoresIdentity3
import LibsignalBinary.Proofs.Cli.StoresIdentity4
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey3
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey4
import LibsignalBinary.Proofs.Cli.StoresKyber1
import LibsignalBinary.Proofs.Cli.StoresKyber2
import LibsignalBinary.Proofs.Cli.StoresKyber3a
import LibsignalBinary.Proofs.Cli.StoresKyber4
import GeneratedLean.CliAtoms

/-!
# Top-Level `libsignal_cli::stores` Contracts (`Cli.Stores`)

Assembles `CliStoresContracts` (all 37 `Stores` fields of `ExtDepsStoresSpqr.CliExtStoresSpqr`)
directly from `StoresIdentity1..4`, `StoresSessionPreKey1..4`, and `StoresKyber1..4` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Stores

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails SepPersistent SepProp emp_sepConj ptsTo ptsTo_nil
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open CryptoVerification.RecordCodecs (
  KyberPreKeyRecord SignedPreKeyRecord SignedPreKeyRecordStructure
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (
  IO_CALL_SLOTS IO_STEP_PHYS IO_STEP_SLOTS reallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (cliDropGlueGetIdentityClosureAtom)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  ADDR_TEXT_PHYS ADDR_TEXT_SLOTS DECIMAL_PHYS DECIMAL_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS baseKeysSuffixBytes dirGetOpt lastResortKyberDirBytes
  oneTimeKyberDirBytes oneTimePreKeysDirBytes sessionsDirBytes signedPreKeysDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresDataCtxPart1 CliStoresExtDeps CliStoresIntraDeps CliStoresLoadedCtx CliStoresPlacement
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DynFutureVtableLoaded evalGetKyberPreKey evalGetPreKey evalGetSignedPreKey evalLoadSession
  evalMarkKyberUsed getIdentityFutVtAtom getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom
  getIdentityKeyPairSym getIdentityPollAtom getIdentitySym getKyberPreKeyFutVtAtom
  getKyberPreKeyPollAtom getKyberPreKeySym getLocalRegistrationIdFutVtAtom
  getLocalRegistrationIdPollAtom getLocalRegistrationIdSym getPreKeyFutVtAtom getPreKeyPollAtom
  getPreKeySym getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom getSignedPreKeySym
  isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom isTrustedIdentitySym loadSessionFutVtAtom
  loadSessionPollAtom loadSessionSym markKyberPreKeyUsedFutVtAtom markKyberPreKeyUsedPollAtom
  markKyberPreKeyUsedSym noopRetSpec removePreKeyFutVtAtom removePreKeyPollAtom removePreKeySym
  saveIdentityFutVtAtom saveIdentityPollAtom saveIdentitySym storeSessionFutVtAtom
  storeSessionPollAtom storeSessionSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  getIdentityKeyPairPollSpec getIdentityKeyPairSpec getIdentityPollSpec getIdentitySpec
  getKyberPreKeyPollSpec getKyberPreKeySpec getLocalRegistrationIdPollSpec
  getLocalRegistrationIdSpec getPreKeyPollSpec getPreKeySpec getSignedPreKeyPollSpec
  getSignedPreKeySpec isTrustedIdentityPollSpec isTrustedIdentitySpec loadSessionPollSpec
  loadSessionSpec markKyberPreKeyUsedPollSpec markKyberPreKeyUsedSpec removePreKeyPollSpec
  removePreKeySpec saveIdentityPollSpec saveIdentitySpec storeSessionPollSpec storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.Stores1 (
  CliStoresTraitSymPlacement STORES_KPK_POLL_PHYS STORES_KPK_POLL_SLOTS STORES_POLL_FIXED_PHYS
  STORES_POLL_FIXED_SLOTS STORES_SPK_POLL_PHYS STORES_SPK_POLL_SLOTS abiCallOk_of_pre_false
  fut_drop_noop_of_stores_ctx mallocSlotsCost_le_step reallocPhysCost_le_6144
  storesKeyPollPhys storesKeyPollSlots storesPollStack storesSessPollPhys storesSessPollSlots
)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (
  dirValidRead_iff get_identity_key_pair_vtable_loaded get_identity_vtable_loaded
  get_local_registration_id_vtable_loaded idKeyPairFileAtom
  identity_files_get_identity_atom_ok identity_files_get_identity_key_pair_atom_ok
  identity_files_get_identity_key_pair_poll_atom_ok identity_files_get_local_registration_id_atom_ok
  identity_files_is_trusted_identity_atom_ok identity_files_save_identity_atom_ok
  is_trusted_identity_vtable_loaded rodata_id_key_pair_file_ptsTo save_identity_vtable_loaded
)
open LibsignalBinary.Proofs.Cli.StoresIdentity2 (
  poll_get_identity_ok poll_get_local_registration_id_ok
)
open LibsignalBinary.Proofs.Cli.StoresIdentity3 (dirOwn_eq poll_is_trusted_identity_ok)
open LibsignalBinary.Proofs.Cli.StoresIdentity4 (poll_save_identity_ok)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  get_pre_key_vtable_loaded get_signed_pre_key_vtable_loaded load_session_vtable_loaded
  one_time_pre_key_files_get_pre_key_atom_ok one_time_pre_key_files_remove_pre_key_atom_ok
  pers_pair remove_pre_key_vtable_loaded session_files_load_session_atom_ok
  session_files_store_session_atom_ok signed_pre_key_files_get_signed_pre_key_atom_ok
  store_session_vtable_loaded
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (
  abiCallOk_conseq_ctx rodata_dir_ptsTo session_files_store_session_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey3 (
  loadSessionRes one_time_pre_key_files_remove_pre_key_poll_atom_ok
  session_files_load_session_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey4 (
  getPreKeyOpt getSignedPreKeyOpt one_time_pre_key_files_get_pre_key_poll_atom_ok
  signed_pre_key_files_get_signed_pre_key_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (
  get_kyber_pre_key_vtable_loaded kyber_pre_key_files_get_kyber_pre_key_atom_ok
  kyber_pre_key_files_mark_kyber_pre_key_used_atom_ok mark_kyber_pre_key_used_vtable_loaded
)
open LibsignalBinary.Proofs.Cli.StoresKyber2 (
  getKyberPreKeyOpt kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresKyber3a (
  MARK_KYBER_AUX_PHYS MARK_KYBER_AUX_SLOTS markKyberUsedRes
)
open LibsignalBinary.Proofs.Cli.StoresKyber4 (
  mark_poll_lr_append_ok mark_poll_lr_mod37_err_ok mark_poll_lr_none_ok
  mark_poll_lr_reused_err_ok mark_poll_ot_none_ok mark_poll_ot_some_ok
)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)

/-! ## 1. `CliStoresContracts` Bundle -/

structure CliStoresContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sops : CliStoresSpqrOps) (allowDirPut : Prop := True) : Prop where
  fut_drop_noop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  vt_store_session : ctx ⊢ DynFutureVtableLoaded pl storeSessionFutVtAtom storeSessionPollAtom 32
  vt_get_id_kp :
    ctx ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16
  vt_get_local_reg :
    ctx ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16
  vt_save_identity : ctx ⊢ DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32
  vt_is_trusted_id :
    ctx ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32
  vt_get_identity : ctx ⊢ DynFutureVtableLoaded pl getIdentityFutVtAtom getIdentityPollAtom 24
  vt_get_spk : ctx ⊢ DynFutureVtableLoaded pl getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom 16
  vt_get_opk : ctx ⊢ DynFutureVtableLoaded pl getPreKeyFutVtAtom getPreKeyPollAtom 16
  vt_remove_opk : ctx ⊢ DynFutureVtableLoaded pl removePreKeyFutVtAtom removePreKeyPollAtom 16
  vt_get_kpk : ctx ⊢ DynFutureVtableLoaded pl getKyberPreKeyFutVtAtom getKyberPreKeyPollAtom 16
  vt_mark_kpk :
    ctx ⊢ DynFutureVtableLoaded pl markKyberPreKeyUsedFutVtAtom markKyberPreKeyUsedPollAtom 32
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  store_session_ok : ∀ s a r pa sa,
    AbiCallOk onExit (pl.symAddr storeSessionSym) ctx (storeSessionSpec m s a r pa sa)
  get_id_kp_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getIdentityKeyPairSym) ctx (getIdentityKeyPairSpec m s pa sa)
  get_local_reg_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getLocalRegistrationIdSym) ctx (getLocalRegistrationIdSpec m s pa sa)
  save_identity_ok : ∀ s a k pa sa,
    AbiCallOk onExit (pl.symAddr saveIdentitySym) ctx (saveIdentitySpec m s a k pa sa)
  is_trusted_id_ok : ∀ s a k d pa sa,
    AbiCallOk onExit (pl.symAddr isTrustedIdentitySym) ctx (isTrustedIdentitySpec m s a k d pa sa)
  get_identity_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr getIdentitySym) ctx (getIdentitySpec m s a pa sa)
  get_spk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getSignedPreKeySym) ctx (getSignedPreKeySpec m s id pa sa)
  get_opk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getPreKeySym) ctx (getPreKeySpec m s id pa sa)
  remove_opk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr removePreKeySym) ctx (removePreKeySpec m s id pa sa)
  get_kpk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getKyberPreKeySym) ctx (getKyberPreKeySpec m s id pa sa)
  mark_kpk_ok : ∀ s bk id sid pa sa,
    AbiCallOk onExit (pl.symAddr markKyberPreKeyUsedSym) ctx
      (markKyberPreKeyUsedSpec m s bk id sid pa sa)
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  poll_store_session_ok : allowDirPut → ∀ sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa,
    AbiCallOk onExit (pl.atomAddr storeSessionPollAtom.id) ctx
      (storeSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp ap rp d1 d2 ch nm dv pr cu
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  poll_get_id_kp_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  poll_get_local_reg_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_save_identity_ok : allowDirPut → ∀ sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_is_trusted_id_ok : ∀ sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_identity_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityPollAtom.id) ctx
      (getIdentityPollSpec m sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_spk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.spkPollPhys sops.spkPollSlots sops.pollStack)
  poll_get_opk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  poll_remove_opk_ok : allowDirPut → ∀ sr fp sp id d1 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sr fp sp id d1 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_kpk_ok : ∀ sr fp sp id d1 d2 d3 e c1 c2 pa sa,
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2
        pa sa sops.kpkPollPhys sops.kpkPollSlots sops.pollStack)
  poll_mark_kpk_ok : allowDirPut → ∀ sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa,
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sr fp sp bp id sid d1 d2 e c1 c2 bk
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)

/-! ## 2. Cross-Namespace Alignment & Cost Helpers -/

private theorem ext_decimalBytes_eq (n : Nat) :
    ExtDepsTypes.decimalBytes n = ParseDefs.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [ExtDepsTypes.decimalBytes, ParseDefs.decimalBytes]
    by_cases hk : k ≤ 9
    · simp [hk]
    · simp [hk, ih (k / 10) (Nat.div_lt_self (by omega) (by decide))]

private theorem ext_addressTextBytes_eq (nm : List (BitVec 8)) (dev : BitVec 8) :
    ExtDepsTypes.addressTextBytes nm dev = ParseDefs.addressTextBytes nm dev := by
  unfold ExtDepsTypes.addressTextBytes ParseDefs.addressTextBytes; rw [ext_decimalBytes_eq]

private theorem ext_dirLookup_eq : ExtDepsStoresLayout.dirLookup = StoresDefs.dirLookup := by
  funext ch nm; induction ch with
  | nil => rfl
  | cons kv rest ih => rcases kv with ⟨k, v⟩; dsimp only [ExtDepsStoresLayout.dirLookup, StoresDefs.dirLookup]; rw [ih]

private theorem ext_dirUpsert_eq : ExtDepsStoresLayout.dirUpsert = StoresDefs.dirUpsert := by
  funext ch nm val; induction ch with
  | nil => rfl
  | cons kv rest ih => rcases kv with ⟨k, v⟩; dsimp only [ExtDepsStoresLayout.dirUpsert, StoresDefs.dirUpsert]; rw [ih]

private theorem ext_dirGetOpt_eq : ExtDepsStoresLayout.dirGetOpt = StoresDefs.dirGetOpt := by
  funext e d c n
  unfold ExtDepsStoresLayout.dirGetOpt StoresDefs.dirGetOpt ExtDepsStoresLayout.dirEffectivePath
    StoresDefs.dirEffectivePath ExtDepsTypes.pathBytes ParseDefs.pathBytes
  rw [ext_dirLookup_eq]
  cases StoresDefs.dirLookup c n with
  | some _ => rfl
  | none =>
    cases e (normalizePath (AtomSep.cStringOfBytes (if d.isEmpty = true then n else d ++ [0x2f#8] ++ n))) with
    | none => rfl
    | some fe => cases fe <;> rfl

private theorem ext_dirValidRead_eq : ExtDepsStoresLayout.DirValidRead = StoresDefs.DirValidRead := by
  funext e d c n
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead ExtDepsStoresLayout.dirEffectivePath
    StoresDefs.dirEffectivePath ExtDepsTypes.pathBytes ParseDefs.pathBytes
  rw [ext_dirLookup_eq]; cases StoresDefs.dirLookup c n <;> rfl

private theorem ext_spkDecodeSteps_eq : ExtDepsStoresLayout.spkDecodeSteps = StoresDefs.spkDecodeSteps := by
  funext fuel; induction fuel with
  | zero => funext r bs; rfl
  | succ f ih =>
    funext r bs; cases bs with
    | nil => rfl
    | cons b rest =>
      dsimp only [ExtDepsStoresLayout.spkDecodeSteps, StoresDefs.spkDecodeSteps]
      cases CryptoVerification.LibsignalProtoCodec.decodeKey (b :: rest) with
      | none => rfl
      | some kw =>
        rcases kw with ⟨⟨tag, wt⟩, rest'⟩; dsimp only
        cases SignedPreKeyRecordStructure.mergeField r tag wt rest' with
        | none => rfl
        | some rn => rcases rn with ⟨r', nextBs⟩; dsimp only; rw [ih]

private theorem ext_spkFileBounded_eq : ExtDepsStoresLayout.SpkFileBounded = StoresDefs.SpkFileBounded := by
  funext e d c n; unfold ExtDepsStoresLayout.SpkFileBounded StoresDefs.SpkFileBounded
  rw [ext_dirGetOpt_eq, ext_spkDecodeSteps_eq]

private theorem ext_hasChunk37_aux (n : Nat) :
    ∀ (seen used : List (BitVec 8)), seen.length = n →
      ExtDepsStoresLayout.hasChunk37 seen used = StoresDefs.hasChunk37 seen used := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    intro seen used hlen; cases seen with
    | nil => rw [ExtDepsStoresLayout.hasChunk37.eq_def, StoresDefs.hasChunk37.eq_def]
    | cons b bs =>
      rw [ExtDepsStoresLayout.hasChunk37.eq_def, StoresDefs.hasChunk37.eq_def]; dsimp only
      split_ifs <;> [rfl; rfl; exact ih ((b :: bs).drop 37).length (by simp [← hlen]) _ _ rfl]

private theorem ext_hasChunk37_eq : ExtDepsStoresLayout.hasChunk37 = StoresDefs.hasChunk37 := by
  funext seen used; exact ext_hasChunk37_aux seen.length seen used rfl

private theorem ext_dirOwn_eq : ExtDepsTypes.DirOwn = StoresDrop1.DirOwn := by
  have hs : ExtDepsTypes.DirEntrySliceOwn = StoresDrop1.DirEntrySliceOwn := by
    funext blk bp dq ch; induction ch generalizing bp with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩; dsimp only [ExtDepsTypes.DirEntrySliceOwn, StoresDrop1.DirEntrySliceOwn]; rw [ih]
  funext blk p pp pl dq ch; unfold ExtDepsTypes.DirOwn StoresDrop1.DirOwn; rw [hs]

private theorem ext_sessionsDirBytes_eq : ExtDepsStoresLayout.sessionsDirBytes = StoresDefs.sessionsDirBytes := rfl
private theorem ext_signedPreKeysDirBytes_eq : ExtDepsStoresLayout.signedPreKeysDirBytes = StoresDefs.signedPreKeysDirBytes := rfl
private theorem ext_oneTimePreKeysDirBytes_eq : ExtDepsStoresLayout.oneTimePreKeysDirBytes = StoresDefs.oneTimePreKeysDirBytes := rfl
private theorem ext_oneTimeKyberDirBytes_eq : ExtDepsStoresLayout.oneTimeKyberDirBytes = StoresDefs.oneTimeKyberDirBytes := rfl
private theorem ext_lastResortKyberDirBytes_eq : ExtDepsStoresLayout.lastResortKyberDirBytes = StoresDefs.lastResortKyberDirBytes := rfl
private theorem ext_baseKeysSuffixBytes_eq : ExtDepsStoresLayout.baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes := rfl
private theorem ext_cliAddressRef_eq : ExtDepsTypes.CliAddressRef = ParseDefs.CliAddressRef := rfl
private theorem ext_fut16Id_eq : ExtDepsStoresLayout.BoxedFuture16IdOwn = StoresDefs.BoxedFuture16IdOwn := rfl
private theorem ext_fut24Addr_eq : ExtDepsStoresLayout.BoxedFuture24AddrOwn = StoresDefs.BoxedFuture24AddrOwn := rfl
private theorem ext_fut32Ptr3_eq : ExtDepsStoresLayout.BoxedFuture32Ptr3Own = StoresDefs.BoxedFuture32Ptr3Own := rfl
private theorem ext_fut32MarkKyber_eq : ExtDepsStoresLayout.BoxedFuture32MarkKyberOwn = StoresDefs.BoxedFuture32MarkKyberOwn := rfl
private theorem ext_unitRes_eq : ExtDepsTypes.PollReadyUnitResultOwn = StoresDefs.PollReadyUnitResultOwn := rfl
private theorem ext_loadRes_eq : ExtDepsStoresLayout.LoadSessionPollResultOwn = StoresDefs.LoadSessionPollResultOwn := rfl
private theorem ext_pkRes_eq : ExtDepsStoresLayout.PollReadyPreKeyResultOwn = StoresDefs.PollReadyPreKeyResultOwn := rfl
private theorem ext_spkRes_eq : ExtDepsStoresLayout.PollReadySignedPreKeyResultOwn = StoresDefs.PollReadySignedPreKeyResultOwn := rfl

private theorem pull_pure2 {A B P : SepProp} {Q : Prop} (h : Q → (A ∗ B ⊢ P)) : (A ∗ ⌜Q⌝ ∗ B) ⊢ P :=
  (by sep_perm : (A ∗ ⌜Q⌝ ∗ B) ⊢ ⌜Q⌝ ∗ (A ∗ B)).trans (pure_sepConj_elim_left h)
private theorem pull_pure3 {A B C P : SepProp} {Q : Prop} (h : Q → (A ∗ B ∗ C ⊢ P)) :
    (A ∗ B ∗ ⌜Q⌝ ∗ C) ⊢ P :=
  (by sep_perm : (A ∗ B ∗ ⌜Q⌝ ∗ C) ⊢ ⌜Q⌝ ∗ (A ∗ B ∗ C)).trans (pure_sepConj_elim_left h)
private theorem pull_pure_ro2 {R0 R1 C S P : SepProp} {Q0 Q1 Q : Prop}
    (h : Q0 → Q1 → Q → (R0 ∗ R1 ∗ C ∗ S ⊢ P)) : (⌜Q0⌝ ∗ R0 ∗ ⌜Q1⌝ ∗ R1 ∗ C ∗ ⌜Q⌝ ∗ S) ⊢ P :=
  (by sep_perm : _ ⊢ ⌜Q0⌝ ∗ ⌜Q1⌝ ∗ ⌜Q⌝ ∗ (R0 ∗ R1 ∗ C ∗ S)).trans
    (pure_sepConj_elim_left fun h0 => pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left (h h0 h1))

private theorem loadSessionRes_eq (sessDec : _) (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    loadSessionRes sessDec entries sessionsDirBytes changed nameBytes devId =
      evalLoadSession sessDec entries changed nameBytes devId := by
  unfold loadSessionRes evalLoadSession; rw [ext_addressTextBytes_eq, ext_dirGetOpt_eq, ext_sessionsDirBytes_eq]
  cases dirGetOpt entries sessionsDirBytes changed (ParseDefs.addressTextBytes nameBytes devId) with
  | none => rfl
  | some bs => cases bs <;> rfl

private theorem getPreKeyOpt_eq (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    getPreKeyOpt entries oneTimePreKeysDirBytes changed id = evalGetPreKey entries changed id := by
  unfold getPreKeyOpt evalGetPreKey; rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_oneTimePreKeysDirBytes_eq]
  cases dirGetOpt entries oneTimePreKeysDirBytes changed (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs => cases bs <;> rfl

private theorem getSignedPreKeyOpt_eq (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    getSignedPreKeyOpt entries signedPreKeysDirBytes changed id = evalGetSignedPreKey entries changed id := by
  unfold getSignedPreKeyOpt evalGetSignedPreKey; rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_signedPreKeysDirBytes_eq]
  cases dirGetOpt entries signedPreKeysDirBytes changed (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      unfold KyberPreKeyRecord.deserialize SignedPreKeyRecord.deserialize
      cases h : SignedPreKeyRecordStructure.decode (b :: rest) <;> simp [h, Except.toOption]

private theorem getKyberPreKeyOpt_eq (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    getKyberPreKeyOpt entries oneTimeKyberDirBytes lastResortKyberDirBytes chOt chLr id =
      evalGetKyberPreKey entries chOt chLr id := by
  unfold getKyberPreKeyOpt evalGetKyberPreKey; dsimp only
  rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_oneTimeKyberDirBytes_eq, ext_lastResortKyberDirBytes_eq]
  cases dirGetOpt entries oneTimeKyberDirBytes chOt (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs0 =>
    cases bs0 with
    | cons _ _ => rfl
    | nil =>
      dsimp only
      cases dirGetOpt entries lastResortKyberDirBytes chLr (ParseDefs.decimalBytes id.toNat) with
      | none => rfl
      | some bs1 =>
        cases bs1 with
        | nil => rfl
        | cons b1 rest1 => dsimp only; cases KyberPreKeyRecord.deserialize (b1 :: rest1) <;> rfl

private theorem markKyberUsedRes_eq (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8))) (id signedId : BitVec 32) (baseKey : PublicKey) :
    markKyberUsedRes entries oneTimeKyberDirBytes lastResortKyberDirBytes chOt chLr id signedId baseKey =
      evalMarkKyberUsed entries chOt chLr id signedId baseKey := by
  unfold markKyberUsedRes evalMarkKyberUsed; dsimp only
  rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_dirUpsert_eq, ext_hasChunk37_eq,
    ext_oneTimeKyberDirBytes_eq, ext_lastResortKyberDirBytes_eq, ext_baseKeysSuffixBytes_eq]
  cases dirGetOpt entries oneTimeKyberDirBytes chOt (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs0 =>
    cases bs0 with
    | cons _ _ => rfl
    | nil =>
      dsimp only
      cases dirGetOpt entries lastResortKyberDirBytes chLr
        (ParseDefs.decimalBytes id.toNat ++ baseKeysSuffixBytes) <;> rfl

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  dsimp only [Nat.max]; omega
private theorem grow48_le_6144 {n : Nat} (hn : n ≤ 64) : 48 * rawVecGrowOneCap n ≤ 6144 := by
  unfold rawVecGrowOneCap; simp only [Nat.max_def]; split_ifs <;> omega
private theorem grow48_le_max {n : Nat} (hn : n ≤ 64) : 48 * rawVecGrowOneCap n ≤ MAX_MALLOC_REQ := by
  have := grow48_le_6144 hn; unfold MAX_MALLOC_REQ; omega
private theorem grow48_cost_bounds {n : Nat} (hn : n ≤ 64) :
    Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap n)) ≤ 425984 ∧
    Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap n)) ≤ IO_STEP_SLOTS :=
  ⟨nat_max_le (by rw [show mallocPhysCost 192 = 140288 by decide]; omega)
     (reallocPhysCost_le_6144 (grow48_le_6144 hn)),
   nat_max_le (mallocSlotsCost_le_step 192) (reallocSlotsCost_le_io_step _)⟩

private theorem dir_get_phys_eq : DIR_GET_PHYS = 13000000 := by decide
private theorem decimal_phys_eq : DECIMAL_PHYS = 2200000 := by decide
private theorem addr_text_phys_eq : ADDR_TEXT_PHYS = 8800000 := by decide
private theorem decode_spk_phys_eq : DECODE_SPK_PHYS = 52800000 := by decide
private theorem mark_kyber_aux_phys_eq : MARK_KYBER_AUX_PHYS = 43600000 := by decide
private theorem io_step_phys_eq : IO_STEP_PHYS = 2200000 := by decide

private theorem rodata_dir_of_ctx (a : ObjDataAtom) (pl : LinkPlacement) (bs : List (BitVec 8))
    (hsub : CliStoresDataCtxPart1 pl ⊢ AtomSep.ObjLink.RODataAtomLoaded a pl)
    (hrel : a.relocs = [] := by decide) (hsz : a.bytes.length = a.size := by decide)
    (hbytes : a.bytes = bs := by decide) :
    CliStoresLoadedCtx pl ⊢ ⌜(pl.atomAddr a.id).toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a.id) .discarded bs :=
  (by unfold CliStoresLoadedCtx; sep_cancel : CliStoresLoadedCtx pl ⊢ CliStoresDataCtxPart1 pl).trans
    (hsub.trans (rodata_dir_ptsTo a pl bs hrel hsz hbytes))

/-! ## 3. Unified `cliStoresContracts_of_intra` Assembly -/

/-- Assembles all 37 `Stores` contracts (`fut_drop_noop_ok`, 12 `vt_*`, 12 async `*_ok`, and 12
`poll_*_ok`) from `CliStoresPlacement`, `CliStoresTraitSymPlacement`, `CliStoresLoadedCtx`,
`CliStoresExtDeps`, and `CliStoresIntraDeps` with tight split poll budgets. -/
theorem cliStoresContracts_of_intra {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sops : CliStoresSpqrOps} {allowDirPut : Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl)
    (hsyms : CliStoresTraitSymPlacement pl)
    (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sops.sessDec sops.sessEnc
      sops.sessDeserBounded sops.sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (hstack : storesPollStack m ≤ sops.pollStack)
    (hsessPhys : storesSessPollPhys sessCodecPhys ≤ sops.sessPollPhys)
    (hsessSlots : storesSessPollSlots sessCodecSlots ≤ sops.sessPollSlots)
    (hspkPhys : STORES_SPK_POLL_PHYS ≤ sops.spkPollPhys)
    (hspkSlots : STORES_SPK_POLL_SLOTS ≤ sops.spkPollSlots)
    (hkpkPhys : STORES_KPK_POLL_PHYS ≤ sops.kpkPollPhys)
    (hkpkSlots : STORES_KPK_POLL_SLOTS ≤ sops.kpkPollSlots)
    (hkeyPhys : storesKeyPollPhys keyCodecPhys ≤ sops.keyPollPhys)
    (hkeySlots : storesKeyPollSlots keyCodecSlots ≤ sops.keyPollSlots)
    (hphys : STORES_POLL_FIXED_PHYS ≤ sops.pollPhys)
    (hslots : STORES_POLL_FIXED_SLOTS ≤ sops.pollSlots) :
    CliStoresContracts onExit pl ctx m sops allowDirPut := by
  have hmp14 : mallocPhysCost 14 = 131744 := by decide
  have hms14 := mallocSlotsCost_le_step 14
  have hmp33 : mallocPhysCost 33 = 132656 := by decide
  have hms33 := mallocSlotsCost_le_step 33
  have hkeyP2 : 15200000 + keyCodecPhys ≤ sops.keyPollPhys := Nat.le_trans (Nat.le_max_right _ _) hkeyPhys
  have hkeyS2 : 576 + keyCodecSlots ≤ sops.keyPollSlots := Nat.le_trans (Nat.le_max_right _ _) hkeySlots
  have hro_sess := hctx.trans (rodata_dir_of_ctx cst8Atom pl sessionsDirBytes (by unfold CliStoresDataCtxPart1; sep_cancel))
  have hro_spk := hctx.trans (rodata_dir_of_ctx lanon_003f00a79e91920624d59726495b7b90_46Atom pl signedPreKeysDirBytes (by unfold CliStoresDataCtxPart1; sep_cancel))
  have hro_opk := hctx.trans (rodata_dir_of_ctx lanon_003f00a79e91920624d59726495b7b90_47Atom pl oneTimePreKeysDirBytes (by unfold CliStoresDataCtxPart1; sep_cancel))
  have hro_kot := hctx.trans (rodata_dir_of_ctx lanon_003f00a79e91920624d59726495b7b90_48Atom pl oneTimeKyberDirBytes (by unfold CliStoresDataCtxPart1; sep_cancel))
  have hro_klr := hctx.trans (rodata_dir_of_ctx lanon_003f00a79e91920624d59726495b7b90_49Atom pl lastResortKyberDirBytes (by unfold CliStoresDataCtxPart1; sep_cancel))
  exact
    { fut_drop_noop_ok := fut_drop_noop_of_stores_ctx hctx
      vt_load_session := hctx.trans (load_session_vtable_loaded pl)
      vt_store_session := hctx.trans (store_session_vtable_loaded pl)
      vt_get_id_kp := hctx.trans (get_identity_key_pair_vtable_loaded pl)
      vt_get_local_reg := hctx.trans (get_local_registration_id_vtable_loaded pl)
      vt_save_identity := hctx.trans (save_identity_vtable_loaded pl)
      vt_is_trusted_id := hctx.trans (is_trusted_identity_vtable_loaded pl)
      vt_get_identity := hctx.trans (get_identity_vtable_loaded pl)
      vt_get_spk := hctx.trans (get_signed_pre_key_vtable_loaded pl)
      vt_get_opk := hctx.trans (get_pre_key_vtable_loaded pl)
      vt_remove_opk := hctx.trans (remove_pre_key_vtable_loaded pl)
      vt_get_kpk := hctx.trans (get_kyber_pre_key_vtable_loaded pl)
      vt_mark_kpk := hctx.trans (mark_kyber_pre_key_used_vtable_loaded pl)
      load_session_ok := fun s a pa sa => hsyms.sym_load_session ▸ session_files_load_session_atom_ok hpl hctx hext s a pa sa
      store_session_ok := fun s a r pa sa => hsyms.sym_store_session ▸ session_files_store_session_atom_ok hpl hctx hext s a r pa sa
      get_id_kp_ok := fun s pa sa => hsyms.sym_get_id_kp ▸ identity_files_get_identity_key_pair_atom_ok hpl hctx hext s pa sa
      get_local_reg_ok := fun s pa sa => hsyms.sym_get_local_reg ▸ identity_files_get_local_registration_id_atom_ok hpl hctx hext s pa sa
      save_identity_ok := fun s a k pa sa => hsyms.sym_save_identity ▸ identity_files_save_identity_atom_ok hpl hctx hext s a k pa sa
      is_trusted_id_ok := fun s a k d pa sa => hsyms.sym_is_trusted_id ▸ identity_files_is_trusted_identity_atom_ok hpl hctx hext s a k d pa sa
      get_identity_ok := fun s a pa sa => hsyms.sym_get_identity ▸ identity_files_get_identity_atom_ok hpl hctx hext s a pa sa
      get_spk_ok := fun s id pa sa => hsyms.sym_get_spk ▸ signed_pre_key_files_get_signed_pre_key_atom_ok hpl hctx hext s id pa sa
      get_opk_ok := fun s id pa sa => hsyms.sym_get_opk ▸ one_time_pre_key_files_get_pre_key_atom_ok hpl hctx hext s id pa sa
      remove_opk_ok := fun s id pa sa => hsyms.sym_remove_opk ▸ one_time_pre_key_files_remove_pre_key_atom_ok hpl hctx hext s id pa sa
      get_kpk_ok := fun s id pa sa => hsyms.sym_get_kpk ▸ kyber_pre_key_files_get_kyber_pre_key_atom_ok hpl hctx hext s id pa sa
      mark_kpk_ok := fun s bk id sid pa sa => hsyms.sym_mark_kpk ▸ kyber_pre_key_files_mark_kyber_pre_key_used_atom_ok hpl hctx hext s bk id sid pa sa
      poll_load_session_ok := fun sr fp sp ap d1 d2 d3 e ch nm dv pa sa => by
        have hp_le : ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys ≤ sops.sessPollPhys := by
          unfold storesSessPollPhys at hsessPhys; rw [addr_text_phys_eq, dir_get_phys_eq]; omega
        have hs_le : ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots ≤ sops.sessPollSlots := by
          dsimp [storesSessPollSlots, ADDR_TEXT_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hsessSlots ⊢; omega
        refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, loadSessionPollSpec, StoresSessionPreKey3.loadSessionPollSpec] at hstack ⊢; omega) ?_ ?_
          (session_files_load_session_poll_atom_ok hpl hctx hext hintra sr fp sp (pl.atomAddr cst8Atom.id) ap
            d1 .discarded d2 d3 e sessionsDirBytes ch nm dv pa sa)
        · intro rb; dsimp only [loadSessionPollSpec, StoresSessionPreKey3.loadSessionPollSpec]
          sep_rw [hro_sess]; apply pure_sepConj_elim_left; intro hpb
          apply pull_pure3; rintro ⟨hx8, hx0, _, hsret, hnm, hvread, hsdb, hp, hs⟩
          rw [ext_addressTextBytes_eq, ext_dirValidRead_eq, ext_sessionsDirBytes_eq] at hvread
          rw [ext_addressTextBytes_eq, ext_dirGetOpt_eq, ext_sessionsDirBytes_eq] at hsdb
          rw [ext_dirOwn_eq, ext_fut24Addr_eq, ext_cliAddressRef_eq, show sessionsDirBytes.length = 8 from rfl]
          exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hnm, hvread, hsdb, by omega, by omega⟩ (by sep_cancel)
        · intro _ _; dsimp only [loadSessionPollSpec, StoresSessionPreKey3.loadSessionPollSpec]
          rw [loadSessionRes_eq, ext_loadRes_eq, ext_fut24Addr_eq, ext_dirOwn_eq, ext_cliAddressRef_eq, show sessionsDirBytes.length = 8 from rfl]
          refine Entails.trans ?_ (sepExists_intro _ (pa - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)))
          refine Entails.trans ?_ (sepExists_intro _ (sa - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
      poll_store_session_ok := fun hput sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa => by
        by_cases hch : ch.length ≤ 64
        · have ⟨hmaxP, hmaxS⟩ := grow48_cost_bounds hch
          have hp_le : ADDR_TEXT_PHYS + sessCodecPhys + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap ch.length)) ≤ sops.sessPollPhys := by
            unfold storesSessPollPhys at hsessPhys; rw [addr_text_phys_eq]; omega
          have hs_le : ADDR_TEXT_SLOTS + sessCodecSlots + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap ch.length)) ≤ sops.sessPollSlots := by
            dsimp only [storesSessPollSlots, ADDR_TEXT_SLOTS, IO_STEP_SLOTS] at hsessSlots hmaxS ⊢; omega
          refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, storeSessionPollSpec, StoresSessionPreKey2.storeSessionPollSpec] at hstack ⊢; omega) ?_ ?_
            (session_files_store_session_poll_atom_ok hpl hctx hext (hintra.toTrue hput) sr fp sp (pl.atomAddr cst8Atom.id) ap rp 8 d1 d2 ch nm dv pr cu pa sa)
          · intro rb; dsimp only [storeSessionPollSpec, StoresSessionPreKey2.storeSessionPollSpec]
            apply pull_pure2; rintro ⟨hx8, hx0, _, hsret, hnm, _, hssb, hp, hs⟩
            rw [ext_dirOwn_eq, ext_fut32Ptr3_eq, ext_cliAddressRef_eq]
            exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hnm, grow48_le_max hch, hssb, by omega, by omega⟩ (by sep_cancel)
          · intro _ _; dsimp only [storeSessionPollSpec, StoresSessionPreKey2.storeSessionPollSpec]
            refine Entails.trans ?_ (sepExists_intro _ (pa - (ADDR_TEXT_PHYS + sessCodecPhys +
                Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap ch.length)))))
            refine Entails.trans ?_ (sepExists_intro _ (sa - (ADDR_TEXT_SLOTS + sessCodecSlots +
                Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap ch.length)))))
            refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
            rw [ext_addressTextBytes_eq, ext_dirUpsert_eq, ext_unitRes_eq, ext_fut32Ptr3_eq, ext_dirOwn_eq, ext_cliAddressRef_eq]
            cases sops.sessEnc pr cu <;> (dsimp only; sep_cancel)
        · exact abiCallOk_of_pre_false fun _ => by
            dsimp only [storeSessionPollSpec]
            exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, hch64, _, _, _⟩ => False.elim (hch hch64)
      poll_get_id_kp_ok := fun sr fp sp d1 d2 e ch pa sa => by
        have hp_le : DIR_GET_PHYS + keyCodecPhys ≤ sops.keyPollPhys := by rw [dir_get_phys_eq]; omega
        have hs_le : DIR_GET_SLOTS + keyCodecSlots ≤ sops.keyPollSlots := by
          dsimp [DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hkeyS2 ⊢; omega
        refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, getIdentityKeyPairPollSpec, StoresIdentity1.getIdKpPollAtomSpec] at hstack ⊢; omega) ?_ ?_
          (identity_files_get_identity_key_pair_poll_atom_ok hpl hctx hext hintra sr fp sp d1 .discarded .discarded d2 e ch pa sa)
        · intro rb; dsimp only [getIdentityKeyPairPollSpec, StoresIdentity1.getIdKpPollAtomSpec]
          rw [dirOwn_eq, dirValidRead_iff]
          sep_rw [hctx.trans (rodata_id_key_pair_file_ptsTo pl)]; apply pure_sepConj_elim_left; intro hfn_bnd
          apply pull_pure3; rintro ⟨hx8, hx0, _, hsret, hvread, hp, hs⟩
          refine (by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl : _ ⊢ ptsTo 1#64 .discarded [] ∗ _).trans ?_
          exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hfn_bnd, hvread, by omega, by omega⟩ (by dsimp only [idKeyPairFileAtom]; sep_cancel)
        · intro _ _; dsimp only [getIdentityKeyPairPollSpec, StoresIdentity1.getIdKpPollAtomSpec]; rw [dirOwn_eq]
          refine Entails.trans ?_ (sepExists_intro _ (pa - (DIR_GET_PHYS + keyCodecPhys)))
          refine Entails.trans ?_ (sepExists_intro _ (sa - (DIR_GET_SLOTS + keyCodecSlots)))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
      poll_get_local_reg_ok := fun sr fp sp d1 d2 e ch pa sa =>
        poll_get_local_registration_id_ok hpl hctx hext hintra sr fp sp d1 d2 e ch pa sa
          sops.pollPhys sops.pollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [dir_get_phys_eq, hmp14]; omega)
          (by dsimp [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots hms14 ⊢; omega)
      poll_save_identity_ok := fun hput sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa => by
        by_cases hch : ch.length ≤ 64
        · have ⟨hmaxP, hmaxS⟩ := grow48_cost_bounds hch
          exact poll_save_identity_ok hpl hctx hext (hintra.toTrue hput) sr fp sp ap kp d1 d2 d3 e ch nm dv ik
            pa sa sops.pollPhys sops.pollSlots sops.pollStack
            (by dsimp [storesPollStack] at hstack; omega)
            (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [hmp33, dir_get_phys_eq, io_step_phys_eq]; omega)
            (by dsimp only [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots hms33 hmaxS ⊢; omega)
        · exact abiCallOk_of_pre_false fun _ => by
            dsimp only [saveIdentityPollSpec]
            exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, _, hch64, _, _, _⟩ => False.elim (hch hch64)
      poll_is_trusted_id_ok := fun sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa =>
        poll_is_trusted_identity_ok hpl hctx hext hintra sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik
          pa sa sops.pollPhys sops.pollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [dir_get_phys_eq]; omega)
          (by dsimp [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots ⊢; omega)
      poll_get_identity_ok := fun sr fp sp ap d1 d2 d3 e ch nm dv pa sa =>
        poll_get_identity_ok hpl hctx hext hintra sr fp sp ap d1 d2 d3 e ch nm dv
          pa sa sops.pollPhys sops.pollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [dir_get_phys_eq]; omega)
          (by dsimp [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots ⊢; omega)
      poll_get_spk_ok := fun sr fp sp id d1 d2 e ch pa sa => by
        have hp_le : DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ sops.spkPollPhys := by
          unfold STORES_SPK_POLL_PHYS at hspkPhys; rw [decimal_phys_eq, dir_get_phys_eq, decode_spk_phys_eq]; omega
        have hs_le : DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ sops.spkPollSlots := by
          dsimp [STORES_SPK_POLL_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, DECODE_SPK_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hspkSlots ⊢; omega
        refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, getSignedPreKeyPollSpec, StoresSessionPreKey4.getSignedPreKeyPollSpec] at hstack ⊢; omega) ?_ ?_
          (signed_pre_key_files_get_signed_pre_key_poll_atom_ok hpl hctx hext hintra sr fp sp
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) d1 .discarded d2 e signedPreKeysDirBytes ch id pa sa)
        · intro rb; dsimp only [getSignedPreKeyPollSpec, StoresSessionPreKey4.getSignedPreKeyPollSpec]
          sep_rw [hro_spk]; apply pure_sepConj_elim_left; intro hpb
          apply pull_pure3; rintro ⟨hx8, hx0, _, hsret, hvread, hspk_bnd, hp, hs⟩
          rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_signedPreKeysDirBytes_eq] at hvread
          rw [ext_decimalBytes_eq, ext_spkFileBounded_eq, ext_signedPreKeysDirBytes_eq] at hspk_bnd
          rw [ext_dirOwn_eq, ext_fut16Id_eq, show signedPreKeysDirBytes.length = 15 from rfl]
          exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hvread, hspk_bnd, by omega, by omega⟩ (by sep_cancel)
        · intro _ _; dsimp only [getSignedPreKeyPollSpec, StoresSessionPreKey4.getSignedPreKeyPollSpec]
          rw [getSignedPreKeyOpt_eq, ext_spkRes_eq, ext_fut16Id_eq, ext_dirOwn_eq, show signedPreKeysDirBytes.length = 15 from rfl]
          refine Entails.trans ?_ (sepExists_intro _ (pa - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)))
          refine Entails.trans ?_ (sepExists_intro _ (sa - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
      poll_get_opk_ok := fun sr fp sp id d1 d2 e ch pa sa => by
        have hp_le : DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys ≤ sops.keyPollPhys := by rw [decimal_phys_eq, dir_get_phys_eq]; omega
        have hs_le : DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots ≤ sops.keyPollSlots := by
          dsimp [DECIMAL_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hkeyS2 ⊢; omega
        refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, getPreKeyPollSpec, StoresSessionPreKey4.getPreKeyPollSpec] at hstack ⊢; omega) ?_ ?_
          (one_time_pre_key_files_get_pre_key_poll_atom_ok hpl hctx hext hintra sr fp sp
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) d1 .discarded d2 e oneTimePreKeysDirBytes ch id pa sa)
        · intro rb; dsimp only [getPreKeyPollSpec, StoresSessionPreKey4.getPreKeyPollSpec]
          sep_rw [hro_opk]; apply pure_sepConj_elim_left; intro hpb
          apply pull_pure3; rintro ⟨hx8, hx0, _, hsret, hvread, hp, hs⟩
          rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimePreKeysDirBytes_eq] at hvread
          rw [ext_dirOwn_eq, ext_fut16Id_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
          exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hvread, by omega, by omega⟩ (by sep_cancel)
        · intro _ _; dsimp only [getPreKeyPollSpec, StoresSessionPreKey4.getPreKeyPollSpec]
          rw [getPreKeyOpt_eq, ext_pkRes_eq, ext_fut16Id_eq, ext_dirOwn_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
          refine Entails.trans ?_ (sepExists_intro _ (pa - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)))
          refine Entails.trans ?_ (sepExists_intro _ (sa - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
      poll_remove_opk_ok := fun hput sr fp sp id d1 e ch pa sa => by
        by_cases hch : ch.length ≤ 64
        · have ⟨hmaxP, hmaxS⟩ := grow48_cost_bounds hch
          have hp_le : 2 * DECIMAL_PHYS + DIR_GET_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap ch.length)) ≤ sops.pollPhys := by
            unfold STORES_POLL_FIXED_PHYS at hphys; rw [decimal_phys_eq, dir_get_phys_eq]; omega
          have hs_le : 2 * DECIMAL_SLOTS + DIR_GET_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap ch.length)) ≤ sops.pollSlots := by
            dsimp only [STORES_POLL_FIXED_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots hmaxS ⊢; omega
          refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, removePreKeyPollSpec, StoresSessionPreKey3.removePreKeyPollSpec] at hstack ⊢; omega) ?_ ?_
            (one_time_pre_key_files_remove_pre_key_poll_atom_ok hpl hctx hext (hintra.toTrue hput) sr fp sp
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded d1 e oneTimePreKeysDirBytes ch id pa sa)
          · intro rb; dsimp only [removePreKeyPollSpec, StoresSessionPreKey3.removePreKeyPollSpec]
            sep_rw [hro_opk]; apply pure_sepConj_elim_left; intro hpb
            apply pull_pure3; rintro ⟨hx8, hx0, _, hsret, _, hvread, hp, hs⟩
            rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimePreKeysDirBytes_eq] at hvread
            rw [ext_dirOwn_eq, ext_fut16Id_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
            exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hvread, grow48_le_max hch, by omega, by omega⟩ (by sep_cancel)
          · intro _ _; dsimp only [removePreKeyPollSpec, StoresSessionPreKey3.removePreKeyPollSpec]
            refine Entails.trans ?_ (sepExists_intro _ (pa - (2 * DECIMAL_PHYS + DIR_GET_PHYS +
                Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap ch.length)))))
            refine Entails.trans ?_ (sepExists_intro _ (sa - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS +
                Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap ch.length)))))
            refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
            rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_dirUpsert_eq, ext_oneTimePreKeysDirBytes_eq,
              ext_unitRes_eq, ext_fut16Id_eq, ext_dirOwn_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
            cases dirGetOpt e.entries oneTimePreKeysDirBytes ch (ParseDefs.decimalBytes id.toNat) with
            | none => dsimp only; sep_cancel
            | some bs => cases bs <;> (dsimp only; sep_cancel)
        · exact abiCallOk_of_pre_false fun _ => by
            dsimp only [removePreKeyPollSpec]
            exact pure_sepConj_elim_left fun ⟨_, _, _, _, hch64, _, _, _⟩ => False.elim (hch hch64)
      poll_get_kpk_ok := fun sr fp sp id d1 d2 d3 e c1 c2 pa sa => by
        have hp_le : 2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ sops.kpkPollPhys := by
          unfold STORES_KPK_POLL_PHYS at hkpkPhys; rw [decimal_phys_eq, dir_get_phys_eq, decode_spk_phys_eq]; omega
        have hs_le : 2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ sops.kpkPollSlots := by
          dsimp [STORES_KPK_POLL_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, DECODE_SPK_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hkpkSlots ⊢; omega
        refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, getKyberPreKeyPollSpec, StoresKyber2.getKyberPreKeyPollSpec] at hstack ⊢; omega) ?_ ?_
          (kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok hpl hctx hext hintra sr fp sp
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
            d1 d2 .discarded .discarded d3 e oneTimeKyberDirBytes lastResortKyberDirBytes c1 c2 id pa sa)
        · intro rb; dsimp only [getKyberPreKeyPollSpec, StoresKyber2.getKyberPreKeyPollSpec]
          sep_rw [pers_pair hro_kot hro_klr]
          apply pull_pure_ro2; rintro hpb0 hpb1 ⟨hx8, hx0, _, hsret, hself, hvr0, hvr1, hspk0, hspk1, hp, hs⟩
          rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimeKyberDirBytes_eq] at hvr0
          rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_lastResortKyberDirBytes_eq] at hvr1
          rw [ext_decimalBytes_eq, ext_spkFileBounded_eq, ext_oneTimeKyberDirBytes_eq] at hspk0
          rw [ext_decimalBytes_eq, ext_spkFileBounded_eq, ext_lastResortKyberDirBytes_eq] at hspk1
          rw [ext_dirOwn_eq, ext_fut16Id_eq, show oneTimeKyberDirBytes.length = 23 from rfl, show lastResortKyberDirBytes.length = 26 from rfl]
          exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hself, hpb0, hpb1, hvr0, hvr1, hspk0, hspk1, by omega, by omega⟩ (by sep_cancel)
        · intro _ _; dsimp only [getKyberPreKeyPollSpec, StoresKyber2.getKyberPreKeyPollSpec]
          rw [getKyberPreKeyOpt_eq, ext_spkRes_eq, ext_fut16Id_eq, ext_dirOwn_eq, show oneTimeKyberDirBytes.length = 23 from rfl, show lastResortKyberDirBytes.length = 26 from rfl]
          refine Entails.trans ?_ (sepExists_intro _ (pa - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)))
          refine Entails.trans ?_ (sepExists_intro _ (sa - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
      poll_mark_kpk_ok := fun hput sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa => by
        let hintraT := hintra.toTrue hput
        by_cases hch : c1.length ≤ 64 ∧ c2.length ≤ 64
        · rcases hch with ⟨hc1, hc2⟩
          have hrp1 := reallocPhysCost_le_6144 (grow48_le_6144 hc1)
          have hrp2 := reallocPhysCost_le_6144 (grow48_le_6144 hc2)
          have hmaxP : Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap c1.length))
              (reallocPhysCost (48 * rawVecGrowOneCap c2.length))) ≤ 425984 :=
            nat_max_le (by rw [show mallocPhysCost 192 = 140288 by decide]; omega) (nat_max_le hrp1 hrp2)
          have hmaxS : Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap c1.length))
              (reallocSlotsCost (48 * rawVecGrowOneCap c2.length))) ≤ IO_STEP_SLOTS :=
            nat_max_le (mallocSlotsCost_le_step 192)
              (nat_max_le (reallocSlotsCost_le_io_step _) (reallocSlotsCost_le_io_step _))
          have hkp : 44100000 ≤ sops.keyPollPhys := Nat.le_trans (Nat.le_max_left _ _) hkeyPhys
          have hks : 1404 ≤ sops.keyPollSlots := Nat.le_trans (Nat.le_max_left _ _) hkeySlots
          have hp_le : MARK_KYBER_AUX_PHYS + Nat.max (mallocPhysCost 192)
              (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap c1.length))
                (reallocPhysCost (48 * rawVecGrowOneCap c2.length))) ≤ sops.keyPollPhys := by
            rw [mark_kyber_aux_phys_eq]; omega
          have hs_le : MARK_KYBER_AUX_SLOTS + Nat.max (mallocSlotsCost 192)
              (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap c1.length))
                (reallocSlotsCost (48 * rawVecGrowOneCap c2.length))) ≤ sops.keyPollSlots := by
            dsimp only [MARK_KYBER_AUX_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hmaxS ⊢; omega
          have hatom : AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
              (StoresKyber3a.markKyberPreKeyUsedPollSpec m sr fp sp
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
                bp .discarded .discarded d1 d2 e oneTimeKyberDirBytes lastResortKyberDirBytes c1 c2 id sid bk pa sa) := by
            match hget0 : dirGetOpt e.entries oneTimeKyberDirBytes c1 (ParseDefs.decimalBytes id.toNat) with
            | none => exact mark_poll_ot_none_ok hpl hctx hext hintraT sr fp sp _ _ bp .discarded .discarded d1 d2 e _ _ c1 c2 id sid bk pa sa hget0
            | some (b0 :: bs0) => exact mark_poll_ot_some_ok hpl hctx hext hintraT sr fp sp _ _ bp .discarded .discarded d1 d2 e _ _ c1 c2 id sid bk b0 bs0 pa sa hget0
            | some [] =>
              match hget1 : dirGetOpt e.entries lastResortKyberDirBytes c2 (ParseDefs.decimalBytes id.toNat ++ baseKeysSuffixBytes) with
              | none => exact mark_poll_lr_none_ok hpl hctx hext hintraT sr fp sp _ _ bp .discarded .discarded d1 d2 e _ _ c1 c2 id sid bk pa sa hget0 hget1
              | some seen =>
                cases hmod : (seen.length % 37 != 0) with
                | true => exact mark_poll_lr_mod37_err_ok hpl hctx hext hintraT sr fp sp _ _ bp .discarded .discarded d1 d2 e _ _ c1 c2 id sid bk seen pa sa hget0 hget1 hmod
                | false =>
                  cases hchk : StoresDefs.hasChunk37 seen (leBytes32 sid ++ bk.serialize) with
                  | true => exact mark_poll_lr_reused_err_ok hpl hctx hext hintraT sr fp sp _ _ bp .discarded .discarded d1 d2 e _ _ c1 c2 id sid bk seen pa sa hget0 hget1 hmod hchk
                  | false => exact mark_poll_lr_append_ok hpl hctx hext hintraT sr fp sp _ _ bp .discarded .discarded d1 d2 e _ _ c1 c2 id sid bk seen pa sa hget0 hget1 hmod hchk
          refine abiCallOk_conseq_ctx (by dsimp [storesPollStack, markKyberPreKeyUsedPollSpec, StoresKyber3a.markKyberPreKeyUsedPollSpec] at hstack ⊢; omega) ?_ ?_ hatom
          · intro rb; dsimp only [markKyberPreKeyUsedPollSpec, StoresKyber3a.markKyberPreKeyUsedPollSpec]
            sep_rw [pers_pair hro_kot hro_klr]
            apply pull_pure_ro2; rintro hpb0 hpb1 ⟨hx8, hx0, _, hsret, hself, _, _, hvr0, hvr1, hp, hs⟩
            rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimeKyberDirBytes_eq] at hvr0
            rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_lastResortKyberDirBytes_eq, ext_baseKeysSuffixBytes_eq] at hvr1
            rw [ext_dirOwn_eq, ext_fut32MarkKyber_eq, show oneTimeKyberDirBytes.length = 23 from rfl, show lastResortKyberDirBytes.length = 26 from rfl]
            exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hself, hpb0, hpb1, grow48_le_max hc1, grow48_le_max hc2, hvr0, hvr1, by omega, by omega⟩ (by sep_cancel)
          · intro _ _; dsimp only [markKyberPreKeyUsedPollSpec, StoresKyber3a.markKyberPreKeyUsedPollSpec]
            rw [markKyberUsedRes_eq]
            rcases evalMarkKyberUsed e.entries c1 c2 id sid bk with ⟨ok, chOt', chLr'⟩; dsimp only
            rw [ext_unitRes_eq, ext_fut32MarkKyber_eq, ext_dirOwn_eq, show oneTimeKyberDirBytes.length = 23 from rfl, show lastResortKyberDirBytes.length = 26 from rfl]
            refine Entails.trans ?_ (sepExists_intro _ (pa - (MARK_KYBER_AUX_PHYS + Nat.max (mallocPhysCost 192)
                (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap c1.length))
                  (reallocPhysCost (48 * rawVecGrowOneCap c2.length))))))
            refine Entails.trans ?_ (sepExists_intro _ (sa - (MARK_KYBER_AUX_SLOTS + Nat.max (mallocSlotsCost 192)
                (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap c1.length))
                  (reallocSlotsCost (48 * rawVecGrowOneCap c2.length))))))
            exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)
        · exact abiCallOk_of_pre_false fun _ => by
            dsimp only [markKyberPreKeyUsedPollSpec]
            exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, hc1, hc2, _, _, _, _⟩ => False.elim (hch ⟨hc1, hc2⟩) }

end LibsignalBinary.Proofs.Cli.Stores
