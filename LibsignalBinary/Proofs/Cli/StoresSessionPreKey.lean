/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Specifications.RecordCodecs.Proto
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey3
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey4
import GeneratedLean.CliAtoms

/-!
# `SessionFiles`, `OneTimePreKeyFiles`, & `SignedPreKeyFiles` Top Contracts (`Cli.StoresSessionPreKey`)

Exports the `0-sorry` `DynFutureVtableLoaded` lemmas, async trait-method `AbiCallOk` contracts, and
`ExtDepsStoresSpecs.*PollSpec` `{closure#0}` poll contracts for `SessionFiles::{load_session,
store_session}`, `OneTimePreKeyFiles::{get_pre_key, remove_pre_key}`, and
`SignedPreKeyFiles::get_signed_pre_key` (unreachable `save_pre_key` and `save_signed_pre_key`
omitted) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac SepProp SepPersistent Entails ptsTo sepConj_assoc
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.RecordCodecs (
  SignedPreKeyRecordStructure SignedPreKeyRecord KyberPreKeyRecord
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  loadSessionSym storeSessionSym getSignedPreKeySym getPreKeySym removePreKeySym
  loadSessionFutVtAtom storeSessionFutVtAtom getSignedPreKeyFutVtAtom
  getPreKeyFutVtAtom removePreKeyFutVtAtom
  evalLoadSession evalGetSignedPreKey evalGetPreKey
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS
  sessionsDirBytes signedPreKeysDirBytes oneTimePreKeysDirBytes dirGetOpt
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresDataCtxPart1 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  loadSessionAtom storeSessionAtom getSignedPreKeyAtom getPreKeyAtom removePreKeyAtom
  loadSessionPollAtom storeSessionPollAtom getSignedPreKeyPollAtom
  getPreKeyPollAtom removePreKeyPollAtom
  load_session_vtable_loaded store_session_vtable_loaded
  get_signed_pre_key_vtable_loaded get_pre_key_vtable_loaded remove_pre_key_vtable_loaded
  session_files_load_session_atom_ok session_files_store_session_atom_ok
  signed_pre_key_files_get_signed_pre_key_atom_ok
  one_time_pre_key_files_get_pre_key_atom_ok
  one_time_pre_key_files_remove_pre_key_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (
  abiCallOk_conseq_ctx rodata_dir_ptsTo session_files_store_session_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey3 (
  loadSessionRes one_time_pre_key_files_remove_pre_key_poll_atom_ok
  session_files_load_session_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey4 (
  getPreKeyOpt getSignedPreKeyOpt
  one_time_pre_key_files_get_pre_key_poll_atom_ok
  signed_pre_key_files_get_signed_pre_key_poll_atom_ok
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
)

/-! ## 1. Cross-Namespace Alignment & `.rodata` Directory Helpers -/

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
  unfold ExtDepsTypes.addressTextBytes ParseDefs.addressTextBytes
  rw [ext_decimalBytes_eq]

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
    cases e (normalizePath (Carbon.cStringOfBytes (if d.isEmpty = true then n else d ++ [0x2f#8] ++ n))) with
    | none => rfl
    | some fe => cases fe <;> rfl

private theorem ext_dirValidRead_eq : ExtDepsStoresLayout.DirValidRead = StoresDefs.DirValidRead := by
  funext e d c n
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead ExtDepsStoresLayout.dirEffectivePath
    StoresDefs.dirEffectivePath ExtDepsTypes.pathBytes ParseDefs.pathBytes
  rw [ext_dirLookup_eq]
  cases StoresDefs.dirLookup c n <;> rfl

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
        rcases kw with ⟨⟨tag, wt⟩, rest'⟩
        dsimp only
        cases SignedPreKeyRecordStructure.mergeField r tag wt rest' with
        | none => rfl
        | some rn => rcases rn with ⟨r', nextBs⟩; dsimp only; rw [ih]

private theorem ext_spkFileBounded_eq : ExtDepsStoresLayout.SpkFileBounded = StoresDefs.SpkFileBounded := by
  funext e d c n; unfold ExtDepsStoresLayout.SpkFileBounded StoresDefs.SpkFileBounded
  rw [ext_dirGetOpt_eq, ext_spkDecodeSteps_eq]

private theorem ext_dirEntrySliceOwn_eq : ExtDepsTypes.DirEntrySliceOwn = StoresDrop1.DirEntrySliceOwn := by
  funext blk bp dq ch; induction ch generalizing bp with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [ExtDepsTypes.DirEntrySliceOwn, StoresDrop1.DirEntrySliceOwn]; rw [ih]

private theorem ext_dirOwn_eq : ExtDepsTypes.DirOwn = StoresDrop1.DirOwn := by
  funext blk p pp pl dq ch; unfold ExtDepsTypes.DirOwn StoresDrop1.DirOwn; rw [ext_dirEntrySliceOwn_eq]

private theorem ext_sessionsDirBytes_eq : ExtDepsStoresLayout.sessionsDirBytes = StoresDefs.sessionsDirBytes := rfl
private theorem ext_signedPreKeysDirBytes_eq :
    ExtDepsStoresLayout.signedPreKeysDirBytes = StoresDefs.signedPreKeysDirBytes := rfl
private theorem ext_oneTimePreKeysDirBytes_eq :
    ExtDepsStoresLayout.oneTimePreKeysDirBytes = StoresDefs.oneTimePreKeysDirBytes := rfl
private theorem ext_cliAddressRef_eq : ExtDepsTypes.CliAddressRef = ParseDefs.CliAddressRef := rfl
private theorem ext_fut16Id_eq : ExtDepsStoresLayout.BoxedFuture16IdOwn = StoresDefs.BoxedFuture16IdOwn := rfl
private theorem ext_fut24Addr_eq : ExtDepsStoresLayout.BoxedFuture24AddrOwn = StoresDefs.BoxedFuture24AddrOwn := rfl
private theorem ext_fut32Ptr3_eq : ExtDepsStoresLayout.BoxedFuture32Ptr3Own = StoresDefs.BoxedFuture32Ptr3Own := rfl
private theorem ext_unitRes_eq : ExtDepsTypes.PollReadyUnitResultOwn = StoresDefs.PollReadyUnitResultOwn := rfl
private theorem ext_loadRes_eq :
    ExtDepsStoresLayout.LoadSessionPollResultOwn = StoresDefs.LoadSessionPollResultOwn := rfl
private theorem ext_pkRes_eq :
    ExtDepsStoresLayout.PollReadyPreKeyResultOwn = StoresDefs.PollReadyPreKeyResultOwn := rfl
private theorem ext_spkRes_eq :
    ExtDepsStoresLayout.PollReadySignedPreKeyResultOwn = StoresDefs.PollReadySignedPreKeyResultOwn := rfl

private theorem entails_pull_pure2 {A B P : SepProp} {Q : Prop} (h : Q → (A ∗ B ⊢ P)) :
    (A ∗ ⌜Q⌝ ∗ B) ⊢ P :=
  Entails.trans (by sep_perm : (A ∗ ⌜Q⌝ ∗ B) ⊢ ⌜Q⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem entails_pull_pure3 {A B C P : SepProp} {Q : Prop} (h : Q → (A ∗ B ∗ C ⊢ P)) :
    (A ∗ B ∗ ⌜Q⌝ ∗ C) ⊢ P :=
  Entails.trans (by sep_perm : (A ∗ B ∗ ⌜Q⌝ ∗ C) ⊢ ⌜Q⌝ ∗ (A ∗ B ∗ C)) (pure_sepConj_elim_left h)

private theorem loadSessionRes_eq_evalLoadSession
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    loadSessionRes sessDec entries sessionsDirBytes changed nameBytes devId =
      evalLoadSession sessDec entries changed nameBytes devId := by
  unfold loadSessionRes evalLoadSession
  rw [ext_addressTextBytes_eq, ext_dirGetOpt_eq, ext_sessionsDirBytes_eq]
  cases dirGetOpt entries sessionsDirBytes changed (ParseDefs.addressTextBytes nameBytes devId) with
  | none => rfl
  | some bs => cases bs <;> rfl

private theorem getPreKeyOpt_eq_evalGetPreKey (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    getPreKeyOpt entries oneTimePreKeysDirBytes changed id =
      evalGetPreKey entries changed id := by
  unfold getPreKeyOpt evalGetPreKey
  rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_oneTimePreKeysDirBytes_eq]
  cases dirGetOpt entries oneTimePreKeysDirBytes changed (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs => cases bs <;> rfl

private theorem getSignedPreKeyOpt_eq_evalGetSignedPreKey (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    getSignedPreKeyOpt entries signedPreKeysDirBytes changed id =
      evalGetSignedPreKey entries changed id := by
  unfold getSignedPreKeyOpt evalGetSignedPreKey
  rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_signedPreKeysDirBytes_eq]
  cases dirGetOpt entries signedPreKeysDirBytes changed (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      unfold KyberPreKeyRecord.deserialize SignedPreKeyRecord.deserialize
      cases h : SignedPreKeyRecordStructure.decode (b :: rest) <;> simp [h, Except.toOption]

theorem rodata_sessions_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo cst8Atom pl sessionsDirBytes)

theorem rodata_signed_pre_keys_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id).toNat +
        signedPreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded
        signedPreKeysDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo lanon_003f00a79e91920624d59726495b7b90_46Atom pl signedPreKeysDirBytes)

theorem rodata_one_time_pre_keys_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat +
        oneTimePreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo lanon_003f00a79e91920624d59726495b7b90_47Atom pl oneTimePreKeysDirBytes)

/-! ## 2. `dyn Future` Vtables & Async Trait-Method Contracts -/

theorem vt_load_session_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24 :=
  hctx.trans (load_session_vtable_loaded pl)

theorem vt_store_session_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl storeSessionFutVtAtom storeSessionPollAtom 32 :=
  hctx.trans (store_session_vtable_loaded pl)

theorem vt_get_signed_pre_key_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom 16 :=
  hctx.trans (get_signed_pre_key_vtable_loaded pl)

theorem vt_get_pre_key_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl getPreKeyFutVtAtom getPreKeyPollAtom 16 :=
  hctx.trans (get_pre_key_vtable_loaded pl)

theorem vt_remove_pre_key_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl removePreKeyFutVtAtom removePreKeyPollAtom 16 :=
  hctx.trans (remove_pre_key_vtable_loaded pl)

theorem load_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr loadSessionSym = pl.atomAddr loadSessionAtom.id := by rfl)
    (selfPtr addrPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx
      (ExtDepsStoresSpecs.loadSessionSpec m selfPtr addrPtr physAvail slotsAvail) := by
  rw [hsym]; exact session_files_load_session_atom_ok hpl hctx hext selfPtr addrPtr physAvail slotsAvail

theorem store_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr storeSessionSym = pl.atomAddr storeSessionAtom.id := by rfl)
    (selfPtr addrPtr recPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr storeSessionSym) ctx
      (ExtDepsStoresSpecs.storeSessionSpec m selfPtr addrPtr recPtr physAvail slotsAvail) := by
  rw [hsym]; exact session_files_store_session_atom_ok hpl hctx hext selfPtr addrPtr recPtr physAvail slotsAvail

theorem get_signed_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr getSignedPreKeySym = pl.atomAddr getSignedPreKeyAtom.id := by rfl)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr getSignedPreKeySym) ctx
      (ExtDepsStoresSpecs.getSignedPreKeySpec m selfPtr id physAvail slotsAvail) := by
  rw [hsym]; exact signed_pre_key_files_get_signed_pre_key_atom_ok hpl hctx hext selfPtr id physAvail slotsAvail

theorem get_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr getPreKeySym = pl.atomAddr getPreKeyAtom.id := by rfl)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr getPreKeySym) ctx
      (ExtDepsStoresSpecs.getPreKeySpec m selfPtr id physAvail slotsAvail) := by
  rw [hsym]; exact one_time_pre_key_files_get_pre_key_atom_ok hpl hctx hext selfPtr id physAvail slotsAvail

theorem remove_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr removePreKeySym = pl.atomAddr removePreKeyAtom.id := by rfl)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr removePreKeySym) ctx
      (ExtDepsStoresSpecs.removePreKeySpec m selfPtr id physAvail slotsAvail) := by
  rw [hsym]; exact one_time_pre_key_files_remove_pre_key_atom_ok hpl hctx hext selfPtr id physAvail slotsAvail

/-! ## 3. Synchronous `{closure#0}` `Future::poll` Corollaries (`ExtDepsStoresSpecs.*PollSpec`) -/

theorem poll_load_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr : BitVec 64) (dqDir dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys ≤ physNeed)
    (hslots : ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (ExtDepsStoresSpecs.loadSessionPollSpec m sessDec sessDeserBounded sretPtr futPtr selfPtr addrPtr
        dqDir dqAddr dqFs entries changed nameBytes devId
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (session_files_load_session_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr cst8Atom.id) addrPtr dqDir .discarded dqAddr dqFs entries sessionsDirBytes
      changed nameBytes devId physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.loadSessionPollSpec, StoresSessionPreKey3.loadSessionPollSpec]
    have hro := hctx.trans (rodata_sessions_dir_ptsTo pl)
    sep_rw [hro]; apply pure_sepConj_elim_left; intro hpb
    apply entails_pull_pure3; rintro ⟨hx8, hx0, _, hsret, hnm, hvread, hsdb, hp, hs⟩
    rw [ext_addressTextBytes_eq, ext_dirValidRead_eq, ext_sessionsDirBytes_eq] at hvread
    rw [ext_addressTextBytes_eq, ext_dirGetOpt_eq, ext_sessionsDirBytes_eq] at hsdb
    rw [ext_fut24Addr_eq, ext_dirOwn_eq, ext_cliAddressRef_eq,
      show sessionsDirBytes.length = 8 from rfl]
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hnm, hvread, hsdb, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.loadSessionPollSpec, StoresSessionPreKey3.loadSessionPollSpec]
    rw [loadSessionRes_eq_evalLoadSession, ext_loadRes_eq, ext_fut24Addr_eq, ext_dirOwn_eq,
      ext_cliAddressRef_eq, show sessionsDirBytes.length = 8 from rfl]
    set pa' := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
    set sa' := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

theorem poll_store_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr recPtr : BitVec 64) (dqAddr dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 32976 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : ADDR_TEXT_PHYS + sessCodecPhys +
      Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) ≤ physNeed)
    (hslots : ADDR_TEXT_SLOTS + sessCodecSlots +
      Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr storeSessionPollAtom.id) ctx
      (ExtDepsStoresSpecs.storeSessionPollSpec m sessEnc sessSerBounded sretPtr futPtr selfPtr addrPtr recPtr
        dqAddr dqRec changed nameBytes devId prev curr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (session_files_store_session_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr cst8Atom.id) addrPtr recPtr 8 dqAddr dqRec changed nameBytes devId prev curr
      physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.storeSessionPollSpec, StoresSessionPreKey2.storeSessionPollSpec]
    apply entails_pull_pure2; rintro ⟨hx8, hx0, _, hsret, hnm, hch64, hssb, hp, hs⟩
    have hgrow : 48 * rawVecGrowOneCap changed.length ≤ MAX_MALLOC_REQ := by
      unfold rawVecGrowOneCap MAX_MALLOC_REQ; simp only [Nat.max_def]; split_ifs <;> omega
    rw [ext_fut32Ptr3_eq, ext_dirOwn_eq, ext_cliAddressRef_eq]
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hnm, hgrow, hssb, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.storeSessionPollSpec, StoresSessionPreKey2.storeSessionPollSpec]
    set pa' := physAvail - (ADDR_TEXT_PHYS + sessCodecPhys +
      Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)))
    set sa' := slotsAvail - (ADDR_TEXT_SLOTS + sessCodecSlots +
      Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)))
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    rw [ext_addressTextBytes_eq, ext_dirUpsert_eq, ext_unitRes_eq, ext_dirOwn_eq, ext_fut32Ptr3_eq,
      ext_cliAddressRef_eq]
    cases sessEnc prev curr <;> (dsimp only; sep_cancel)

theorem poll_remove_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : 2 * DECIMAL_PHYS + DIR_GET_PHYS +
      Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) ≤ physNeed)
    (hslots : 2 * DECIMAL_SLOTS + DIR_GET_SLOTS +
      Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (ExtDepsStoresSpecs.removePreKeyPollSpec m sretPtr futPtr selfPtr id dqFs
        entries changed physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (one_time_pre_key_files_remove_pre_key_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded dqFs
      entries oneTimePreKeysDirBytes changed id physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.removePreKeyPollSpec, StoresSessionPreKey3.removePreKeyPollSpec]
    have hro := hctx.trans (rodata_one_time_pre_keys_dir_ptsTo pl)
    sep_rw [hro]; apply pure_sepConj_elim_left; intro hpb
    apply entails_pull_pure3; rintro ⟨hx8, hx0, _, hsret, hch64, hvread, hp, hs⟩
    have hgrow : 48 * rawVecGrowOneCap changed.length ≤ MAX_MALLOC_REQ := by
      unfold rawVecGrowOneCap MAX_MALLOC_REQ; simp only [Nat.max_def]; split_ifs <;> omega
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimePreKeysDirBytes_eq] at hvread
    rw [ext_fut16Id_eq, ext_dirOwn_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hvread, hgrow, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.removePreKeyPollSpec, StoresSessionPreKey3.removePreKeyPollSpec]
    set pa' := physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS +
      Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)))
    set sa' := slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS +
      Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)))
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_oneTimePreKeysDirBytes_eq, ext_dirUpsert_eq,
      ext_unitRes_eq, ext_dirOwn_eq, ext_fut16Id_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
    cases dirGetOpt entries oneTimePreKeysDirBytes changed (ParseDefs.decimalBytes id.toNat) with
    | none => dsimp only; sep_cancel
    | some bs => cases bs <;> (dsimp only; sep_cancel)

theorem poll_get_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys ≤ physNeed)
    (hslots : DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (ExtDepsStoresSpecs.getPreKeyPollSpec m sretPtr futPtr selfPtr id dqDir dqFs
        entries changed physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (one_time_pre_key_files_get_pre_key_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) dqDir .discarded dqFs
      entries oneTimePreKeysDirBytes changed id physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.getPreKeyPollSpec, StoresSessionPreKey4.getPreKeyPollSpec]
    have hro := hctx.trans (rodata_one_time_pre_keys_dir_ptsTo pl)
    sep_rw [hro]; apply pure_sepConj_elim_left; intro hpb
    apply entails_pull_pure3; rintro ⟨hx8, hx0, _, hsret, hvread, hp, hs⟩
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimePreKeysDirBytes_eq] at hvread
    rw [ext_fut16Id_eq, ext_dirOwn_eq, show oneTimePreKeysDirBytes.length = 17 from rfl]
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hvread, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.getPreKeyPollSpec, StoresSessionPreKey4.getPreKeyPollSpec]
    rw [getPreKeyOpt_eq_evalGetPreKey, ext_pkRes_eq, ext_fut16Id_eq, ext_dirOwn_eq,
      show oneTimePreKeysDirBytes.length = 17 from rfl]
    set pa' := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
    set sa' := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

theorem poll_get_signed_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physNeed)
    (hslots : DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (ExtDepsStoresSpecs.getSignedPreKeyPollSpec m sretPtr futPtr selfPtr id dqDir dqFs
        entries changed physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (signed_pre_key_files_get_signed_pre_key_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) dqDir .discarded dqFs
      entries signedPreKeysDirBytes changed id physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.getSignedPreKeyPollSpec, StoresSessionPreKey4.getSignedPreKeyPollSpec]
    have hro := hctx.trans (rodata_signed_pre_keys_dir_ptsTo pl)
    sep_rw [hro]; apply pure_sepConj_elim_left; intro hpb
    apply entails_pull_pure3; rintro ⟨hx8, hx0, _, hsret, hvread, hspk_bnd, hp, hs⟩
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_signedPreKeysDirBytes_eq] at hvread
    rw [ext_decimalBytes_eq, ext_spkFileBounded_eq, ext_signedPreKeysDirBytes_eq] at hspk_bnd
    rw [ext_fut16Id_eq, ext_dirOwn_eq, show signedPreKeysDirBytes.length = 15 from rfl]
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hpb, hvread, hspk_bnd, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.getSignedPreKeyPollSpec, StoresSessionPreKey4.getSignedPreKeyPollSpec]
    rw [getSignedPreKeyOpt_eq_evalGetSignedPreKey, ext_spkRes_eq, ext_fut16Id_eq, ext_dirOwn_eq,
      show signedPreKeysDirBytes.length = 15 from rfl]
    set pa' := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
    set sa' := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey
