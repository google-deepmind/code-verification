/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5StoresGetIdDecomp
import GeneratedLean.VDec.CliV5StoresSaveIdDecomp
import GeneratedLean.VDec.CliV5StoresIsTrustedDecomp
import GeneratedLean.VDec.CliV5StoresGetIdKpDecomp
import GeneratedLean.VDec.CliV5StoresGetRegIdDecomp
import GeneratedLean.VDec.CliV5StoresGetIdKpPollDecomp

/-!
# `libsignal_cli::stores::IdentityFiles` Vtables, Trait Methods, & Own-Dir Polls (`Cli.StoresIdentity1`)

Proves the 5 `DynFutureVtableLoaded` facts, 4 `.rodata` slices, 5 `Box::new(Future)` trait-method
contracts, and `identity_files_get_identity_key_pair_poll_atom_ok` via ProofLib V5 (`v0.92.0`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails
  emp emp_sepConj fsTreeOwn ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open CryptoGames.LibsignalSession (IdentityKey PrivateKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn
  RustVecU8Own IdentityKeyAt PrivateKeyAt IdentityKeyPairAt ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirOwn CliStoresDropPlacement dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityFutVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  getIdentityPollAtom saveIdentityPollAtom isTrustedIdentityPollAtom
  getIdentityKeyPairPollAtom getLocalRegistrationIdPollAtom
  evalGetIdentityKeyPair
  PollReadyIdentityKeyPairResultOwn
  BoxedFuture16SelfOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  getIdentitySpec saveIdentitySpec isTrustedIdentitySpec
  getIdentityKeyPairSpec getLocalRegistrationIdSpec
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS regIdFileBytes idKeyPairFileBytes identitiesDirBytes
  DirValidRead dirGetOpt IdentityKeyPairResultOwn
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  identityKeyPairTryFromSym CliStoresPlacement CliStoresCodeCtxPart2 CliStoresCodeCtxPart3
  CliStoresDataCtxPart1 CliStoresDataCtxPart2 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  DynFutureVtableLoaded dyn_future_vtable_of_rodata dirGetOpt_length_le_file_cap
  leBytes64_word64_exact split_ptsTo_word128 pure_intro_left
  Relocatable HeadRelocatable relocatable_ptsTo relocatable_ptsToU8
  headRelocatable_speAnyOwn
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (
  rodata_dir_ptsTo speOwn_to_any cmn_neg2_ne
)
open LibsignalBinary.Generated.Cli (
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  lanon_003f00a79e91920624d59726495b7b90_80Atom
  lanon_003f00a79e91920624d59726495b7b90_81Atom
  lanon_003f00a79e91920624d59726495b7b90_82Atom
  lanon_003f00a79e91920624d59726495b7b90_83Atom
  lanon_003f00a79e91920624d59726495b7b90_84Atom
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5StoresGetIdDecomp (cliStoresGetId_cc cliStoresGetId_ccTable cliStoresGetId_hints cliStoresGetId_l2 cliStoresGetId_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresSaveIdDecomp (cliStoresSaveId_cc cliStoresSaveId_ccTable cliStoresSaveId_hints cliStoresSaveId_l2 cliStoresSaveId_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresIsTrustedDecomp (cliStoresIsTrusted_cc cliStoresIsTrusted_ccTable cliStoresIsTrusted_hints cliStoresIsTrusted_l2 cliStoresIsTrusted_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresGetIdKpDecomp (cliStoresGetIdKp_cc cliStoresGetIdKp_ccTable cliStoresGetIdKp_hints cliStoresGetIdKp_l2 cliStoresGetIdKp_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresGetRegIdDecomp (cliStoresGetRegId_cc cliStoresGetRegId_ccTable cliStoresGetRegId_hints cliStoresGetRegId_l2 cliStoresGetRegId_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresGetIdKpPollDecomp (cliStoresGetIdKpPoll_cc cliStoresGetIdKpPoll_ccTable cliStoresGetIdKpPoll_hints cliStoresGetIdKpPoll_l2 cliStoresGetIdKpPoll_lowerSoundWith)

/-! ## 1. Atom Aliases, Future Vtables, & `.rodata` Slices -/

abbrev getIdentityAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom
abbrev saveIdentityAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom
abbrev isTrustedIdentityAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom
abbrev getIdentityKeyPairAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom
abbrev getLocalRegistrationIdAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom

abbrev regIdFileAtom := lanon_003f00a79e91920624d59726495b7b90_13Atom
abbrev idKeyPairFileAtom := lanon_003f00a79e91920624d59726495b7b90_17Atom
abbrev identitiesDirAtom := lanon_003f00a79e91920624d59726495b7b90_51Atom
abbrev malformedMsgAtom := lanon_003f00a79e91920624d59726495b7b90_67Atom

theorem get_identity_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getIdentityFutVtAtom getIdentityPollAtom 24 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getIdentityFutVtAtom getIdentityPollAtom 24)

theorem save_identity_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl saveIdentityFutVtAtom saveIdentityPollAtom 32)

theorem is_trusted_identity_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32)

theorem get_identity_key_pair_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16)

theorem get_local_registration_id_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16)

theorem rodata_reg_id_file_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr regIdFileAtom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo regIdFileAtom pl regIdFileBytes)

theorem rodata_id_key_pair_file_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr idKeyPairFileAtom.id) .discarded idKeyPairFileBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo idKeyPairFileAtom pl idKeyPairFileBytes)

theorem rodata_identities_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo identitiesDirAtom pl identitiesDirBytes)

theorem rodata_malformed_msg_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr malformedMsgAtom.id).toNat + malformedMsgAtom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo malformedMsgAtom pl malformedMsgAtom.bytes)

/-! ## 2. Five Async Trait-Method `Box::new(Future)` Contracts (ProofLib V5) -/

private def handleAllocErrSym : String :=
  "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"

private def panicAsyncResumedSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumed"

private def rdlAllocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [req, align] =>
      ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
        mallocPhysCost req.toNat ≤ physAvail ∧ mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
      m.Heap physAvail slotsAvail
  | _ => ⌜False⌝

private def rdlAllocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [req, _], [ptr] =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
        ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req.toNat ∗ m.Block ptr req.toNat ∗
      m.Heap (physAvail - mallocPhysCost req.toNat) (slotsAvail - mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝

private def boxFutureCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx VerifiedLibraries.RustStd.rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide)
    (hCc2 : ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    List (Arm64ExtCallee onExit ctx ccTable .sysv) :=
  [ Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr rustNoAllocShimSym)
      (fun _ => emp) (fun _ _ => emp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim hCc1,
    Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr rustAllocSym)
      (rdlAllocPre m physAvail slotsAvail) (rdlAllocPost m physAvail slotsAvail)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc hCc2 ]

private theorem uninit_split_8_1_7 (p : BitVec 64) :
    ptsToUninit p 16 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide),
      show (8 : Nat) = 1 + 7 from rfl, ptsToUninit_add (addr := p + BitVec.ofNat 64 8) (m := 1) (n := 7) (by decide)]
  simp [show (p + 8#64) + 1#64 = p + 9#64 by bv_omega]

private theorem uninit_split_16_1_7 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 7) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
      uninit_split_8_1_7 (p + BitVec.ofNat 64 8)]
  simp [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega, show (p + 8#64) + 9#64 = p + 17#64 by bv_omega]

private theorem uninit_split_24_1_7 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 7) := by
  rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (addr := p) (m := 8) (n := 24) (by decide),
      uninit_split_16_1_7 (p + BitVec.ofNat 64 8)]
  simp [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega, show (p + 8#64) + 16#64 = p + 24#64 by bv_omega,
        show (p + 8#64) + 17#64 = p + 25#64 by bv_omega]

private theorem uninit_split_24_2_6 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 6) := by
  rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (addr := p) (m := 8) (n := 24) (by decide),
      show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (addr := p + BitVec.ofNat 64 8) (m := 8) (n := 16) (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (addr := (p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) (m := 8) (n := 8) (by decide),
      show (8 : Nat) = 2 + 6 from rfl, ptsToUninit_add (addr := ((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) (m := 2) (n := 6) (by decide)]
  simp [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega, show (p + 16#64) + 8#64 = p + 24#64 by bv_omega,
        show (p + 24#64) + 2#64 = p + 26#64 by bv_omega]

private theorem leBytes16_insert_dir (dir : BitVec 8) :
    leBytes16 (bvInsertBits 8 8 0#16 (BitVec.zeroExtend 16 dir)) = [0#8] ++ [dir] := by
  unfold leBytes16 bvInsertBits; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem uninit_split72_16x4_8 (p : BitVec 64) :
    ptsToUninit p 72 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 8) := by
  rw [show (72 : Nat) = 16 + 56 from rfl, ptsToUninit_add (addr := p) (m := 16) (n := 56) (by decide),
      show (56 : Nat) = 16 + 40 from rfl, ptsToUninit_add (addr := p + BitVec.ofNat 64 16) (m := 16) (n := 40) (by decide),
      show (40 : Nat) = 16 + 24 from rfl, ptsToUninit_add (addr := (p + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) (m := 16) (n := 24) (by decide),
      show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (addr := ((p + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) (m := 16) (n := 8) (by decide)]
  simp [show (p + 16#64) + 16#64 = p + 32#64 by bv_omega,
        show (p + 32#64) + 16#64 = p + 48#64 by bv_omega,
        show (p + 48#64) + 16#64 = p + 64#64 by bv_omega]

private theorem uninit_split72_err (p : BitVec 64) :
    ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗
      ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗
      ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide)
  have h2 := ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide)
  have h3 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 56) (by decide)
  have h4 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 48) (by decide)
  have h5 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 40) (by decide)
  have h6 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 32) (by decide)
  have h7 := ptsToUninit_add (addr := p + 40#64) (m := 16) (n := 16) (by decide)
  rw [show (p + 1#64) + BitVec.ofNat 64 7 = p + 8#64 from BitVec.add_assoc p 1#64 7#64] at h2
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at h3
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at h4
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at h5
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at h6
  rw [show (p + 40#64) + BitVec.ofNat 64 16 = p + 56#64 from BitVec.add_assoc p 40#64 16#64] at h7
  change ptsToUninit p (1 + 71) = _
  rw [h1]; change _ ∗ ptsToUninit (p + 1#64) (7 + 64) = _
  rw [h2]; change _ ∗ _ ∗ ptsToUninit (p + 8#64) (8 + 56) = _
  rw [h3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (p + 16#64) (8 + 48) = _
  rw [h4]; change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 24#64) (8 + 40) = _
  rw [h5]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 32#64) (8 + 32) = _
  rw [h6]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 40#64) (16 + 16) = _
  rw [h7]

private theorem entails_pure_2 {A B Q : SepProp} {φ : Prop} (h : φ → A ∗ B ⊢ Q) :
    A ∗ ⌜φ⌝ ∗ B ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜φ⌝ ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem entails_pure_3 {A B C D Q : SepProp} {φ : Prop} (h : φ → A ∗ B ∗ C ∗ D ⊢ Q) :
    A ∗ B ∗ (⌜φ⌝ ∗ C) ∗ D ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ (⌜φ⌝ ∗ C) ∗ D) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) (pure_sepConj_elim_left h)

theorem identity_files_get_identity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityAtom.id) ctx
      (getIdentitySpec m selfPtr addrPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded getIdentityAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers getIdentityAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  let callees := boxFutureCallees (ccTable := cliStoresGetId_ccTable) m physAvail slotsAvail hshim halloc
  let extraSa : SymId → BitVec 64 := fun s =>
    if s == 2 then pl.atomAddr getIdentityFutVtAtom.id
    else if s == 3 then pl.symAddr handleAllocErrSym
    else 0#64
  let abPred := FrameChunksAbLayout cliStoresGetId_hints.frameSize cliStoresGetId_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 cliStoresGetId_l2 abPred)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr getIdentityAtom.id) callees extraSa)
      (Arm64ExtCallee.stackOf 10 (32 + m.mallocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := cliStoresGetId_cc) (by decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    exact cliStoresGetId_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
      (fun d => Arm64ExtCallee.stackOf 10 (32 + m.mallocStackNeed) callees d.sym) hcode hven
      (by intro d hd; simp [cliStoresGetId_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk,
            VerifiedLibraries.RustStd.rustNoAllocShimSpec, VerifiedLibraries.RustStd.rdlAllocSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresGetId_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
              rustNoAllocShimSym, rustAllocSym, handleAllocErrSym]⟩)
      (by intro sd hsd; simp [cliStoresGetId_hints] at hsd; subst hsd; rw [hSa]
          simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
            getIdentityFutVtAtom, lanon_003f00a79e91920624d59726495b7b90_80Atom])
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1] =>
        ⌜x0 = selfPtr ∧ x1 = addrPtr ∧ mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] =>
        ⌜r1 = pl.atomAddr getIdentityFutVtAtom.id⌝ ∗
        BoxedFuture24AddrOwn m.Block r0 selfPtr addrPtr 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)
    | _, _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 2)
    (abiSpec := getIdentitySpec m selfPtr addrPtr physAvail slotsAvail)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, getIdentitySpec, boxed24AddrTraitSpec]; omega)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩; all_goals simp at hLen
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h0, h1, hphys, hslots⟩ => ?_
      subst h0 h1
      prog_inline; intro ab _; prog_steps_block
      prog_ext_call! => _
      prog_steps_block
      prog_ext_call! => ptr
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, _, hptr_bnd⟩ => ?_
      rw [show (24#64 : BitVec 64).toNat = 24 from rfl] at hptr_bnd ⊢
      prog_steps_block
      prog_branch
      rw [uninit_split_16_1_7 ptr]
      prog_steps_block
      dsimp only [matchGprList, postFn, BoxedFuture24AddrOwn, Val.encodeLE, ptsToU64, ptsToU8]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hptr_ne, by omega, hptr_bnd⟩ Entails.rfl))
      sep_cancel
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, boxFutureCallees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem identity_files_save_identity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr keyPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr saveIdentityAtom.id) ctx
      (saveIdentitySpec m selfPtr addrPtr keyPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded saveIdentityAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded saveIdentityAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers saveIdentityAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  let callees := boxFutureCallees (ccTable := cliStoresSaveId_ccTable) m physAvail slotsAvail hshim halloc
  let extraSa : SymId → BitVec 64 := fun s =>
    if s == 2 then pl.atomAddr saveIdentityFutVtAtom.id
    else if s == 3 then pl.symAddr handleAllocErrSym
    else 0#64
  let abPred := FrameChunksAbLayout cliStoresSaveId_hints.frameSize cliStoresSaveId_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 cliStoresSaveId_l2 abPred)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr saveIdentityAtom.id) callees extraSa)
      (Arm64ExtCallee.stackOf 10 (48 + m.mallocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := cliStoresSaveId_cc) (by decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    exact cliStoresSaveId_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
      (fun d => Arm64ExtCallee.stackOf 10 (48 + m.mallocStackNeed) callees d.sym) hcode hven
      (by intro d hd; simp [cliStoresSaveId_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk,
            VerifiedLibraries.RustStd.rustNoAllocShimSpec, VerifiedLibraries.RustStd.rdlAllocSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresSaveId_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
              rustNoAllocShimSym, rustAllocSym, handleAllocErrSym]⟩)
      (by intro sd hsd; simp [cliStoresSaveId_hints] at hsd; subst hsd; rw [hSa]
          simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
            saveIdentityFutVtAtom, lanon_003f00a79e91920624d59726495b7b90_81Atom])
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2] =>
        ⌜x0 = selfPtr ∧ x1 = addrPtr ∧ x2 = keyPtr ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] =>
        ⌜r1 = pl.atomAddr saveIdentityFutVtAtom.id⌝ ∗
        BoxedFuture32Ptr3Own m.Block r0 selfPtr addrPtr keyPtr 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
    | _, _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 2)
    (abiSpec := saveIdentitySpec m selfPtr addrPtr keyPtr physAvail slotsAvail)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩; all_goals simp at hLen
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h0, h1, h2, hphys, hslots⟩ => ?_
      subst h0 h1 h2
      prog_inline; intro ab _; prog_steps_block
      prog_ext_call! => _
      prog_steps_block
      prog_ext_call! => ptr
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, _, hptr_bnd⟩ => ?_
      rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hptr_bnd ⊢
      prog_steps_block
      prog_branch
      rw [uninit_split_24_1_7 ptr]
      prog_steps_block
      dsimp only [matchGprList, postFn, BoxedFuture32Ptr3Own, Val.encodeLE, ptsToU64, ptsToU8]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hptr_ne, by omega, hptr_bnd⟩ Entails.rfl))
      sep_cancel
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, boxFutureCallees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem identity_files_is_trusted_identity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityAtom.id) ctx
      (isTrustedIdentitySpec m selfPtr addrPtr keyPtr dir physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded isTrustedIdentityAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers isTrustedIdentityAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  let callees := boxFutureCallees (ccTable := cliStoresIsTrusted_ccTable) m physAvail slotsAvail hshim halloc
  let extraSa : SymId → BitVec 64 := fun s =>
    if s == 2 then pl.atomAddr isTrustedIdentityFutVtAtom.id
    else if s == 3 then pl.symAddr handleAllocErrSym
    else 0#64
  let abPred := FrameChunksAbLayout cliStoresIsTrusted_hints.frameSize cliStoresIsTrusted_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 cliStoresIsTrusted_l2 abPred)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr isTrustedIdentityAtom.id) callees extraSa)
      (Arm64ExtCallee.stackOf 10 (48 + m.mallocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := cliStoresIsTrusted_cc) (by decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    exact cliStoresIsTrusted_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
      (fun d => Arm64ExtCallee.stackOf 10 (48 + m.mallocStackNeed) callees d.sym) hcode hven
      (by intro d hd; simp [cliStoresIsTrusted_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk,
            VerifiedLibraries.RustStd.rustNoAllocShimSpec, VerifiedLibraries.RustStd.rdlAllocSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresIsTrusted_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
              rustNoAllocShimSym, rustAllocSym, handleAllocErrSym]⟩)
      (by intro sd hsd; simp [cliStoresIsTrusted_hints] at hsd; subst hsd; rw [hSa]
          simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
            isTrustedIdentityFutVtAtom, lanon_003f00a79e91920624d59726495b7b90_82Atom])
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3] =>
        ⌜x0 = selfPtr ∧ x1 = addrPtr ∧ x2 = keyPtr ∧ x3.truncate 8 = dir ∧
          mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] =>
        ⌜r1 = pl.atomAddr isTrustedIdentityFutVtAtom.id⌝ ∗
        BoxedFuture32TrustOwn m.Block r0 selfPtr addrPtr keyPtr dir 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
    | _, _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 2)
    (abiSpec := isTrustedIdentitySpec m selfPtr addrPtr keyPtr dir physAvail slotsAvail)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, isTrustedIdentitySpec]; omega)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩; all_goals simp at hLen
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h0, h1, h2, h3, hphys, hslots⟩ => ?_
      subst h0 h1 h2
      prog_inline; intro ab _; prog_steps_block
      prog_ext_call! => _
      prog_steps_block
      prog_ext_call! => ptr
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, _, hptr_bnd⟩ => ?_
      rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hptr_bnd ⊢
      prog_steps_block
      prog_branch
      rw [uninit_split_24_2_6 ptr]
      prog_steps_block
      dsimp only [matchGprList, postFn, BoxedFuture32TrustOwn, Val.encodeLE, Val.asInt, Val.as64, ptsToU64, ptsToU8]
      have hdir : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x3)) = dir := by
        rw [← h3]; apply BitVec.eq_of_toNat_eq; simp
      rw [hdir]; simp only [↓reduceDIte]
      rw [leBytes16_insert_dir dir,
          ptsTo_append (addr := ptr + 24#64) (bs1 := [0#8]) (bs2 := [dir]) (by simp)]
      simp only [List.length_singleton]
      rw [show (ptr + 24#64) + BitVec.ofNat 64 1 = ptr + 25#64 from BitVec.add_assoc ptr 24#64 1#64]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hptr_ne, by omega, hptr_bnd⟩ Entails.rfl))
      sep_cancel
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, boxFutureCallees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem identity_files_get_identity_key_pair_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairAtom.id) ctx
      (getIdentityKeyPairSpec m selfPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityKeyPairAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded getIdentityKeyPairAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers getIdentityKeyPairAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  let callees := boxFutureCallees (ccTable := cliStoresGetIdKp_ccTable) m physAvail slotsAvail hshim halloc
  let extraSa : SymId → BitVec 64 := fun s =>
    if s == 2 then pl.atomAddr getIdentityKeyPairFutVtAtom.id
    else if s == 3 then pl.symAddr handleAllocErrSym
    else 0#64
  let abPred := FrameChunksAbLayout cliStoresGetIdKp_hints.frameSize cliStoresGetIdKp_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 cliStoresGetIdKp_l2 abPred)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr getIdentityKeyPairAtom.id) callees extraSa)
      (Arm64ExtCallee.stackOf 10 (32 + m.mallocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := cliStoresGetIdKp_cc) (by decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    exact cliStoresGetIdKp_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
      (fun d => Arm64ExtCallee.stackOf 10 (32 + m.mallocStackNeed) callees d.sym) hcode hven
      (by intro d hd; simp [cliStoresGetIdKp_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk,
            VerifiedLibraries.RustStd.rustNoAllocShimSpec, VerifiedLibraries.RustStd.rdlAllocSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresGetIdKp_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
              rustNoAllocShimSym, rustAllocSym, handleAllocErrSym]⟩)
      (by intro sd hsd; simp [cliStoresGetIdKp_hints] at hsd; subst hsd; rw [hSa]
          simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
            getIdentityKeyPairFutVtAtom, lanon_003f00a79e91920624d59726495b7b90_83Atom])
  let preFn : List (BitVec 64) → SepProp
    | [x0] =>
        ⌜x0 = selfPtr ∧ mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] =>
        ⌜r1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id⌝ ∗
        BoxedFuture16SelfOwn m.Block r0 selfPtr 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)
    | _, _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 2)
    (abiSpec := getIdentityKeyPairSpec m selfPtr physAvail slotsAvail)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | _⟩; all_goals simp at hLen
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h0, hphys, hslots⟩ => ?_
      subst h0
      prog_inline; intro ab _; prog_steps_block
      prog_ext_call! => _
      prog_steps_block
      prog_ext_call! => ptr
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, _, hptr_bnd⟩ => ?_
      rw [show (16#64 : BitVec 64).toNat = 16 from rfl] at hptr_bnd ⊢
      prog_steps_block
      prog_branch
      rw [uninit_split_8_1_7 ptr]
      prog_steps_block
      dsimp only [matchGprList, postFn, BoxedFuture16SelfOwn, Val.encodeLE, ptsToU64, ptsToU8]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hptr_ne, by omega, hptr_bnd⟩ Entails.rfl))
      sep_cancel
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, boxFutureCallees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem identity_files_get_local_registration_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdAtom.id) ctx
      (getLocalRegistrationIdSpec m selfPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getLocalRegistrationIdAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded getLocalRegistrationIdAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers getLocalRegistrationIdAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  let callees := boxFutureCallees (ccTable := cliStoresGetRegId_ccTable) m physAvail slotsAvail hshim halloc
  let extraSa : SymId → BitVec 64 := fun s =>
    if s == 2 then pl.atomAddr getLocalRegistrationIdFutVtAtom.id
    else if s == 3 then pl.symAddr handleAllocErrSym
    else 0#64
  let abPred := FrameChunksAbLayout cliStoresGetRegId_hints.frameSize cliStoresGetRegId_hints.chunks
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 10 0 cliStoresGetRegId_l2 abPred)
      (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr getLocalRegistrationIdAtom.id) callees extraSa)
      (Arm64ExtCallee.stackOf 10 (32 + m.mallocStackNeed) callees) .sysv := by
    refine arm64ProgLinked_midFn_ext (cc := cliStoresGetRegId_cc) (by decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by simp only [callees, boxFutureCallees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    exact cliStoresGetRegId_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
      (fun d => Arm64ExtCallee.stackOf 10 (32 + m.mallocStackNeed) callees d.sym) hcode hven
      (by intro d hd; simp [cliStoresGetRegId_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk,
            VerifiedLibraries.RustStd.rustNoAllocShimSpec, VerifiedLibraries.RustStd.rdlAllocSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresGetRegId_hints] at hd; rcases hd with rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by
            simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
              rustNoAllocShimSym, rustAllocSym, handleAllocErrSym]⟩)
      (by intro sd hsd; simp [cliStoresGetRegId_hints] at hsd; subst hsd; rw [hSa]
          simp [Arm64ExtCallee.symAddrOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, extraSa,
            getLocalRegistrationIdFutVtAtom, lanon_003f00a79e91920624d59726495b7b90_84Atom])
  let preFn : List (BitVec 64) → SepProp
    | [x0] =>
        ⌜x0 = selfPtr ∧ mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] =>
        ⌜r1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id⌝ ∗
        BoxedFuture16SelfOwn m.Block r0 selfPtr 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)
    | _, _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 2)
    (abiSpec := getLocalRegistrationIdSpec m selfPtr physAvail slotsAvail)
    hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [Arm64ExtCallee.stackOf, callees, boxFutureCallees, Arm64ExtCallee.ofAbiCallOk, getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | _⟩; all_goals simp at hLen
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h0, hphys, hslots⟩ => ?_
      subst h0
      prog_inline; intro ab _; prog_steps_block
      prog_ext_call! => _
      prog_steps_block
      prog_ext_call! => ptr
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, _, hptr_bnd⟩ => ?_
      rw [show (16#64 : BitVec 64).toNat = 16 from rfl] at hptr_bnd ⊢
      prog_steps_block
      prog_branch
      rw [uninit_split_8_1_7 ptr]
      prog_steps_block
      dsimp only [matchGprList, postFn, BoxedFuture16SelfOwn, Val.encodeLE, ptsToU64, ptsToU8]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hptr_ne, by omega, hptr_bnd⟩ Entails.rfl))
      sep_cancel
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, boxFutureCallees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

/-! ## 3. Shared Relocatable & Directory-Equality Helpers -/

@[expose] def CsAboveX23 (rb0 r : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x29 := r.x29, sp := r.sp } r

theorem HeadRelocatable.toRelocatable {sz : Nat} {okW0 : BitVec 64 → Prop} {P : BitVec 64 → SepProp}
    (hsz : 8 ≤ sz := by decide) (hP : HeadRelocatable sz okW0 P) : Relocatable sz P := by
  intro ptr hptr
  refine Entails.trans (hP ptr hptr) ?_
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bsTail; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hrec⟩
  have hw_len : (leBytes64 w0).length = 8 := rfl
  have htot : (leBytes64 w0).length + bsTail.length ≤ 2 ^ 64 := by omega
  have hf : ∀ q : BitVec 64, ptsTo q .full (leBytes64 w0 ++ bsTail) =
      (ptsToU64 q .full w0 ∗ ptsTo (q + 8#64) .full bsTail) := by
    intro q; unfold ptsToU64; rw [ptsTo_append htot, hw_len]
  rw [← sepConj_assoc, ← hf ptr]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w0 ++ bsTail))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_intro_left ⟨by simp [hw_len, hlen]; omega, fun dst hdst => ?_⟩
  rw [hf dst, sepConj_assoc]; exact hrec dst hdst

theorem relocatable_speAnyOwn (block : BitVec 64 → Nat → SepProp) :
    Relocatable 48 (fun p => SignalProtocolErrorAnyOwn block p .full) :=
  HeadRelocatable.toRelocatable (by decide) (headRelocatable_speAnyOwn block)

theorem relocatable_identityKeyPairAt (ik : IdentityKey) (sk : PrivateKey) :
    Relocatable 64 (fun p => IdentityKeyPairAt p .full ik sk) := by
  have hik : ik.publicKey.bytes.toList.length = 32 := ik.publicKey.bytes.2
  have hsk : sk.bytes.toList.length = 32 := sk.bytes.2
  have h1 : Relocatable 32 (fun p => IdentityKeyAt p .full ik) :=
    Relocatable.bound_left (relocatable_ptsTo ik.publicKey.bytes.toList hik)
  have h2 : Relocatable 32 (fun p => PrivateKeyAt p .full sk) :=
    Relocatable.bound_left (relocatable_ptsTo sk.bytes.toList hsk)
  unfold IdentityKeyPairAt
  exact Relocatable.bound_left (h1.seq h2)

theorem relocatable_pollReadyIdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (optKp : Option (IdentityKey × PrivateKey)) :
    Relocatable 72 (fun p => PollReadyIdentityKeyPairResultOwn block p optKp) := by
  cases optKp with
  | some kp =>
    rcases kp with ⟨ik, sk⟩
    dsimp only [PollReadyIdentityKeyPairResultOwn]
    refine Relocatable.sepExists fun pad7 => Relocatable.congr (fun p _ => ?_)
      (Relocatable.bound_pure_left (pad7.length = 7) fun hp7 =>
        (relocatable_ptsToU8 0#8).seq ((relocatable_identityKeyPairAt ik sk).seq (relocatable_ptsTo pad7 hp7)))
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 64 = 64#64 from rfl,
      show (p + 1#64) + 64#64 = p + 65#64 by bv_omega]
    exact ⟨by sep_perm, by sep_perm⟩
  | none =>
    dsimp only [PollReadyIdentityKeyPairResultOwn]
    refine Relocatable.sepExists fun pad7 => Relocatable.sepExists fun tail16 => Relocatable.congr (fun p _ => ?_)
      (Relocatable.bound_pure_left (pad7.length = 7 ∧ tail16.length = 16) fun ⟨hp7, ht16⟩ =>
        (relocatable_ptsToU8 1#8).seq ((relocatable_ptsTo pad7 hp7).seq
          ((relocatable_speAnyOwn block).seq (relocatable_ptsTo tail16 ht16))))
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 7 = 7#64 from rfl,
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show (p + 1#64) + 7#64 = p + 8#64 by bv_omega, show (p + 8#64) + 48#64 = p + 56#64 by bv_omega]
    exact ⟨by sep_perm, by sep_perm⟩

theorem idKpResultOwn_to_pollReady (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (res : Except _ (IdentityKey × PrivateKey)) :
    IdentityKeyPairResultOwn block p res ⊢ PollReadyIdentityKeyPairResultOwn block p res.toOption := by
  cases res with
  | ok kp => rcases kp with ⟨ik, sk⟩; exact Entails.rfl
  | error err =>
    dsimp only [IdentityKeyPairResultOwn, PollReadyIdentityKeyPairResultOwn, Except.toOption]
    apply sepExists_elim; intro pad7; apply sepExists_elim; intro tail16
    apply pure_sepConj_elim_left; intro hp
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left hp ?_
    sep_rw [speOwn_to_any]; sep_cancel

theorem ptsTo_split72 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 72) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU64 (p + 64#64) .full (word64OfBytesLE (bs.drop 64) 0)) := by
  rw [split_ptsTo_word128 p (n := 56) h,
    split_ptsTo_word128 (p + 16#64) (n := 40) (by simp [h]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 24) (by simp [h]),
    split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 8) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd]; unfold ptsToU64
  rw [leBytes64_word64_exact (xs := bs.drop 64) (by simp [h]),
    show (p + 16#64) + 16#64 = p + 32#64 by bv_omega,
    show (p + 32#64) + 16#64 = p + 48#64 by bv_omega,
    show (p + 48#64) + 16#64 = p + 64#64 by bv_omega]

theorem dirLookup_eq (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) :
    ExtDepsStoresLayout.dirLookup ch nm = StoresDefs.dirLookup ch nm := by
  induction ch with | nil => rfl | cons kv _ ih => rcases kv with ⟨_, _⟩; simp only [ExtDepsStoresLayout.dirLookup, StoresDefs.dirLookup, ih]

theorem dirUpsert_eq (ch : List (List (BitVec 8) × List (BitVec 8))) (nm val : List (BitVec 8)) :
    ExtDepsStoresLayout.dirUpsert ch nm val = StoresDefs.dirUpsert ch nm val := by
  induction ch with | nil => rfl | cons kv _ ih => rcases kv with ⟨_, _⟩; simp only [ExtDepsStoresLayout.dirUpsert, StoresDefs.dirUpsert, ih]

theorem dirGetOpt_eq (entries : FsPath → Option FsEntry) (db : List (BitVec 8)) (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) :
    ExtDepsStoresLayout.dirGetOpt entries db ch nm = StoresDefs.dirGetOpt entries db ch nm := by
  unfold ExtDepsStoresLayout.dirGetOpt StoresDefs.dirGetOpt; rw [dirLookup_eq]; rfl

theorem dirValidRead_iff (tree : FsTree) (db : List (BitVec 8)) (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) :
    ExtDepsStoresLayout.DirValidRead tree db ch nm ↔ StoresDefs.DirValidRead tree db ch nm := by
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead; rw [dirLookup_eq]; rfl

/-! ## 4. `IdentityFiles::get_identity_key_pair::{closure#0}` (ProofLib V5) -/

@[expose] def getIdKpPollAtomSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr futPtr selfPtr : BitVec 64)
    (dqOwn dqPath dqFn dqFs : Dfrac)
    (tree : FsTree) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32944 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      (pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64 ∧
      DirValidRead tree [] chOwn idKeyPairFileBytes ∧
      DIR_GET_PHYS + codecPhys ≤ physAvail ∧ DIR_GET_SLOTS + codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 dqPath [] ∗
    ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyIdentityKeyPairResultOwn m.Block sretPtr (evalGetIdentityKeyPair tree.entries chOwn) ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 dqPath [] ∗
    ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (DIR_GET_PHYS + codecPhys)) (slotsAvail - (DIR_GET_SLOTS + codecSlots))

private def idKpPollSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr idKeyPairFileAtom.id
  | 1 => pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id
  | 2 => pl.symAddr identityKeyPairTryFromSym
  | 3 => pl.symAddr rustDeallocSym
  | 4 => pl.atomAddr { unit := "libsignal_cli", idx := 97 }
  | 5 => pl.symAddr panicAsyncResumedSym
  | 10 => pl.atomAddr getIdentityKeyPairPollAtom.id
  | _ => 0#64

private def idKpPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 1 => 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 2 => 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 3 => m.freeStackNeed
  | 10 => 32944 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | _ => 0

private theorem sepConj_bupd_pair {A B C D : SepProp}
    (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) : (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (sepConj_mono_right _ h2) (AtomSep.bupd_sepConj _ _))

private theorem bupd_reclaim_alloca128 (base : BitVec 64) (bs72 : List (BitVec 8))
    (hbs72 : bs72.length = 72) (F48 : SepProp) (hF48 : F48 ⊢ |==> ptsToUninit (base + 80#64) 48) :
    (ptsToUninit base 8 ∗
      ptsToU128 (base + 8#64) .full (word128OfBytesLE bs72 0) ∗
      ptsToU128 (base + 24#64) .full (word128OfBytesLE (bs72.drop 16) 0) ∗
      ptsToU128 (base + 40#64) .full (word128OfBytesLE (bs72.drop 32) 0) ∗
      ptsToU128 (base + 56#64) .full (word128OfBytesLE (bs72.drop 48) 0) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE (bs72.drop 64) 0) ∗ F48) ⊢
    |==> ptsToUninit base 128 := by
  have h72 : (ptsToU128 (base + 8#64) .full (word128OfBytesLE bs72 0) ∗
      ptsToU128 (base + 24#64) .full (word128OfBytesLE (bs72.drop 16) 0) ∗
      ptsToU128 (base + 40#64) .full (word128OfBytesLE (bs72.drop 32) 0) ∗
      ptsToU128 (base + 56#64) .full (word128OfBytesLE (bs72.drop 48) 0) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE (bs72.drop 64) 0)) ⊢
      ptsTo (base + 8#64) .full bs72 := by
    rw [ptsTo_split72 (base + 8#64) hbs72,
        show (base + 8#64) + 16#64 = base + 24#64 by bv_omega,
        show (base + 8#64) + 32#64 = base + 40#64 by bv_omega,
        show (base + 8#64) + 48#64 = base + 56#64 by bv_omega,
        show (base + 8#64) + 64#64 = base + 72#64 by bv_omega]
    exact Entails.rfl
  sep_rw [h72]
  have h72u : ptsTo (base + 8#64) .full bs72 ⊢ |==> ptsToUninit (base + 8#64) 72 := by
    simpa [hbs72] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (base + 8#64) bs72)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit base 8 ∗ (ptsTo (base + 8#64) .full bs72 ∗ F48)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_bupd_pair h72u hF48)) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
  have h120 : (ptsToUninit (base + 8#64) 72 ∗ ptsToUninit (base + 80#64) 48) ⊢ ptsToUninit (base + 8#64) 120 := by
    rw [show base + 80#64 = (base + 8#64) + BitVec.ofNat 64 72 by bv_omega,
        ← ptsToUninit_add (addr := base + 8#64) (m := 72) (n := 48) (by decide)]
    exact Entails.rfl
  refine Entails.trans (sepConj_mono_right _ h120) ?_
  rw [show base + 8#64 = base + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := base) (m := 8) (n := 120) (by decide)]
  exact Entails.rfl

private theorem bupd_reclaim_u64_tail40 (p : BitVec 64) (w0 : BitVec 64) (bsTail : List (BitVec 8))
    (ht : bsTail.length = 40) :
    (ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE bsTail 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
    |==> ptsToUninit p 48 := by
  have h40 := (StoresSessionPreKey2.ptsTo_split40 (p + 8#64) ht).symm
  rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
      show (p + 8#64) + 16#64 = p + 24#64 by bv_omega,
      show (p + 8#64) + 24#64 = p + 32#64 by bv_omega] at h40
  rw [h40]
  have h8u : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h40u : ptsTo (p + 8#64) .full bsTail ⊢ |==> ptsToUninit (p + 8#64) 40 := by
    simpa [ht] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 8#64) bsTail)
  refine Entails.trans (sepConj_bupd_pair h8u h40u) (AtomSep.bupd_mono ?_)
  rw [show p + 8#64 = p + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)]
  exact Entails.rfl

private theorem bupd_reclaim_u64x4_pad16 (p : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
    (pad16 : List (BitVec 8)) (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16) ⊢
    |==> ptsToUninit p 48 := by
  have h1 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h2 : ptsToU64 (p + 8#64) .full w1 ⊢ |==> ptsToUninit (p + 8#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 8#64) w1
  have h3 : ptsToU64 (p + 16#64) .full w2 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) w2
  have h4 : ptsToU64 (p + 24#64) .full w3 ⊢ |==> ptsToUninit (p + 24#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 24#64) w3
  have h5 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    simpa [hpad] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 32#64) pad16)
  refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 (sepConj_bupd_pair h3 (sepConj_bupd_pair h4 h5)))) (AtomSep.bupd_mono ?_)
  rw [show p + 32#64 = (p + 24#64) + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide),
      show p + 24#64 = (p + 16#64) + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide),
      show p + 16#64 = (p + 8#64) + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide),
      show p + 8#64 = p + BitVec.ofNat 64 8 by bv_omega,
      ← ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)]
  exact Entails.rfl

private theorem bupd_reclaim_vec_buf (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    |==> ptsToUninit buf cap := by
  have hbu : ptsTo buf .full bs ⊢ |==> ptsToUninit buf bs.length := @AtomSep.IPM.ptsTo_to_uninit SepProp _ buf bs
  refine Entails.trans (sepConj_mono_left _ hbu) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
      Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem idKpPoll_copy72 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 selfPtr : BitVec 64) (dqOwn dqPath dqFn dqFs : Dfrac)
    (tree : FsTree) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail keyCodecPhys keyCodecSlots pa' sa' : Nat)
    (res : Option (IdentityKey × PrivateKey)) (F48 : SepProp)
    (postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hpost : postFn x8 [x0] =
      (PollReadyIdentityKeyPairResultOwn m.Block x8 (evalGetIdentityKeyPair tree.entries chOwn) ∗
        BoxedFuture16SelfOwn m.Block x0 selfPtr 1#8 ∗
        DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
        ptsTo 1#64 dqPath [] ∗
        ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        m.Heap (physAvail - (DIR_GET_PHYS + keyCodecPhys)) (slotsAvail - (DIR_GET_SLOTS + keyCodecSlots))))
    (hfut_ne : x0 ≠ 0#64) (hfut_al : x0.toNat % 8 = 0) (hfut_bnd : x0.toNat + 16 ≤ 2 ^ 64)
    (hsret : x8.toNat + 72 ≤ 2 ^ 64) (hab0_bnd : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hab8_72 : (ab 0 + 8#64).toNat + 72 ≤ 2 ^ 64)
    (hres : res = evalGetIdentityKeyPair tree.entries chOwn)
    (hpa' : physAvail - (DIR_GET_PHYS + keyCodecPhys) ≤ pa')
    (hsa' : slotsAvail - (DIR_GET_SLOTS + keyCodecSlots) ≤ sa')
    (hF48 : F48 ⊢ |==> ptsToUninit (ab 0 + 80#64) 48) :
    (PollReadyIdentityKeyPairResultOwn m.Block (ab 0 + 8#64) res ∗
      F48 ∗
      DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
      ptsTo 1#64 dqPath [] ∗
      ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
      ctx ∗ ptsToUninit x8 72 ∗
      ptsToU64 x0 .full selfPtr ∗ ptsToU8 (x0 + 8#64) .full 0#8 ∗ ptsToUninit (x0 + 9#64) 7 ∗
      m.Block x0 16 ∗ ptsToUninit (ab 0) 8) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresGetIdKpPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetIdKpPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => postFn x8 [x0]))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetIdKpPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => postFn x8 [x0]))
      (fun o _ => onExit o) 5 [Val.int .w64 x0, Val.int .w64 x8] := by
  sep_rw [relocatable_pollReadyIdentityKeyPairResultOwn m.Block res (ab 0 + 8#64) hab8_72]
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun bs72 => sepExists_elim fun Hkp => pure_sepConj_elim_left fun ⟨hbs72_len, hrec_kp⟩ => ?_
  rw [ptsTo_split72 (ab 0 + 8#64) hbs72_len, uninit_split72_16x4_8 x8,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 8#64 16#64,
      show (ab 0 + 8#64) + 32#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 8#64 32#64,
      show (ab 0 + 8#64) + 48#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 8#64 48#64,
      show (ab 0 + 8#64) + 64#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 8#64 64#64]
  prog_steps_block
  have hkp_x8 : (ptsTo x8 .full (leBytes128 (word128OfBytesLE bs72 0)) ∗
      ptsTo (x8 + 16#64) .full (leBytes128 (word128OfBytesLE (bs72.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes128 (word128OfBytesLE (bs72.drop 32) 0)) ∗
      ptsTo (x8 + 48#64) .full (leBytes128 (word128OfBytesLE (bs72.drop 48) 0)) ∗
      ptsTo (x8 + 64#64) .full (leBytes64 (word64OfBytesLE (bs72.drop 64) 0)) ∗ Hkp) ⊢
      PollReadyIdentityKeyPairResultOwn m.Block x8 res := by
    refine Entails.trans ?_ (hrec_kp x8 hsret)
    rw [ptsTo_split72 x8 hbs72_len]; unfold ptsToU128 ptsToU64; sep_cancel
  have hab_recl := bupd_reclaim_alloca128 (ab 0) bs72 hbs72_len F48 hF48
  have hAllocs : cliStoresGetIdKpPoll_l2.allocas = [{ size := 128, align := 16 }] := rfl
  rw [hAllocs, hpost]
  dsimp only [matchGprList, BoxedFuture16SelfOwn, Val.encodeLE, Val.asInt, Val.as128, Val.as64,
    ptsToU8, midAllocaRes, midAllocaResAux]
  rw [← hres]
  sep_rw [hkp_x8]
  sep_rw [m.Heap_mono hpa' hsa']
  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl)))))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 8 ∗
      ptsToU128 (ab 0 + 8#64) .full (word128OfBytesLE bs72 0) ∗
      ptsToU128 (ab 0 + 24#64) .full (word128OfBytesLE (bs72.drop 16) 0) ∗
      ptsToU128 (ab 0 + 40#64) .full (word128OfBytesLE (bs72.drop 32) 0) ∗
      ptsToU128 (ab 0 + 56#64) .full (word128OfBytesLE (bs72.drop 48) 0) ∗
      ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE (bs72.drop 64) 0) ∗ F48) ∗
    (PollReadyIdentityKeyPairResultOwn m.Block x8 res ∗
      (ptsToU64 x0 .full selfPtr ∗ ptsTo (x0 + 8#64) .full [1#8] ∗ ptsToUninit (x0 + 9#64) 7 ∗ m.Block x0 16) ∗
      DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
      ptsTo 1#64 dqPath [] ∗ ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap (physAvail - (DIR_GET_PHYS + keyCodecPhys)) (slotsAvail - (DIR_GET_SLOTS + keyCodecSlots)) ∗ ctx)) ?_
  refine Entails.trans (sepConj_mono_left _ hab_recl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd (show ptsToUninit (ab 0) 128 ⊢ ptsToUninit (ab 0) 128 ∗ emp by sep_cancel)))
  sep_cancel

set_option maxHeartbeats 400000 in
theorem identity_files_get_identity_key_pair_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqPath dqFn dqFs : Dfrac)
    (tree : FsTree) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdKpPollAtomSpec m sretPtr futPtr selfPtr dqOwn dqPath dqFn dqFs tree chOwn
        physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityKeyPairPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded getIdentityKeyPairPollAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers getIdentityKeyPairPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let dirGetPre : BitVec 64 → List (BitVec 64) → SepProp := fun dSret xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = dSret ∧ x1 = selfPtr ∧ x2 = pl.atomAddr idKeyPairFileAtom.id ∧
          x3 = BitVec.ofNat 64 idKeyPairFileBytes.length ∧
          dSret.toNat + 48 ≤ 2 ^ 64 ∧ (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
          (pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree [] chOwn idKeyPairFileBytes ∧
          DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
        ptsToUninit dSret 48 ∗
        DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
        ptsTo 1#64 dqPath [] ∗ ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let dirGetPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dSret _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) dSret .full (dirGetOpt tree.entries [] chOwn idKeyPairFileBytes) ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 dqPath [] ∗ ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)
  let tryFromPre : (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun ⟨tSret, slicePtr, bs, pa, sa⟩ x8 xs =>
      match xs with
      | [x0, x1] =>
          ⌜x8 = tSret ∧ x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
            tSret.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
            bs.length ≤ FILE_CAP ∧ keyCodecPhys ≤ pa ∧ keyCodecSlots ≤ sa⌝ ∗
          ptsToUninit tSret 72 ∗ ptsTo slicePtr .full bs ∗ m.Heap pa sa
      | _ => ⌜False⌝
  let tryFromPost : (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun ⟨tSret, slicePtr, bs, pa, sa⟩ _ _ =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - keyCodecPhys ≤ pa' ∧ sa - keyCodecSlots ≤ sa'⌝ ∗
        IdentityKeyPairResultOwn m.Block tSret (StoresDefs.tryFromIdentityKeyPair bs) ∗
        ptsTo slicePtr .full bs ∗ m.Heap pa' sa'
  let deallocPre : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → SepProp :=
    fun ⟨ptr, req, pa, sa⟩ xs =>
      match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨_, _, pa, sa⟩ _ _ => m.Heap pa sa
  let ext0 := Arm64EnvCtx.empty (idKpPollSymAddr pl) cliStoresGetIdKpPoll_ccTable
  let ext1 := ext0.withCallFam 1 1 (fun dSret => mkV4GprSpec 1 4 0 (dirGetPre dSret) (dirGetPost dSret))
  let ext2 := ext1.withCallFam 2 2 (fun p => mkV4SretSpec 2 2 (tryFromPre p) (tryFromPost p))
  let ext := ext2.withCallFam 3 3 (fun p => mkV4GprSpec 3 3 0 (deallocPre p) (deallocPost p))
  have hExt0 : Arm64ExtSound onExit ctx ext0 (idKpPollStackOf m) .sysv :=
    arm64ExtSound_empty (idKpPollSymAddr pl) cliStoresGetIdKpPoll_ccTable (idKpPollStackOf m)
  have hExt1 : Arm64ExtSound onExit ctx ext1 (idKpPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt0 (by dsimp [ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDefs.dirGetSpec, idKpPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun dSret => hintra.dir_get_ok dSret selfPtr 1#64 (pl.atomAddr idKeyPairFileAtom.id)
        dqOwn dqPath dqFn dqFs tree [] chOwn idKeyPairFileBytes physAvail slotsAvail)
  have hExt2 : Arm64ExtSound onExit ctx ext2 (idKpPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_sret
      (abiSpec := fun ⟨tSret, slicePtr, bs, pa, sa⟩ =>
        StoresSpecs.identityKeyPairTryFromSpec m tSret slicePtr .full bs pa sa keyCodecPhys keyCodecSlots)
      hExt1 (by dsimp [ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresSpecs.identityKeyPairTryFromSpec, idKpPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨tSret, slicePtr, bs, pa, sa⟩ => by
        simpa [ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr] using
          hext.identity_key_pair_try_from_ok tSret slicePtr .full bs pa sa)
  have hExt : Arm64ExtSound onExit ctx ext (idKpPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptr, req, pa, sa⟩ => StoresDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
      hExt2 (by dsimp [ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDrop1.freeBlockNoRefundSpec, idKpPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptr, req, pa, sa⟩ => by
        simpa [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr] using
          dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  let abPred := FrameChunksAbLayout cliStoresGetIdKpPoll_hints.frameSize cliStoresGetIdKpPoll_hints.chunks
  let prog := MidProg.add MidProg.empty 10 { fn := cliStoresGetIdKpPoll_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext (idKpPollStackOf m) .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := cliStoresGetIdKpPoll_cc)
      (by dsimp [ext, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    have hStackEq : cliStoresGetIdKpPoll_hints.frameSize + (32768 + maxSt) = idKpPollStackOf m 10 := by
      change 176 + (32768 + maxSt) = 32944 + maxSt; omega
    rw [← hStackEq]
    exact cliStoresGetIdKpPoll_lowerSoundWith onExit pl ctx envCtx (32768 + maxSt)
      (fun d => idKpPollStackOf m d.sym) hcode hven
      (by intro d hd; simp [cliStoresGetIdKpPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl
          · change 8608 + maxSt ≤ 32768 + maxSt; omega
          · change 32768 + maxSt ≤ 32768 + maxSt; omega
          · change m.freeStackNeed ≤ 32768 + maxSt
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 32768)))
          · change 0 ≤ 32768 + maxSt; omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresGetIdKpPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]
            rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]
            rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]
            rfl⟩)
      (by intro sd hsd; simp [cliStoresGetIdKpPoll_hints] at hsd; rcases hsd with rfl | rfl <;>
          (rw [hSa]; dsimp only [ext, ext2, ext1, ext0]
           simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr,
             LinkPlacement.resolveTarget_atom_zero]
           rfl))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0] =>
        ⌜x8 = sretPtr ∧ x0 = futPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
          (pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree [] chOwn idKeyPairFileBytes ∧
          DIR_GET_PHYS + keyCodecPhys ≤ physAvail ∧ DIR_GET_SLOTS + keyCodecSlots ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 72 ∗
        BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗
        DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
        ptsTo 1#64 dqPath [] ∗
        ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    PollReadyIdentityKeyPairResultOwn m.Block sretPtr (evalGetIdentityKeyPair tree.entries chOwn) ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 dqPath [] ∗
    ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (DIR_GET_PHYS + keyCodecPhys)) (slotsAvail - (DIR_GET_SLOTS + keyCodecSlots))
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := cliStoresGetIdKpPoll_cc)
    (nArgs := 1)
    (abiSpec := getIdKpPollAtomSpec m sretPtr futPtr selfPtr dqOwn dqPath dqFn dqFs tree chOwn
      physAvail slotsAvail keyCodecPhys keyCodecSlots)
    hLinked (by dsimp [ext, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
    (by simp [idKpPollStackOf, getIdKpPollAtomSpec])
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fun x8 xs hLen => by
      match xs, hLen with
      | [x0], _ =>
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h8, h0, hsret, hfn_bnd, hvread, hphys, hslots⟩ => ?_
      subst h8 h0
      unfold BoxedFuture16SelfOwn
      refine entails_pure_3 fun ⟨hfut_ne, hfut_al, hfut_bnd⟩ => ?_
      prog_inline; intro ab hAb
      prog_alloca_split (ab 0) into [8, 72, 48]
      refine entails_pure_2 fun hab0_bnd => ?_
      change (ab 0).toNat + 128 ≤ 2 ^ 64 at hab0_bnd
      have hab8_72 : (ab 0 + 8#64).toNat + 72 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hab16_48 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hab80_48 : (ab 0 + 80#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      prog_steps_block
      prog_steps_block
      prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 1 1 _ (ab 0 + 80#64)))) => _
      · exact ⟨rfl, rfl, rfl, rfl, hab80_48, by decide, hfn_bnd, hvread, by omega, by omega⟩
      have hCopy72 := fun res pa' sa' F48 hres hpa' hsa' hF48 =>
        idKpPoll_copy72 (ctx := ctx) (m := m) prog ext ab x0 x8 selfPtr dqOwn dqPath dqFn dqFs tree chOwn
          physAvail slotsAvail keyCodecPhys keyCodecSlots pa' sa' res F48 postFn rfl
          hfut_ne hfut_al hfut_bnd hsret hab0_bnd hab8_72 hres hpa' hsa' hF48
      cases hget : dirGetOpt tree.entries [] chOwn idKeyPairFileBytes with
      | none =>
        have heval : evalGetIdentityKeyPair tree.entries chOwn = none := by
          unfold evalGetIdentityKeyPair; rw [dirGetOpt_eq]
          change (match dirGetOpt tree.entries [] chOwn idKeyPairFileBytes with | none => none | some bs => _) = none
          rw [hget]
        dsimp only [ResultNeg2AnyErrOwn]
        sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 80#64) hab80_48]
        simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
        refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
        rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 80#64 8#64,
            StoresSessionPreKey2.ptsTo_split40 (ab 0 + 88#64) htail_len,
            show (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 88#64 8#64,
            show (ab 0 + 88#64) + 16#64 = ab 0 + 104#64 from BitVec.add_assoc (ab 0) 88#64 16#64,
            show (ab 0 + 88#64) + 24#64 = ab 0 + 112#64 from BitVec.add_assoc (ab 0) 88#64 24#64,
            uninit_split72_err (ab 0 + 8#64),
            show (ab 0 + 8#64) + 1#64 = ab 0 + 9#64 from BitVec.add_assoc (ab 0) 8#64 1#64,
            show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 from BitVec.add_assoc (ab 0) 8#64 8#64,
            show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 8#64 16#64,
            show (ab 0 + 8#64) + 24#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 8#64 24#64,
            show (ab 0 + 8#64) + 32#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 8#64 32#64,
            show (ab 0 + 8#64) + 40#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 8#64 40#64,
            show (ab 0 + 8#64) + 56#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 8#64 56#64]
        prog_pure_n 2
        prog_materialize (ab 0 + 9#64); intro pad7 hpad7
        prog_materialize (ab 0 + 64#64); intro tail16 htail16
        prog_steps_block
        prog_branch
        · prog_steps_block
          have hspe_at16 :
              (ptsTo (ab 0 + 16#64) .full (leBytes64 w0) ∗
               ptsTo (ab 0 + 24#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
               ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
               ptsTo (ab 0 + 40#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
               ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) ∗
               Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 16#64) .full := by
            have h40 := (StoresSessionPreKey2.ptsTo_split40 (ab 0 + 24#64) htail_len).symm
            rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 24#64 8#64,
                show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 24#64 16#64,
                show (ab 0 + 24#64) + 24#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 24#64 24#64] at h40
            refine Entails.trans ?_ (hrec_spe (ab 0 + 16#64) hab16_48)
            rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64, ← h40]
            unfold ptsToU64 ptsToU128; sep_cancel
          dsimp only [Val.encodeLE]
          sep_rw [hspe_at16]
          have hpr : (ptsTo (ab 0 + 8#64) .full [1#8] ∗ ptsTo (ab 0 + 9#64) .full pad7 ∗
              SignalProtocolErrorAnyOwn m.Block (ab 0 + 16#64) .full ∗ ptsTo (ab 0 + 64#64) .full tail16) ⊢
              PollReadyIdentityKeyPairResultOwn m.Block (ab 0 + 8#64) none := by
            unfold PollReadyIdentityKeyPairResultOwn ptsToU8
            refine Entails.trans ?_ (sepExists_intro _ pad7)
            refine Entails.trans ?_ (sepExists_intro _ tail16)
            refine pure_sepConj_intro_left ⟨hab8_72, hpad7, htail16⟩ ?_
            rw [show (ab 0 + 8#64) + 1#64 = ab 0 + 9#64 from BitVec.add_assoc (ab 0) 8#64 1#64,
                show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 from BitVec.add_assoc (ab 0) 8#64 8#64,
                show (ab 0 + 8#64) + 56#64 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 8#64 56#64]
            sep_cancel
          sep_rw [hpr]
          have hF48 : (ptsToU64 (ab 0 + 80#64) .full w0 ∗
              ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE bsTail 0) ∗
              ptsToU64 (ab 0 + 96#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
              ptsToU64 (ab 0 + 104#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
              ptsToU128 (ab 0 + 112#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
              |==> ptsToUninit (ab 0 + 80#64) 48 := by
            have h := bupd_reclaim_u64_tail40 (ab 0 + 80#64) w0 bsTail htail_len
            rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 80#64 8#64,
                show (ab 0 + 80#64) + 16#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 80#64 16#64,
                show (ab 0 + 80#64) + 24#64 = ab 0 + 104#64 from BitVec.add_assoc (ab 0) 80#64 24#64,
                show (ab 0 + 80#64) + 32#64 = ab 0 + 112#64 from BitVec.add_assoc (ab 0) 80#64 32#64] at h
            exact h
          refine Entails.trans ?_ (hCopy72 none (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) _
            heval.symm (by omega) (by omega) hF48)
          sep_cancel
        · exfalso; exact cmn_neg2_ne hw0_ne (by simpa using ‹¬(w0 + 2#64 != 0#64) = true›)
      | some bs =>
        have heval : evalGetIdentityKeyPair tree.entries chOwn = (StoresDefs.tryFromIdentityKeyPair bs).toOption := by
          unfold evalGetIdentityKeyPair; rw [dirGetOpt_eq]
          change (match dirGetOpt tree.entries [] chOwn idKeyPairFileBytes with | none => none | some b => (StoresDefs.tryFromIdentityKeyPair b).toOption) = _
          rw [hget]
        dsimp only [ResultNeg2AnyErrOwn]
        have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
        simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun pad16 => pure_sepConj_elim_left fun ⟨_, _, hpad16⟩ => ?_
        rw [show (ab 0 + 80#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 112#64 from BitVec.add_assoc (ab 0) 80#64 32#64,
            show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 80#64 8#64]
        unfold RustVecU8Own
        simp only [sepConj_assoc, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun capB => sepExists_elim fun bufB => ?_
        refine entails_pure_2 fun ⟨_, hleB, h63B, hneB, hbufB⟩ => ?_
        rw [show (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 88#64 8#64,
            show (ab 0 + 88#64) + 16#64 = ab 0 + 104#64 from BitVec.add_assoc (ab 0) 88#64 16#64]
        have hF48_some : (ptsToU64 (ab 0 + 80#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 capB) ∗
            ptsToU64 (ab 0 + 96#64) .full bufB ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo (ab 0 + 112#64) .full pad16) ⊢ |==> ptsToUninit (ab 0 + 80#64) 48 := by
          have h := bupd_reclaim_u64x4_pad16 (ab 0 + 80#64) resultOkNeg2Word (BitVec.ofNat 64 capB)
            bufB (BitVec.ofNat 64 bs.length) pad16 hpad16
          rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 80#64 8#64,
              show (ab 0 + 80#64) + 16#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 80#64 16#64,
              show (ab 0 + 80#64) + 24#64 = ab 0 + 104#64 from BitVec.add_assoc (ab 0) 80#64 24#64,
              show (ab 0 + 80#64) + 32#64 = ab 0 + 112#64 from BitVec.add_assoc (ab 0) 80#64 32#64] at h
          exact h
        prog_steps_block
        prog_branch
        prog_steps_block
        let Fbase : SepProp :=
          ptsToU64 (ab 0 + 80#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 capB) ∗
          ptsToU64 (ab 0 + 96#64) .full bufB ∗
          ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo (ab 0 + 112#64) .full pad16 ∗
          DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
          ptsTo 1#64 dqPath [] ∗
          ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ ctx ∗
          ptsToUninit x8 72 ∗
          ptsToU64 x0 .full selfPtr ∗ ptsToU8 (x0 + 8#64) .full 0#8 ∗ ptsToUninit (x0 + 9#64) 7 ∗
          m.Block x0 16 ∗ ptsToUninit (ab 0) 8
        by_cases hc0 : capB = 0
        · subst hc0
          have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hbs_nil
          simp only [↓reduceIte, List.length_nil]
          have hnil_intro : (emp : SepProp) ⊢ ptsTo bufB .full [] := by rw [ptsTo_nil]; exact Entails.rfl
          refine wpProgOps_call_ext_sret (P := prog) (ext := ext) (nArgs := 2)
            (preFn := tryFromPre (ab 0 + 8#64, bufB, [], physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
            (postFn := tryFromPost (ab 0 + 8#64, bufB, [], physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
            (sretPtr := ab 0 + 8#64) (xs := [bufB, 0#64]) (F := Fbase)
            rfl
            (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 2 2 _ (ab 0 + 8#64, bufB, [], physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)))
            rfl rfl ?_ ?_
          · dsimp only [tryFromPre, Fbase]
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hab8_72, by omega, hlen_fc, by omega, by omega⟩ Entails.rfl))
            sep_rw [hnil_intro]; sep_cancel
          · dsimp only [tryFromPost, Fbase]
            simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
            refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
            rw [ptsTo_nil]
            prog_steps_block
            sep_rw [idKpResultOwn_to_pollReady m.Block (ab 0 + 8#64) (StoresDefs.tryFromIdentityKeyPair [])]
            refine Entails.trans ?_ (hCopy72 _ pa' sa' _ heval.symm (by omega) (by omega) hF48_some)
            sep_cancel
        · simp only [hc0, ↓reduceIte]
          refine wpProgOps_call_ext_sret (P := prog) (ext := ext) (nArgs := 2)
            (preFn := tryFromPre (ab 0 + 8#64, bufB, bs, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
            (postFn := tryFromPost (ab 0 + 8#64, bufB, bs, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
            (sretPtr := ab 0 + 8#64) (xs := [bufB, BitVec.ofNat 64 bs.length])
            (F := Fbase ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs.length) (capB - bs.length) ∗ m.Block bufB capB)
            rfl
            (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 2 2 _ (ab 0 + 8#64, bufB, bs, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)))
            rfl rfl ?_ ?_
          · dsimp only [tryFromPre, Fbase]
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hab8_72, by omega, hlen_fc, by omega, by omega⟩ Entails.rfl))
            sep_cancel
          · dsimp only [tryFromPost]
            simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
            refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
            prog_steps_block
            have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
              Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
            rw [hcap_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hbuf_uninit := bupd_reclaim_vec_buf bufB bs capB hleB h63B
            refine wpProgOps_call_ext_gpr0_bupd (P := prog) (ext := ext) (nArgs := 3)
              (preFn := deallocPre (bufB, capB, pa', sa'))
              (postFn := deallocPost (bufB, capB, pa', sa'))
              (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
              (F := Fbase ∗ IdentityKeyPairResultOwn m.Block (ab 0 + 8#64) (StoresDefs.tryFromIdentityKeyPair bs))
              rfl (Arm64EnvCtx.withCallFam_self ext2 3 3 _ (bufB, capB, pa', sa'))
              rfl rfl ?_ ?_
            · dsimp only [deallocPre]
              refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
              refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs.length) (capB - bs.length)) ∗ (m.Block bufB capB ∗ m.Heap pa' sa' ∗ (Fbase ∗ IdentityKeyPairResultOwn m.Block (ab 0 + 8#64) (StoresDefs.tryFromIdentityKeyPair bs)))) ?_
              refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
            · dsimp only [deallocPost, Fbase]
              dsimp only [wpOps, wpTerm, envGetList, envGet]
              sep_rw [idKpResultOwn_to_pollReady m.Block (ab 0 + 8#64) (StoresDefs.tryFromIdentityKeyPair bs)]
              refine Entails.trans ?_ (hCopy72 _ pa' sa' _ heval.symm (by omega) (by omega) hF48_some)
              sep_cancel
  simpa [ext, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, idKpPollSymAddr] using hRes

end LibsignalBinary.Proofs.Cli.StoresIdentity1
