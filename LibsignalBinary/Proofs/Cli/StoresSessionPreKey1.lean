/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims

/-! # `libsignal_cli::stores` `SessionFiles` & PreKey Trait / Relocation Infrastructure (`Cli.StoresSessionPreKey1`)
Shared `dyn Future` vtable `.rodata` lemmas, stack-to-`sret` relocation combinators, `drop_glue<SPE>`
copy-word helper, and `AbiCallOk` contracts for the 5 `SessionFiles`/`SignedPreKeyFiles`/`OneTimePreKeyFiles`
async trait methods in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToU128_split64
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup bupd_intro)
open Carbon.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice roDataAtomLoaded_extract_subslice roDataAtomLoaded_extract_abs64)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rustNoAllocShimSpec_frameX16
  rustNoAllocShimSpec_frameX30 rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag isSpeStringTag SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own PreKeyRecordOwn ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (SignedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (cliDropGlueGetIdentityClosureAtom cliDropGlueSpeAtom
  cliDropGlueSpeJtAtom reaches_bind_framed CsAboveX19)
open LibsignalBinary.Proofs.Cli.StoresDefs (DirValidRead dirGetOpt BoxedFuture16IdOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1
  CliStoresCodeCtxPart2 CliStoresDataCtxPart1 CliStoresDataCtxPart2 CliStoresLoadedCtx CliStoresExtDeps)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_85Atom lanon_003f00a79e91920624d59726495b7b90_86Atom
  lanon_003f00a79e91920624d59726495b7b90_87Atom lanon_003f00a79e91920624d59726495b7b90_89Atom
  lanon_003f00a79e91920624d59726495b7b90_91Atom
  libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtomId
  rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom
  rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom
  rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom
  rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom
  rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom
  rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom
  rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom
  rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

abbrev loadSessionVtableAtom := lanon_003f00a79e91920624d59726495b7b90_85Atom
abbrev storeSessionVtableAtom := lanon_003f00a79e91920624d59726495b7b90_86Atom
abbrev getSignedPreKeyVtableAtom := lanon_003f00a79e91920624d59726495b7b90_87Atom
abbrev getPreKeyVtableAtom := lanon_003f00a79e91920624d59726495b7b90_89Atom
abbrev removePreKeyVtableAtom := lanon_003f00a79e91920624d59726495b7b90_91Atom
abbrev loadSessionAtom := rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom
abbrev storeSessionAtom := rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom
abbrev getSignedPreKeyAtom := rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom
abbrev getPreKeyAtom := rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom
abbrev removePreKeyAtom := rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom
abbrev loadSessionPollAtom := rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom
abbrev storeSessionPollAtom := rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom
abbrev getSignedPreKeyPollAtom := rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom
abbrev getPreKeyPollAtom := rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom
abbrev removePreKeyPollAtom := rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom

/-! ## 1. `dyn Future` Vtables & Byte/Word Splitting Helpers -/

theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  (Entails.of_eq (pers_dup ctx)).trans (sepConj_mono ha hb)

/-- `32`-byte `dyn Future` vtable layout at `vtAddr`: `(drop_in_place, size, align = 8, poll)`. -/
@[expose] def DynFutureVtableLoaded (pl : LinkPlacement) (vtAtom : ObjDataAtom)
    (pollAtom : CodeAtom) (futSize : Nat) : SepProp :=
  let vtAddr := pl.atomAddr vtAtom.id
  ⌜vtAddr.toNat % 8 = 0 ∧ vtAddr.toNat + 32 ≤ 2 ^ 48⌝ ∗
  ptsToU64 vtAddr .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
  ptsToU64 (vtAddr + 0x08#64) .discarded (BitVec.ofNat 64 futSize) ∗
  ptsToU64 (vtAddr + 0x10#64) .discarded 8#64 ∗
  ptsToU64 (vtAddr + 0x18#64) .discarded (pl.atomAddr pollAtom.id)

theorem dyn_future_vtable_of_rodata (pl : LinkPlacement) (vtAtom : ObjDataAtom)
    (pollAtom : CodeAtom) (futSize : Nat)
    (halign : Nat.max vtAtom.align 1 = 8 := by decide) (hsz : vtAtom.size = 32 := by decide)
    (hok : Carbon.ObjLink.checkRODataRelocs vtAtom = true := by decide)
    (hrel0 : Carbon.ObjLink.relocSiteAt vtAtom.relocs 0x00 =
      some { offset := 0x00, kind := .abs64, target := .atom cliDropGlueGetIdentityClosureAtom.id 0, addend := 0 } := by decide)
    (hrel18 : Carbon.ObjLink.relocSiteAt vtAtom.relocs 0x18 =
      some { offset := 0x18, kind := .abs64, target := .atom pollAtom.id 0, addend := 0 } := by decide)
    (hb8 : Carbon.Pure.readSlice (Carbon.ObjLink.realizeRODataBytes vtAtom pl) 0x08 8 = leBytes64 (BitVec.ofNat 64 futSize) := by rfl)
    (hb10 : Carbon.Pure.readSlice (Carbon.ObjLink.realizeRODataBytes vtAtom pl) 0x10 8 = leBytes64 8#64 := by rfl) :
    RODataAtomLoaded vtAtom pl ⊢ DynFutureVtableLoaded pl vtAtom pollAtom futSize := by
  have hb := roDataAtomLoaded_bounds vtAtom pl; rw [halign, hsz] at hb
  have h0 := roDataAtomLoaded_extract_abs64 vtAtom pl 0x00 (.atom cliDropGlueGetIdentityClosureAtom.id 0) 0 hok hrel0
  have h8 := roDataAtomLoaded_extract_subslice vtAtom pl 0x08 8 hok (by omega); rw [hb8] at h8
  have h10 := roDataAtomLoaded_extract_subslice vtAtom pl 0x10 8 hok (by omega); rw [hb10] at h10
  have h18 := roDataAtomLoaded_extract_abs64 vtAtom pl 0x18 (.atom pollAtom.id 0) 0 hok hrel18
  simp only [BitVec.add_zero, LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero] at h0 h8 h10 h18
  exact pers_pair hb (pers_pair h0 (pers_pair h8 (pers_pair h10 h18)))

theorem load_session_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl loadSessionVtableAtom loadSessionPollAtom 24 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl loadSessionVtableAtom loadSessionPollAtom 24)
theorem store_session_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl storeSessionVtableAtom storeSessionPollAtom 32 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl storeSessionVtableAtom storeSessionPollAtom 32)
theorem get_signed_pre_key_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getSignedPreKeyVtableAtom getSignedPreKeyPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getSignedPreKeyVtableAtom getSignedPreKeyPollAtom 16)
theorem get_pre_key_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getPreKeyVtableAtom getPreKeyPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getPreKeyVtableAtom getPreKeyPollAtom 16)
theorem remove_pre_key_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl removePreKeyVtableAtom removePreKeyPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl removePreKeyVtableAtom removePreKeyPollAtom 16)

theorem dirGetOpt_length_le_file_cap {entries : FsPath → Option FsEntry}
    {dirBytes : List (BitVec 8)} {changed : List (List (BitVec 8) × List (BitVec 8))}
    {nameBytes bs : List (BitVec 8)}
    (hvalid : DirValidRead entries dirBytes changed nameBytes)
    (hget : dirGetOpt entries dirBytes changed nameBytes = some bs) : bs.length ≤ FILE_CAP := by
  unfold DirValidRead at hvalid; unfold dirGetOpt at hget
  cases hlk : StoresDefs.dirLookup changed nameBytes <;> rw [hlk] at hvalid hget
  · cases hent : entries (normalizePath (Carbon.cStringOfBytes (StoresDefs.dirEffectivePath dirBytes nameBytes))) <;> rw [hent] at hget
    · simp at hget; subst hget; decide
    · rename_i e; cases e with
      | dir => simp at hget
      | file content => by_cases hle : content.length ≤ FILE_CAP <;> simp [hle] at hget; subst hget; exact hle
  · simp at hvalid hget; subst hget; exact hvalid

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem leBytes64_word64_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := rfl; have h1 : (leBytes64 v1).length = 8 := rfl
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by omega)
  unfold ptsToU64; rw [h0] at happ; exact happ.symm
theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) =
      ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) := by
  have h0 : (leBytes32 v0).length = 4 := rfl; have h1 : (leBytes32 v1).length = 4 := rfl
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by omega)
  unfold ptsToU32; rw [h0] at happ; exact happ.symm
theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  rw [ptsToU128_split64]
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64; rw [BitVec.getElem_extractLsb', Nat.zero_add]; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi64, ↓reduceIte]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64; rw [BitVec.getElem_extractLsb']; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
      show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  rw [hlo, hhi]
theorem split_ptsTo_word64 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 8 + n) (hbnd : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  have hbs : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hw : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8) (by simp [hlen]; omega)
  unfold ptsToU64; rw [← hbs, show (bs.take 8).length = 8 by simp [hlen], ← hw] at happ; exact happ
theorem split_ptsTo_word128 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) := by
  have hbs : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have hw : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hlen]; omega)
  unfold ptsToU128; rw [← hbs, show (bs.take 16).length = 16 by simp [hlen], ← hw] at happ; exact happ

/-! ## 2. `Relocatable`, `HeadRelocatable`, & Shared Record Instances -/

theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

@[expose] def Relocatable (sz : Nat) (P : BitVec 64 → SepProp) : Prop :=
  ∀ ptr : BitVec 64, ptr.toNat + sz ≤ 2 ^ 64 →
    P ptr ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = sz ∧
          (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst)⌝ ∗
        ptsTo ptr .full bs ∗ H

@[expose] def HeadRelocatable (sz : Nat) (okW0 : BitVec 64 → Prop)
    (P : BitVec 64 → SepProp) : Prop :=
  ∀ ptr : BitVec 64, ptr.toNat + sz ≤ 2 ^ 64 →
    P ptr ⊢
      ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
        ⌜okW0 w0 ∧ bsTail.length = sz - 8 ∧
          (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢ P dst)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H

theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2; have := (ptr + BitVec.ofNat 64 n1).isLt; omega
  · have hmod1 : (BitVec.ofNat 64 n1).toNat = n1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hmod1, Nat.mod_eq_of_lt (by omega)]; omega

theorem relocatable_ptsTo {sz : Nat} (bs : List (BitVec 8)) (hlen : bs.length = sz) :
    Relocatable sz (fun p => ptsTo p .full bs) := by
  intro ptr _
  apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ emp)
  refine Entails.trans ?_ (pure_intro_left ⟨hlen, fun _ _ => by sep_cancel⟩); sep_cancel
theorem relocatable_ptsToU8 (v : BitVec 8) : Relocatable 1 (fun p => ptsToU8 p .full v) := relocatable_ptsTo [v] rfl
theorem relocatable_ptsToU32 (v : BitVec 32) : Relocatable 4 (fun p => ptsToU32 p .full v) := relocatable_ptsTo (leBytes32 v) rfl
theorem relocatable_ptsToU64 (v : BitVec 64) : Relocatable 8 (fun p => ptsToU64 p .full v) := relocatable_ptsTo (leBytes64 v) rfl

theorem Relocatable.congr {sz : Nat} {P Q : BitVec 64 → SepProp}
    (hPQ : ∀ p, p.toNat + sz ≤ 2 ^ 64 → (P p ⊢ Q p) ∧ (Q p ⊢ P p))
    (hP : Relocatable sz P) : Relocatable sz Q := by
  intro ptr hptr; refine Entails.trans (hPQ ptr hptr).2 (Entails.trans (hP ptr hptr) ?_)
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H; apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst => Entails.trans (hrec dst hdst) (hPQ dst hdst).1⟩

theorem Relocatable.frame_const {sz : Nat} {P : BitVec 64 → SepProp} (R : SepProp)
    (hP : Relocatable sz P) : Relocatable sz (fun p => P p ∗ R) := by
  intro ptr hptr; refine Entails.trans (sepConj_mono (hP ptr hptr) Entails.rfl) ?_
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bs.length = sz ∧ ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst
  refine Entails.trans (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ (H ∗ R))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ (H ∗ R))
  exact pure_intro_left ⟨hlen, fun dst hdst =>
    (by sep_perm : (ptsTo dst .full bs ∗ (H ∗ R)) ⊢ (ptsTo dst .full bs ∗ H) ∗ R).trans (sepConj_mono (hrec dst hdst) Entails.rfl)⟩

theorem Relocatable.bound_pure_left {sz : Nat} {P : BitVec 64 → SepProp} (φ : Prop)
    (hP : φ → Relocatable sz P) : Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64 ∧ φ⌝ ∗ P p) := by
  intro ptr hptr; apply pure_sepConj_elim_left; rintro ⟨_, hφ⟩; refine Entails.trans (hP hφ ptr hptr) ?_
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H; apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst => (hrec dst hdst).trans (pure_intro_left ⟨hdst, hφ⟩)⟩

theorem Relocatable.bound_left {sz : Nat} {P : BitVec 64 → SepProp} (hP : Relocatable sz P) :
    Relocatable sz (fun p => ⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗ P p) :=
  Relocatable.congr (fun _ _ => ⟨pure_sepConj_elim_left fun ⟨h, _⟩ => pure_intro_left h,
    pure_sepConj_elim_left fun h => pure_intro_left ⟨h, trivial⟩⟩) (Relocatable.bound_pure_left True fun _ => hP)

theorem Relocatable.sepExists {α : Type} {sz : Nat} {P : α → BitVec 64 → SepProp}
    (hP : ∀ x, Relocatable sz (P x)) : Relocatable sz (fun p => ∃ₛ x : α, P x p) := by
  intro ptr hptr; apply sepExists_elim; intro x; refine Entails.trans (hP x ptr hptr) ?_
  apply sepExists_elim; intro bs; apply sepExists_elim; intro H; apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, fun dst hdst => Entails.trans (hrec dst hdst) (sepExists_intro (fun y => P y dst) x)⟩

theorem Relocatable.seq {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) :
    Relocatable (n1 + n2) (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) := by
  intro ptr hptr
  refine Entails.trans (sepConj_mono (h1 ptr (by omega)) (h2 (ptr + BitVec.ofNat 64 n1) (add_ofNat_bound hptr))) ?_
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [Carbon.sepConj_comm, Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs2
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H2
  let φ1 := bs1.length = n1 ∧ ∀ dst : BitVec 64, dst.toNat + n1 ≤ 2 ^ 64 → (ptsTo dst .full bs1 ∗ H1) ⊢ P1 dst
  let φ2 := bs2.length = n2 ∧ ∀ dst : BitVec 64, dst.toNat + n2 ≤ 2 ^ 64 → (ptsTo dst .full bs2 ∗ H2) ⊢ P2 dst
  refine Entails.trans (by sep_perm : ((⌜φ2⌝ ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full bs2 ∗ H2) ∗ (⌜φ1⌝ ∗ ptsTo ptr .full bs1 ∗ H1)) ⊢
    ⌜φ1⌝ ∗ ⌜φ2⌝ ∗ ((ptsTo ptr .full bs1 ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full bs2) ∗ (H1 ∗ H2))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen1, hrec1⟩; apply pure_sepConj_elim_left; rintro ⟨hlen2, hrec2⟩
  have htot : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [show (ptsTo ptr .full bs1 ∗ ptsTo (ptr + BitVec.ofNat 64 n1) .full bs2) = ptsTo ptr .full (bs1 ++ bs2) by rw [ptsTo_append htot, hlen1]]
  apply Entails.trans _ (sepExists_intro _ (bs1 ++ bs2)); apply Entails.trans _ (sepExists_intro _ (H1 ∗ H2))
  refine pure_intro_left ⟨by simp [hlen1, hlen2], fun dst hdst => ?_⟩
  rw [show ptsTo dst .full (bs1 ++ bs2) = (ptsTo dst .full bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) .full bs2) by rw [ptsTo_append htot, hlen1]]
  exact (by sep_perm : _ ⊢ (ptsTo dst .full bs1 ∗ H1) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) .full bs2 ∗ H2)).trans
    (sepConj_mono (hrec1 dst (by omega)) (hrec2 (dst + BitVec.ofNat 64 n1) (add_ofNat_bound hdst)))

theorem HeadRelocatable.congr {sz : Nat} {okW0 : BitVec 64 → Prop} {P Q : BitVec 64 → SepProp}
    (hPQ : ∀ p, p.toNat + sz ≤ 2 ^ 64 → (P p ⊢ Q p) ∧ (Q p ⊢ P p))
    (hP : HeadRelocatable sz okW0 P) : HeadRelocatable sz okW0 Q := by
  intro ptr hptr; refine Entails.trans (hPQ ptr hptr).2 (Entails.trans (hP ptr hptr) ?_)
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hok, hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hok, hlen, fun dst hdst => (hrec dst hdst).trans (hPQ dst hdst).1⟩

theorem HeadRelocatable.weaken_ok {sz : Nat} {ok1 ok2 : BitVec 64 → Prop} {P : BitVec 64 → SepProp}
    (hw : ∀ w, ok1 w → ok2 w) (hP : HeadRelocatable sz ok1 P) : HeadRelocatable sz ok2 P := by
  intro ptr hptr; refine Entails.trans (hP ptr hptr) ?_
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hok, hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hw w0 hok, hlen, hrec⟩

theorem HeadRelocatable.bound_pure_left {sz : Nat} {okW0 : BitVec 64 → Prop}
    {P : BitVec 64 → SepProp} (φ : Prop) (hP : φ → HeadRelocatable sz okW0 P) :
    HeadRelocatable sz okW0 (fun p => ⌜p.toNat + sz ≤ 2 ^ 64 ∧ φ⌝ ∗ P p) := by
  intro ptr hptr; apply pure_sepConj_elim_left; rintro ⟨_, hφ⟩; refine Entails.trans (hP hφ ptr hptr) ?_
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hok, hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hok, hlen, fun dst hdst => (hrec dst hdst).trans (pure_intro_left ⟨hdst, hφ⟩)⟩

theorem HeadRelocatable.sepExists {α : Type} {sz : Nat} {okW0 : BitVec 64 → Prop}
    {P : α → BitVec 64 → SepProp} (hP : ∀ x, HeadRelocatable sz okW0 (P x)) :
    HeadRelocatable sz okW0 (fun p => ∃ₛ x : α, P x p) := by
  intro ptr hptr; apply sepExists_elim; intro x; refine Entails.trans (hP x ptr hptr) ?_
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hok, hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hok, hlen, fun dst hdst => (hrec dst hdst).trans (sepExists_intro (fun y => P y dst) x)⟩

theorem HeadRelocatable.of_word_tail {nTail : Nat} (okW0 : BitVec 64 → Prop)
    {w0 : BitVec 64} {Q : BitVec 64 → SepProp} (P : BitVec 64 → SepProp)
    (hok : okW0 w0) (hQ : Relocatable nTail Q)
    (hPQ : ∀ p, p.toNat + (8 + nTail) ≤ 2 ^ 64 →
      ((ptsToU64 p .full w0 ∗ Q (p + 8#64)) ⊢ P p) ∧ (P p ⊢ ptsToU64 p .full w0 ∗ Q (p + 8#64))) :
    HeadRelocatable (8 + nTail) okW0 P := by
  intro ptr hptr; refine Entails.trans (hPQ ptr hptr).2 (Entails.trans (sepConj_mono_right _ (hQ (ptr + 8#64) (add_ofNat_bound hptr))) ?_)
  rw [Carbon.sepConj_comm, Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bs.length = nTail ∧ ∀ dst : BitVec 64, dst.toNat + nTail ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst
  refine Entails.trans (by sep_perm : ((⌜φ⌝ ∗ ptsTo (ptr + 8#64) .full bs ∗ H) ∗ ptsToU64 ptr .full w0) ⊢
    ⌜φ⌝ ∗ (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bs ∗ H)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bs); apply Entails.trans _ (sepExists_intro _ H)
  refine pure_intro_left ⟨hok, by omega, fun dst hdst => ?_⟩
  exact (by sep_perm : _ ⊢ ptsToU64 dst .full w0 ∗ (ptsTo (dst + 8#64) .full bs ∗ H)).trans
    ((sepConj_mono_right _ (hrec (dst + 8#64) (add_ofNat_bound hdst))).trans (hPQ dst hdst).1)

theorem relocatable_vecHdr24 (w0 w1 w2 : BitVec 64) :
    Relocatable 24 (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) := by
  refine Relocatable.congr (fun p _ => ?_) ((relocatable_ptsToU64 w0).seq ((relocatable_ptsToU64 w1).seq (relocatable_ptsToU64 w2)))
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩

theorem relocatable_vecHdr_gen (φ : Prop) (w0 w1 w2 : BitVec 64) (R : SepProp) :
    Relocatable 24 (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ R) :=
  Relocatable.congr (fun _ _ => ⟨by sep_perm, by sep_perm⟩)
    (Relocatable.bound_pure_left φ fun _ => (relocatable_vecHdr24 w0 w1 w2).frame_const R)

theorem relocatable_rustVecU8Own (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    Relocatable 24 (fun p => RustVecU8Own block p .full bs) :=
  Relocatable.sepExists fun _ => Relocatable.sepExists fun _ => relocatable_vecHdr_gen _ _ _ _ _

theorem cap_ne_neg1 {cap : Nat} (h63 : cap < 2 ^ 63) : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
theorem cap_ne_neg2 {cap : Nat} (h63 : cap < 2 ^ 63) : BitVec.ofNat 64 cap ≠ resultOkNeg2Word := by
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega

theorem headRelocatable_vecPrefix {nRest : Nat} {Q : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (hQ : Relocatable nRest Q) :
    HeadRelocatable (24 + nRest) (fun w => w ≠ vecNoneNicheWord ∧ w ≠ resultOkNeg2Word)
      (fun p => RustVecU8Own block p .full bs ∗ Q (p + 24#64)) := by
  intro ptr hptr; dsimp only; unfold RustVecU8Own
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle, h63, hne0, hbuf⟩
  let R := if cap = 0 then emp else ptsTo bufPtr .full bs ∗
    (if Dfrac.full = Dfrac.full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
  let Psub : BitVec 64 → SepProp := fun p =>
    ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
    (ptsToU64 (p + 8#64) .full bufPtr ∗ (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ R) ∗ Q (p + 24#64))
  have hsub : HeadRelocatable (8 + (16 + nRest)) (fun w => w ≠ vecNoneNicheWord ∧ w ≠ resultOkNeg2Word) Psub := by
    refine HeadRelocatable.of_word_tail (nTail := 16 + nRest) _ Psub ⟨cap_ne_neg1 h63, cap_ne_neg2 h63⟩
      (((relocatable_ptsToU64 bufPtr).seq ((relocatable_ptsToU64 (BitVec.ofNat 64 bs.length)).frame_const R)).seq hQ) (fun p _ => ?_)
    dsimp only [Psub]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega, show (p + 8#64) + 16#64 = p + 24#64 by bv_omega]
    exact ⟨by sep_perm, by sep_perm⟩
  rw [show 8 + (16 + nRest) = 24 + nRest by omega] at hsub
  refine Entails.trans (by dsimp only [Psub, R]; sep_perm : _ ⊢ Psub ptr) (Entails.trans (hsub ptr hptr) ?_)
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bsT; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hok, hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bsT); apply Entails.trans _ (sepExists_intro _ H)
  refine pure_intro_left ⟨hok, hlen, fun dst hdst => Entails.trans (hrec dst hdst) ?_⟩; dsimp only [Psub, R]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
  exact (pure_intro_left (And.intro (by omega : dst.toNat + 24 ≤ 2 ^ 64) (And.intro hle (And.intro h63 (And.intro hne0 hbuf))))).trans (by sep_perm)

private theorem speTag_ne_neg2 {tag : Nat} (hle : tag ≤ 34) :
    speTagBaseWord + BitVec.ofNat 64 tag ≠ resultOkNeg2Word := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega

theorem headRelocatable_speAnyOwn (block : BitVec 64 → Nat → SepProp) :
    HeadRelocatable 48 (· ≠ resultOkNeg2Word)
      (fun p => SignalProtocolErrorAnyOwn block p .full) := by
  refine HeadRelocatable.sepExists fun rv => ?_
  cases rv with
  | copy tag payload40 =>
    exact HeadRelocatable.bound_pure_left _ fun ⟨hc, hl⟩ => by
      have htag : tag ≤ 34 := by simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1
      exact HeadRelocatable.of_word_tail (nTail := 40) (· ≠ resultOkNeg2Word) _
        (speTag_ne_neg2 htag) (relocatable_ptsTo payload40 hl) fun _ _ => ⟨Entails.rfl, Entails.rfl⟩
  | withString tag strBytes tail16 =>
    exact HeadRelocatable.bound_pure_left _ fun ⟨hs, hl⟩ => by
      have htag : tag ≤ 34 := by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hs; omega
      refine HeadRelocatable.of_word_tail (nTail := 40) (· ≠ resultOkNeg2Word) _ (speTag_ne_neg2 htag)
        ((relocatable_rustVecU8Own block strBytes).seq (relocatable_ptsTo tail16 hl)) fun p _ => ?_
      rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show (p + 8#64) + 24#64 = p + 32#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩
  | sessionNotFound addrOpt tail =>
    cases addrOpt with
    | none =>
      exact HeadRelocatable.bound_pure_left _ fun hl =>
        HeadRelocatable.of_word_tail (nTail := 40) (· ≠ resultOkNeg2Word) _ (by decide) (relocatable_ptsTo tail hl) fun _ _ => ⟨Entails.rfl, Entails.rfl⟩
    | some nameBytes =>
      exact HeadRelocatable.bound_pure_left _ fun hl =>
        (headRelocatable_vecPrefix (nRest := 24) block nameBytes (relocatable_ptsTo tail hl)).weaken_ok fun _ h => h.2

theorem headRelocatable_preKeyRecordOwn (block : BitVec 64 → Nat → SepProp)
    (pubBs privBs : List (BitVec 8)) (pkId : BitVec 32) :
    HeadRelocatable 56 (· ≠ vecNoneNicheWord)
      (fun p => PreKeyRecordOwn block p .full pubBs privBs pkId) := by
  unfold PreKeyRecordOwn; refine HeadRelocatable.sepExists fun pad => HeadRelocatable.bound_pure_left _ fun hl => ?_
  let Q : BitVec 64 → SepProp := fun q => RustVecU8Own block q .full privBs ∗ ptsToU32 (q + 24#64) .full pkId ∗ ptsTo (q + 28#64) .full pad
  have hQ : Relocatable 32 Q := Relocatable.congr
    (fun q _ => by dsimp only [Q]; rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 4 = 4#64 from rfl,
      show (q + 24#64) + 4#64 = q + 28#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩)
    ((relocatable_rustVecU8Own block privBs).seq ((relocatable_ptsToU32 pkId).seq (relocatable_ptsTo pad hl)))
  refine HeadRelocatable.congr (fun p _ => ?_) ((headRelocatable_vecPrefix block pubBs hQ).weaken_ok fun _ h => h.1)
  dsimp only [Q]; rw [show (p + 24#64) + 24#64 = p + 48#64 by bv_omega, show (p + 24#64) + 28#64 = p + 52#64 by bv_omega]
  exact ⟨by sep_perm, by sep_perm⟩

theorem headRelocatable_signedPreKeyRecordStructureOwn (block : BitVec 64 → Nat → SepProp)
    (rec : SignedPreKeyRecordStructure) :
    HeadRelocatable 88 (· ≠ vecNoneNicheWord)
      (fun p => SignedPreKeyRecordStructureOwn block p .full rec) := by
  unfold SignedPreKeyRecordStructureOwn; refine HeadRelocatable.sepExists fun pad4 => HeadRelocatable.bound_pure_left _ fun hl => ?_
  let Q : BitVec 64 → SepProp := fun q =>
    RustVecU8Own block q .full rec.privateKey ∗ RustVecU8Own block (q + 24#64) .full rec.signature ∗
    ptsToU64 (q + 48#64) .full rec.timestamp ∗ ptsToU32 (q + 56#64) .full rec.id ∗ ptsTo (q + 60#64) .full pad4
  have hQ : Relocatable 64 Q := Relocatable.congr
    (fun q _ => by dsimp only [Q]; rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl,
      show BitVec.ofNat 64 4 = 4#64 from rfl, show (q + 24#64) + 24#64 = q + 48#64 by bv_omega,
      show (q + 48#64) + 8#64 = q + 56#64 by bv_omega, show (q + 56#64) + 4#64 = q + 60#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩)
    ((relocatable_rustVecU8Own block rec.privateKey).seq ((relocatable_rustVecU8Own block rec.signature).seq
      ((relocatable_ptsToU64 rec.timestamp).seq ((relocatable_ptsToU32 rec.id).seq (relocatable_ptsTo pad4 hl)))))
  refine HeadRelocatable.congr (fun p _ => ?_) ((headRelocatable_vecPrefix block rec.publicKey hQ).weaken_ok fun _ h => h.1)
  dsimp only [Q]; rw [show (p + 24#64) + 24#64 = p + 48#64 by bv_omega, show (p + 24#64) + 48#64 = p + 72#64 by bv_omega,
    show (p + 24#64) + 56#64 = p + 80#64 by bv_omega, show (p + 24#64) + 60#64 = p + 84#64 by bv_omega]
  exact ⟨by sep_perm, by sep_perm⟩

/-! ## 3. `drop_glue<SPE>` Copy-Tag Helper & Five Async Trait Methods -/

/-- `drop_glue<SignalProtocolError>` (`cliDropGlueSpeAtom`) on a copy-tag discriminant word
`w0 ∈ {0x8000_0000_0000_000d, 0x8000_0000_0000_000e}`, requiring ONLY `ptsToU64 selfPtr .full w0`. -/
@[expose] def dropGlueSpeCopyWordSpec (selfPtr w0 : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ (w0 = 0x800000000000000d#64 ∨ w0 = 0x800000000000000e#64)⌝ ∗
    ptsToU64 selfPtr .full w0
  post := fun _ _ => ptsToU64 selfPtr .full w0

theorem dropGlueSpeCopyWordSpec_frameX16 (selfPtr w0 : BitVec 64) :
    (dropGlueSpeCopyWordSpec selfPtr w0).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueSpeCopyWordSpec_frameX30 (selfPtr w0 : BitVec 64) :
    (dropGlueSpeCopyWordSpec selfPtr w0).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem jt_pc_27 (jtStart : BitVec 64) :
    jtStart + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 27#64) <<< 2 = jtStart + 0xac#64 := by bv_omega
private theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (A ∗ B ∗ D) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_elim_right C D))) hk

set_option hygiene false in
local macro "prove_drop_copy_tag" idx:num "," offBv:term "," tagBv:term : tactic =>
  `(tactic| (
    have hslice : RODataAtomLoaded cliDropGlueSpeJtAtom pl ⊢
        ptsTo (pl.atomAddr libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtomId +
          $offBv) .discarded [27#8] := by
      change RODataAtomLoaded cliDropGlueSpeJtAtom pl ⊢ ptsTo (pl.atomAddr cliDropGlueSpeJtAtom.id + BitVec.ofNat 64 $idx) .discarded [27#8]
      have htake : (cliDropGlueSpeJtAtom.bytes.drop $idx).take 1 = [27#8] := by decide
      rw [← htake]; exact roDataAtomLoaded_extract_slice (by decide)
    have hdup := pers_pair (Entails.rfl (P := ctx)) (Entails.trans hro hslice)
    have hs_jt : ReachesAt onExit (pl.atomAddr cliDropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr cliDropGlueSpeAtom.id + 0xac#64)
        (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full $tagBv))
        (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ ptsToU64 rb0.x0 .full $tagBv) := by
      unfold ReachesAt
      refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) (by rw [sepConj_assoc]; exact Entails.rfl)) ?_
      sym_steps to 0x24; sym_branch _hbhi; sym_steps to 0x3c; sym_step; rw [jt_pc_27]
      sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_
    sym_open_inv as ⟨rb1, hsp1, hcs1⟩
    have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := by cases rb1; subst hsp1; rfl
    rw [hr1]; sym_steps; sym_stack_free; dsimp only [CsAboveX19] at hcs1
    rcases hcs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; sym_ret))

theorem cli_drop_glue_spe_copy_word_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) (selfPtr w0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeCopyWordSpec selfPtr w0) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSpeAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp0; dsimp only [dropGlueSpeCopyWordSpec]
  sym_open_inv as ⟨hx0, hw0⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
  rcases hw0 with rfl | rfl
  · prove_drop_copy_tag 13, 13#64, 0x800000000000000d#64
  · prove_drop_copy_tag 14, 14#64, 0x800000000000000e#64

/-- `SessionFiles::load_session(selfPtr @ x0, addrPtr @ x1) -> Pin<Box<dyn Future>>` (`24` B). -/
@[expose] def loadSessionSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr addrPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 32 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = addrPtr ∧
      mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr loadSessionVtableAtom.id⌝ ∗
    BoxedFuture24AddrOwn m.Block rb'.x0 selfPtr addrPtr 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)

theorem loadSessionSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr addrPtr : BitVec 64) (pa sa : Nat) :
    (loadSessionSpec m selfPtr addrPtr pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem loadSessionSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr addrPtr : BitVec 64) (pa sa : Nat) :
    (loadSessionSpec m selfPtr addrPtr pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem session_files_load_session_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr loadSessionAtom.id) ctx
      (loadSessionSpec m selfPtr addrPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven14 := hpl.no_veneers loadSessionAtom.id 0x14; have hven20 := hpl.no_veneers loadSessionAtom.id 0x20
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [loadSessionSpec]
  sym_open_inv as ⟨hx0, hx1, hphys, hslots⟩; subst hx0 hx1; sym_stack_alloc 32; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (24#64 : BitVec 64).toNat ∧ (24#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (24#64 : BitVec 64).toNat ∧
      mallocPhysCost (24#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (24#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture24AddrOwn
    simp only [show ∀ p : BitVec 64, (p + 16#64) + 1#64 = p + 17#64 from fun _ => by bv_omega, ← ptsToU64_pair_eq]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

/-- `SessionFiles::store_session(selfPtr @ x0, addrPtr @ x1, recPtr @ x2) -> Pin<Box<dyn Future>>` (`32` B). -/
@[expose] def storeSessionSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr addrPtr recPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = addrPtr ∧ rb.x2 = recPtr ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr storeSessionVtableAtom.id⌝ ∗
    BoxedFuture32Ptr3Own m.Block rb'.x0 selfPtr addrPtr recPtr 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)

theorem storeSessionSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s a r : BitVec 64) (pa sa : Nat) :
    (storeSessionSpec m s a r pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem storeSessionSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s a r : BitVec 64) (pa sa : Nat) :
    (storeSessionSpec m s a r pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem session_files_store_session_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr recPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr storeSessionAtom.id) ctx
      (storeSessionSpec m selfPtr addrPtr recPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded storeSessionAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven1c := hpl.no_veneers storeSessionAtom.id 0x1c; have hven28 := hpl.no_veneers storeSessionAtom.id 0x28
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [storeSessionSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hphys, hslots⟩; subst hx0 hx1 hx2; sym_stack_alloc 48; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture32Ptr3Own
    simp only [show ∀ p : BitVec 64, (p + 16#64) + 8#64 = p + 24#64 from fun _ => by bv_omega,
      show ∀ p : BitVec 64, (p + 24#64) + 1#64 = p + 25#64 from fun _ => by bv_omega, ← ptsToU64_pair_eq]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

/-- Shared `16`-byte `(self @ x0, id @ w1) -> Pin<Box<dyn Future>>` `AbiSpec` parameterized by vtable atom. -/
@[expose] def boxedFuture16IdTraitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vtAtom : ObjDataAtom) (selfPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 32 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = id ∧
      mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr vtAtom.id⌝ ∗
    BoxedFuture16IdOwn m.Block rb'.x0 selfPtr id 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)

theorem mov_w_id (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = BitVec.truncate 32 x := by
  change BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = _; rw [BitVec.zero_or]; ext i _; simp

set_option hygiene false in
local macro "prove_boxed16_id_trait" fnAtom:ident "," specDef:ident : tactic =>
  `(tactic| (
    have hcode : ctx ⊢ CodeAtomLoaded $fnAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
    have hven14 := hpl.no_veneers (CodeAtom.id $fnAtom) 0x14; have hven20 := hpl.no_veneers (CodeAtom.id $fnAtom) 0x20
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
    have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
    apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [$specDef:ident, boxedFuture16IdTraitSpec]
    sym_open_inv as ⟨hx0, hx1, hphys, hslots⟩; subst hx0 hx1; sym_stack_alloc 32; sym_steps; sym_call hshim; sym_steps
    have hpure_alloc : 1 ≤ (16#64 : BitVec 64).toNat ∧ (16#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (16#64 : BitVec 64).toNat ∧
        mallocPhysCost (16#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (16#64 : BitVec 64).toNat ≤ slotsAvail :=
      ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
    sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
    · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
    · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture16IdOwn
      simp only [mov_w_id, show ∀ p : BitVec 64, (p + 8#64) + 4#64 = p + 12#64 from fun _ => by bv_omega,
        show ∀ p : BitVec 64, (p + 12#64) + 1#64 = p + 13#64 from fun _ => by bv_omega]
      refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩))

abbrev getSignedPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m getSignedPreKeyVtableAtom
theorem getSignedPreKeySpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (getSignedPreKeySpec m s id pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem getSignedPreKeySpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (getSignedPreKeySpec m s id pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem signed_pre_key_files_get_signed_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyAtom.id) ctx
      (getSignedPreKeySpec m selfPtr id physAvail slotsAvail) := by
  prove_boxed16_id_trait getSignedPreKeyAtom, getSignedPreKeySpec

abbrev getPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m getPreKeyVtableAtom
theorem getPreKeySpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (getPreKeySpec m s id pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem getPreKeySpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (getPreKeySpec m s id pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem one_time_pre_key_files_get_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getPreKeyAtom.id) ctx
      (getPreKeySpec m selfPtr id physAvail slotsAvail) := by
  prove_boxed16_id_trait getPreKeyAtom, getPreKeySpec

abbrev removePreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m removePreKeyVtableAtom
theorem removePreKeySpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (removePreKeySpec m s id pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem removePreKeySpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (removePreKeySpec m s id pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem one_time_pre_key_files_remove_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr removePreKeyAtom.id) ctx
      (removePreKeySpec m selfPtr id physAvail slotsAvail) := by
  prove_boxed16_id_trait removePreKeyAtom, removePreKeySpec

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
