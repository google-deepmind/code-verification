/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresLoadSessDecomp
import GeneratedLean.VDec.CliV5StoresStoreSessDecomp
import GeneratedLean.VDec.CliV5StoresGetSpkDecomp
import GeneratedLean.VDec.CliV5StoresGetOpkDecomp
import GeneratedLean.VDec.CliV5StoresRmOpkDecomp
import GeneratedLean.VDec.CliV5DropGlueSpeDecomp

/-! # `libsignal_cli::stores` `SessionFiles` & PreKey Trait / Relocation Infrastructure (`Cli.StoresSessionPreKey1`)
Shared `dyn Future` vtable `.rodata` lemmas, stack-to-`sret` relocation combinators, `drop_glue<SPE>`
copy-word helper, and `AbiCallOk` contracts for the 5 `SessionFiles`/`SignedPreKeyFiles`/`OneTimePreKeyFiles`
async trait methods in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToU128_split64
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup bupd_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice roDataAtomLoaded_extract_subslice roDataAtomLoaded_extract_abs64)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag isSpeStringTag SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own PreKeyRecordOwn ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (SignedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (cliDropGlueGetIdentityClosureAtom cliDropGlueSpeAtom
  cliDropGlueSpeJtAtom)
open LibsignalBinary.Proofs.Cli.StoresDefs (DirValidRead dirGetOpt BoxedFuture16IdOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1
  CliStoresCodeCtxPart2 CliStoresDataCtxPart1 CliStoresDataCtxPart2 CliStoresLoadedCtx CliStoresExtDeps)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_85Atom lanon_003f00a79e91920624d59726495b7b90_86Atom
  lanon_003f00a79e91920624d59726495b7b90_87Atom lanon_003f00a79e91920624d59726495b7b90_89Atom
  lanon_003f00a79e91920624d59726495b7b90_91Atom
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
    (hok : AtomSep.ObjLink.checkRODataRelocs vtAtom = true := by decide)
    (hrel0 : AtomSep.ObjLink.relocSiteAt vtAtom.relocs 0x00 =
      some { offset := 0x00, kind := .abs64, target := .atom cliDropGlueGetIdentityClosureAtom.id 0, addend := 0 } := by decide)
    (hrel18 : AtomSep.ObjLink.relocSiteAt vtAtom.relocs 0x18 =
      some { offset := 0x18, kind := .abs64, target := .atom pollAtom.id 0, addend := 0 } := by decide)
    (hb8 : AtomSep.Pure.readSlice (AtomSep.ObjLink.realizeRODataBytes vtAtom pl) 0x08 8 = leBytes64 (BitVec.ofNat 64 futSize) := by rfl)
    (hb10 : AtomSep.Pure.readSlice (AtomSep.ObjLink.realizeRODataBytes vtAtom pl) 0x10 8 = leBytes64 8#64 := by rfl) :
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

theorem dirGetOpt_length_le_file_cap {tree : FsTree}
    {dirBytes : List (BitVec 8)} {changed : List (List (BitVec 8) × List (BitVec 8))}
    {nameBytes bs : List (BitVec 8)}
    (hvalid : DirValidRead tree dirBytes changed nameBytes)
    (hget : dirGetOpt tree.entries dirBytes changed nameBytes = some bs) : bs.length ≤ FILE_CAP := by
  unfold DirValidRead at hvalid; unfold dirGetOpt at hget
  cases hlk : StoresDefs.dirLookup changed nameBytes <;> rw [hlk] at hvalid hget
  · cases hent : tree.entries (normalizePath (AtomSep.cStringOfBytes (StoresDefs.dirEffectivePath dirBytes nameBytes))) <;> rw [hent] at hget
    · simp at hget; subst hget; decide
    · rename_i e; cases e with
      | dir | opaqueFile _ | symlink _ | opaqueSymlink _ => simp at hget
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
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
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
  have hw : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8) (by simp [hlen]; omega)
  unfold ptsToU64; rw [← hbs, show (bs.take 8).length = 8 by simp [hlen], ← hw] at happ; exact happ
theorem split_ptsTo_word128 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) := by
  have hbs : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have hw : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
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
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H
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
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs2
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H2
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
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H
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
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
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

#derive_abi_frames dropGlueSpeCopyWordSpec

section DropGlueSpeCopyWordV5

open ProofLib.V4 (SymId CallConvTable V4Fn)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints arm64V4Arch aapcs64CallConv
  FrameChunksAbLayout AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  checkArm64Atom fnUsesTlsBase isLiveAtomOffset arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr)
open GeneratedLean.VDec.CliV5DropGlueSpeDecomp (cliDropGlueSpe_cc cliDropGlueSpe_ccTable
  cliDropGlueSpe_hints cliDropGlueSpe_l1)

private abbrev copyWordEntrySym : SymId := 3

private def copyWordKeepOffs : List Nat := [0x0, 0x28, 0xac]

private def copyWordHints : Arm64AtomHints :=
  { cliDropGlueSpe_hints with
    callees := []
    blocks := cliDropGlueSpe_hints.blocks.map fun b =>
      if copyWordKeepOffs.contains b.off then b else { b with insnsLen := 0, dead := true } }

private def copyWordFn : V4Fn :=
  { cliDropGlueSpe_l1 with
    blocks := (cliDropGlueSpe_hints.blocks.zip cliDropGlueSpe_l1.blocks).map fun (h, b) =>
      if copyWordKeepOffs.contains h.off then b else { params := b.params, ops := [], term := .unreachable } }

private theorem copyWord_atom_ok :
    checkArm64Atom cliDropGlueSpeAtom cliDropGlueSpe_ccTable copyWordHints copyWordFn = true := by
  decide +kernel

private theorem copyWord_no_tls : fnUsesTlsBase copyWordFn = false := by decide +kernel

private theorem copyWord_no_live_call_reloc :
    ∀ r ∈ cliDropGlueSpeAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      ¬ isLiveAtomOffset copyWordHints r.offset := by
  have hall : cliDropGlueSpeAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      copyWordHints.blocks.all (fun b => b.dead || !(b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  intro r hr hkind ⟨b, hb, hnd, hlo, hhi⟩
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rw [hk] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 b hb
  rw [hnd] at h2
  have hlt : (decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    simp [hlo, hhi]
  simp [hlt] at h2

private def copyWordProg : MidProg :=
  MidProg.empty.add copyWordEntrySym
    { fn := copyWordFn
      cc := 0
      abPred := FrameChunksAbLayout copyWordHints.frameSize copyWordHints.chunks }

private def copyWordExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr cliDropGlueSpeJtAtom.id
    | 1 => pl.atomAddr cliDropGlueSpeAtom.id
    | _ => pl.atomAddr cliDropGlueSpeAtom.id
  callConvs := cliDropGlueSpe_ccTable
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem cli_spe_jt_byte_13 : (cliDropGlueSpeJtAtom.bytes.drop 13).take 1 = [27#8] := by decide
private theorem cli_spe_jt_byte_14 : (cliDropGlueSpeJtAtom.bytes.drop 14).take 1 = [27#8] := by decide

public theorem cli_drop_glue_spe_copy_word_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) (selfPtr w0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSpeAtom.id) ctx
      (dropGlueSpeCopyWordSpec selfPtr w0) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSpeAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded cliDropGlueSpeJtAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded cliDropGlueSpeAtom copyWordHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs fun r hr hk hlive =>
      False.elim (copyWord_no_live_call_reloc r hr hk hlive))
  let ext := copyWordExt pl
  let stackOf : SymId → Nat := fun s => if s == copyWordEntrySym then 32 else 0
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := fun _ _ _ _ _ h => h.elim
  have hLinked : Arm64ProgLinked onExit ctx copyWordProg ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliDropGlueSpe_cc)
      (show cliDropGlueSpe_ccTable.lookup 0 = some cliDropGlueSpe_cc by decide) ?_
    intro envCtx hSym hInd _ _
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit cliDropGlueSpeAtom pl ctx
      cliDropGlueSpe_ccTable cliDropGlueSpe_cc copyWordHints copyWordFn envCtx 0 (fun _ => 0)
      (by decide) (fun _ h => h) copyWord_no_tls hcode hven copyWord_atom_ok
      (fun _ _ => Nat.le_refl 0)
      (fun _ _ _ _ hmem => by simp [copyWordHints] at hmem)
      (hDataRefs := fun desc hmem => by
        simp [copyWordHints, cliDropGlueSpe_hints] at hmem; rcases hmem with rfl
        rw [hSym]; change pl.atomAddr cliDropGlueSpeAtom.id + 0#64 = pl.resolveTarget (.atom cliDropGlueSpeAtom.id 0) 0
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero])
      (hIndCalls := fun _ _ _ _ _ _ hcall => by rw [hInd] at hcall; exact hcall.elim)
      (hSyms := fun desc hmem => by
        simp [copyWordHints, cliDropGlueSpe_hints] at hmem; rcases hmem with rfl
        rw [hSym]; change pl.atomAddr cliDropGlueSpeJtAtom.id = pl.resolveTarget (.atom cliDropGlueSpeJtAtom.id 0) 0
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero])
  refine abiCallOk_of_wpProgCall_gpr (P := copyWordProg) (ext := ext) (tp := 0#64)
    (stackOf := stackOf) (flavor := .sysv) (sym := copyWordEntrySym) (ccId := 0)
    (nArgs := 1) (nRets := 1) hLinked
    (show cliDropGlueSpe_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) by decide)
    (Nat.le_refl _)
    (fun xs => match xs with
      | [x0] => ⌜x0 = selfPtr ∧ (w0 = 0x800000000000000d#64 ∨ w0 = 0x800000000000000e#64)⌝ ∗
          ptsToU64 selfPtr .full w0
      | _ => ⌜False⌝)
    (fun _ _ => ptsToU64 selfPtr .full w0)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, hw0⟩
  rcases hw0 with rfl | rfl
  · have hjt : ctx ⊢ ptsTo (pl.atomAddr cliDropGlueSpeJtAtom.id + BitVec.ofNat 64 13) .discarded [27#8] := by
      refine hro.trans ?_; rw [← cli_spe_jt_byte_13]; exact roDataAtomLoaded_extract_slice (by decide)
    refine Entails.trans (sepConj_mono_right _ (pers_pair Entails.rfl hjt)) ?_
    prog_inline; intro ab _; prog_steps
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
  · have hjt : ctx ⊢ ptsTo (pl.atomAddr cliDropGlueSpeJtAtom.id + BitVec.ofNat 64 14) .discarded [27#8] := by
      refine hro.trans ?_; rw [← cli_spe_jt_byte_14]; exact roDataAtomLoaded_extract_slice (by decide)
    refine Entails.trans (sepConj_mono_right _ (pers_pair Entails.rfl hjt)) ?_
    prog_inline; intro ab _; prog_steps
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel

end DropGlueSpeCopyWordV5

/-! ### Shared ProofLib V5 Trait-Method Boxing Infrastructure -/

section BoxedFutV5

open ProofLib.V4 (SymId CallConvId CallConvTable Val V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints arm64V4Arch aapcs64CallConv FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr)

private abbrev boxedFutEntrySym : SymId := 4

private def boxedFutStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (frameSize : Nat) : SymId → Nat
  | 1 => m.mallocStackNeed
  | 4 => frameSize + m.mallocStackNeed
  | _ => 0

private def noAllocShimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def rdlAllocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ MAX_MALLOC_REQ ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
          mallocPhysCost x0.toNat ≤ pa ∧ mallocSlotsCost x0.toNat ≤ sa⌝ ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [x0, _], [r0] =>
        ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit r0 x0.toNat ∗ m.Block r0 x0.toNat ∗
        m.Heap (pa - mallocPhysCost x0.toNat) (sa - mallocSlotsCost x0.toNat)
      | _, _ => ⌜False⌝)

private def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement)
    (entry : BitVec 64) (s : SymId) : BitVec 64 :=
  match hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match hints.dataRefs.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => entry

private def boxedFutExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hints : Arm64AtomHints) (fnAtom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) : Arm64EnvCtx where
  symAddr := symAddrOfHints hints pl (pl.atomAddr fnAtom.id)
  callConvs := ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ sp = noAllocShimV4Spec) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ pa sa, sp = rdlAllocV4Spec m pa sa)

private theorem boxedFutExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hints : Arm64AtomHints) (fnAtom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (frameSize : Nat)
    (hpl : CliStoresPlacement pl) (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hcc1 : ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false))
    (hcc2 : ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false))
    (hsym0 : symAddrOfHints hints pl (pl.atomAddr fnAtom.id) 0 = pl.symAddr rustNoAllocShimSym)
    (hsym1 : symAddrOfHints hints pl (pl.atomAddr fnAtom.id) 1 = pl.symAddr rustAllocSym) :
    Arm64ExtSound onExit ctx (boxedFutExt m hints fnAtom ccTable) (boxedFutStackOf m frameSize) .sysv := by
  intro s cId c sig sp hcall hcc hsig
  rcases hcall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩
  · have hc : c = aapcs64CallConv 0 0 0 0 false := Option.some.inj (hcc.symm.trans hcc1)
    subst hc
    have hs : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hs
    dsimp only [boxedFutExt]; rw [hsym0]
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  · have hc : c = aapcs64CallConv 2 1 0 0 false := Option.some.inj (hcc.symm.trans hcc2)
    subst hc
    have hs : sig = AtomSep.ABI.V2.CallSig.c 2 1 m.mallocStackNeed .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hs
    dsimp only [boxedFutExt]; rw [hsym1]
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)

private theorem ctx_entails_no_veneers {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt atom.id off = none) : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hno)

private theorem ptsToUninit_24_split (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 1 ∗ ptsToUninit (p + 17#64) 7) := by
  have h1 := AtomSep.ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)
  have h2 := AtomSep.ptsToUninit_add (addr := p + 16#64) (m := 1) (n := 7) (by decide)
  change ptsToUninit p (16 + 8) = _
  rw [h1, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, show (8 : Nat) = 1 + 7 from rfl, h2,
    show (p + 16#64) + BitVec.ofNat 64 1 = p + 17#64 by bv_omega]

private theorem ptsToUninit_32_split (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 7) := by
  have h1 := AtomSep.ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)
  have h2 := AtomSep.ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 8) (by decide)
  have h3 := AtomSep.ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 7) (by decide)
  change ptsToUninit p (16 + 16) = _
  rw [h1, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, show (16 : Nat) = 8 + 8 from rfl, h2,
    show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega, show (8 : Nat) = 1 + 7 from rfl, h3,
    show (p + 24#64) + BitVec.ofNat 64 1 = p + 25#64 by bv_omega]

private theorem ptsToUninit_16_split (p : BitVec 64) :
    ptsToUninit p 16 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 4 ∗ ptsToUninit (p + 12#64) 1 ∗ ptsToUninit (p + 13#64) 3) := by
  have h1 := AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)
  have h2 := AtomSep.ptsToUninit_add (addr := p + 8#64) (m := 4) (n := 4) (by decide)
  have h3 := AtomSep.ptsToUninit_add (addr := p + 12#64) (m := 1) (n := 3) (by decide)
  change ptsToUninit p (8 + 8) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (8 : Nat) = 4 + 4 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 4 = p + 12#64 by bv_omega, show (4 : Nat) = 1 + 3 from rfl, h3,
    show (p + 12#64) + BitVec.ofNat 64 1 = p + 13#64 by bv_omega]

/-- `SessionFiles::load_session(selfPtr @ x0, addrPtr @ x1) -> Pin<Box<dyn Future>>` (`24` B). -/
@[expose] public def loadSessionSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private def loadSessionProg : MidProg :=
  MidProg.empty.add boxedFutEntrySym
    { fn := GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_l2
      cc := 0
      abPred := FrameChunksAbLayout GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints.frameSize
        GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints.chunks }

public theorem session_files_load_session_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  let ext := boxedFutExt m GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints loadSessionAtom
    GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_ccTable
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven := ctx_entails_no_veneers (ctx := ctx) (atom := loadSessionAtom) (hpl.no_veneers loadSessionAtom.id)
  have hExt := boxedFutExt_sound m GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints loadSessionAtom
    GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_ccTable 32 hpl hext.runtimeCtx hext.mallocCtx
    (by decide) (by decide) (by change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _)
    (by change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _)
  have hLinked : Arm64ProgLinked onExit ctx loadSessionProg ext (boxedFutStackOf m 32) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
      (cc := GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_cc)
      (show GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_ccTable.lookup 0 =
        some GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_cc by decide) ?_
    intro envCtx hSym _ _ hCalls
    refine GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_lowerSoundWith
      onExit pl ctx envCtx m.mallocStackNeed (fun d => boxedFutStackOf m 32 d.sym) hcode hven ?_ ?_ ?_
    · intro d hd
      simp [GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints] at hd
      rcases hd with rfl | rfl | rfl <;> simp [boxedFutStackOf]
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      simp [GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
    · intro desc hmem
      simp [GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_hints] at hmem
      rcases hmem with rfl; rw [hSym]; rfl
  refine abiCallOk_of_wpProgCall_gpr (P := loadSessionProg) (ext := ext) (tp := 0#64)
    (stackOf := boxedFutStackOf m 32) (flavor := .sysv) (sym := boxedFutEntrySym) (ccId := 0)
    (nArgs := 2) (nRets := 2) hLinked
    (show GeneratedLean.VDec.CliV5StoresLoadSessDecomp.cliStoresLoadSess_ccTable.lookup 0 =
      some (aapcs64CallConv 2 2 0 0 false) by decide)
    (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = selfPtr ∧ x1 = addrPtr ∧ mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] => ⌜r1 = pl.atomAddr loadSessionVtableAtom.id⌝ ∗
          BoxedFuture24AddrOwn m.Block r0 selfPtr addrPtr 0#8 ∗
          m.Heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hphys, hslots⟩
  prog_inline; intro ab _
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, rfl⟩ : ext.calls 0 1 noAllocShimV4Spec) => _
  prog_steps_block
  prog_ext_call! (Or.inr ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩ : ext.calls 1 2 (rdlAllocV4Spec m physAvail slotsAvail)) => newPtr
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
  prog_steps_block
  have hne0 : (newPtr == 0#64) = false := by rw [Bool.eq_false_iff]; intro h; exact hnew_ne (by simpa using h)
  prog_branch_false
  sep_rw [Entails.of_eq (ptsToUninit_24_split newPtr)]
  wp_erased_enter_l2; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, BoxedFuture24AddrOwn]
  have hvt : ext.symAddr 2 = pl.atomAddr loadSessionVtableAtom.id := by
    change pl.resolveTarget (.atom loadSessionVtableAtom.id 0) 0 = _
    simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
  refine pure_sepConj_intro_left hvt
    (Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨hnew_ne, by omega, hnew_bnd⟩ Entails.rfl) Entails.rfl))
  sep_cancel

/-- `SessionFiles::store_session(selfPtr @ x0, addrPtr @ x1, recPtr @ x2) -> Pin<Box<dyn Future>>` (`32` B). -/
@[expose] public def storeSessionSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private def storeSessionProg : MidProg :=
  MidProg.empty.add boxedFutEntrySym
    { fn := GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_l2
      cc := 0
      abPred := FrameChunksAbLayout GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints.frameSize
        GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints.chunks }

public theorem session_files_store_session_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  let ext := boxedFutExt m GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints storeSessionAtom
    GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_ccTable
  have hcode : ctx ⊢ CodeAtomLoaded storeSessionAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven := ctx_entails_no_veneers (ctx := ctx) (atom := storeSessionAtom) (hpl.no_veneers storeSessionAtom.id)
  have hExt := boxedFutExt_sound m GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints storeSessionAtom
    GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_ccTable 48 hpl hext.runtimeCtx hext.mallocCtx
    (by decide) (by decide) (by change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _)
    (by change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _)
  have hLinked : Arm64ProgLinked onExit ctx storeSessionProg ext (boxedFutStackOf m 48) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
      (cc := GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_cc)
      (show GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_ccTable.lookup 0 =
        some GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_cc by decide) ?_
    intro envCtx hSym _ _ hCalls
    refine GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_lowerSoundWith
      onExit pl ctx envCtx m.mallocStackNeed (fun d => boxedFutStackOf m 48 d.sym) hcode hven ?_ ?_ ?_
    · intro d hd
      simp [GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints] at hd
      rcases hd with rfl | rfl | rfl <;> simp [boxedFutStackOf]
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      simp [GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
    · intro desc hmem
      simp [GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_hints] at hmem
      rcases hmem with rfl; rw [hSym]; rfl
  refine abiCallOk_of_wpProgCall_gpr (P := storeSessionProg) (ext := ext) (tp := 0#64)
    (stackOf := boxedFutStackOf m 48) (flavor := .sysv) (sym := boxedFutEntrySym) (ccId := 0)
    (nArgs := 3) (nRets := 2) hLinked
    (show GeneratedLean.VDec.CliV5StoresStoreSessDecomp.cliStoresStoreSess_ccTable.lookup 0 =
      some (aapcs64CallConv 3 2 0 0 false) by decide)
    (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2] => ⌜x0 = selfPtr ∧ x1 = addrPtr ∧ x2 = recPtr ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] => ⌜r1 = pl.atomAddr storeSessionVtableAtom.id⌝ ∗
          BoxedFuture32Ptr3Own m.Block r0 selfPtr addrPtr recPtr 0#8 ∗
          m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, rfl, hphys, hslots⟩
  prog_inline; intro ab _
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, rfl⟩ : ext.calls 0 1 noAllocShimV4Spec) => _
  prog_steps_block
  prog_ext_call! (Or.inr ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩ : ext.calls 1 2 (rdlAllocV4Spec m physAvail slotsAvail)) => newPtr
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 32 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
  prog_steps_block
  have hne0 : (newPtr == 0#64) = false := by rw [Bool.eq_false_iff]; intro h; exact hnew_ne (by simpa using h)
  prog_branch_false
  sep_rw [Entails.of_eq (ptsToUninit_32_split newPtr)]
  wp_erased_enter_l2; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, BoxedFuture32Ptr3Own]
  have hvt : ext.symAddr 2 = pl.atomAddr storeSessionVtableAtom.id := by
    change pl.resolveTarget (.atom storeSessionVtableAtom.id 0) 0 = _
    simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
  refine pure_sepConj_intro_left hvt
    (Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨hnew_ne, by omega, hnew_bnd⟩ Entails.rfl) Entails.rfl))
  sep_cancel

/-- Shared `16`-byte `(self @ x0, id @ w1) -> Pin<Box<dyn Future>>` `AbiSpec` parameterized by vtable atom. -/
@[expose] public def boxedFuture16IdTraitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

public theorem mov_w_id (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = BitVec.truncate 32 x := by
  change BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = _; rw [BitVec.zero_or]; ext i _; simp

private theorem boxed16_id_v5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (vtAtom : ObjDataAtom) (fnAtom : CodeAtom)
    (fnL2 : V4Fn) (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hLinked : Arm64ProgLinked onExit ctx
      (MidProg.empty.add boxedFutEntrySym { fn := fnL2, cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks })
      (boxedFutExt m hints fnAtom ccTable) (boxedFutStackOf m 32) .sysv)
    (hcc0 : ccTable.lookup 0 = some (aapcs64CallConv 2 2 0 0 false))
    (hsym2 : symAddrOfHints hints pl (pl.atomAddr fnAtom.id) 2 = pl.atomAddr vtAtom.id)
    (hsym4 : symAddrOfHints hints pl (pl.atomAddr fnAtom.id) boxedFutEntrySym = pl.atomAddr fnAtom.id)
    (hfn_eq : fnL2 = GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_l2) :
    AbiCallOk onExit (pl.atomAddr fnAtom.id) ctx
      (boxedFuture16IdTraitSpec m vtAtom selfPtr id physAvail slotsAvail) := by
  subst hfn_eq
  let prog := MidProg.empty.add boxedFutEntrySym
    { fn := GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_l2, cc := 0,
      abPred := FrameChunksAbLayout hints.frameSize hints.chunks }
  let ext := boxedFutExt m hints fnAtom ccTable
  rw [← hsym4]
  refine abiCallOk_of_wpProgCall_gpr (P := prog) (ext := ext) (tp := 0#64)
    (stackOf := boxedFutStackOf m 32) (flavor := .sysv) (sym := boxedFutEntrySym) (ccId := 0)
    (nArgs := 2) (nRets := 2) hLinked hcc0 (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1] => ⌜x0 = selfPtr ∧ x1.truncate 32 = id ∧ mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] => ⌜r1 = pl.atomAddr vtAtom.id⌝ ∗
          BoxedFuture16IdOwn m.Block r0 selfPtr id 0#8 ∗
          m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hphys, hslots⟩
  prog_inline; intro ab _
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, rfl⟩ : ext.calls 0 1 noAllocShimV4Spec) => _
  prog_steps_block
  prog_ext_call! (Or.inr ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩ : ext.calls 1 2 (rdlAllocV4Spec m physAvail slotsAvail)) => newPtr
  refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 16 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
  prog_steps_block
  have hne0 : (newPtr == 0#64) = false := by rw [Bool.eq_false_iff]; intro h; exact hnew_ne (by simpa using h)
  prog_branch_false
  sep_rw [Entails.of_eq (ptsToUninit_16_split newPtr)]
  wp_erased_enter_l2; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, BoxedFuture16IdOwn, ptsToU64, ptsToU32, ptsToU8, Val.encodeLE, Val.asInt]
  refine pure_sepConj_intro_left hsym2
    (Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨hnew_ne, by omega, hnew_bnd⟩ Entails.rfl) Entails.rfl))
  sep_cancel

public abbrev getSignedPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m getSignedPreKeyVtableAtom

public theorem signed_pre_key_files_get_signed_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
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
  refine boxed16_id_v5_ok getSignedPreKeyVtableAtom getSignedPreKeyAtom
    GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_l2
    GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_ccTable
    GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_hints
    selfPtr id physAvail slotsAvail ?_ (by decide)
    (by change pl.resolveTarget (.atom getSignedPreKeyVtableAtom.id 0) 0 = _; simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]) rfl (by decide)
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven := ctx_entails_no_veneers (ctx := ctx) (atom := getSignedPreKeyAtom) (hpl.no_veneers getSignedPreKeyAtom.id)
  have hExt := boxedFutExt_sound m GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_hints getSignedPreKeyAtom
    GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_ccTable 32 hpl hext.runtimeCtx hext.mallocCtx
    (by decide) (by decide) (by change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _)
    (by change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
    (cc := GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_cc)
    (show GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_ccTable.lookup 0 =
      some GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_lowerSoundWith
    onExit pl ctx envCtx m.mallocStackNeed (fun d => boxedFutStackOf m 32 d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_hints] at hd
    rcases hd with rfl | rfl | rfl <;> simp [boxedFutStackOf]
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_hints] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [GeneratedLean.VDec.CliV5StoresGetSpkDecomp.cliStoresGetSpk_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

public abbrev getPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m getPreKeyVtableAtom

public theorem one_time_pre_key_files_get_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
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
  refine boxed16_id_v5_ok getPreKeyVtableAtom getPreKeyAtom
    GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_l2
    GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_ccTable
    GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_hints
    selfPtr id physAvail slotsAvail ?_ (by decide)
    (by change pl.resolveTarget (.atom getPreKeyVtableAtom.id 0) 0 = _; simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]) rfl (by decide)
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven := ctx_entails_no_veneers (ctx := ctx) (atom := getPreKeyAtom) (hpl.no_veneers getPreKeyAtom.id)
  have hExt := boxedFutExt_sound m GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_hints getPreKeyAtom
    GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_ccTable 32 hpl hext.runtimeCtx hext.mallocCtx
    (by decide) (by decide) (by change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _)
    (by change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
    (cc := GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_cc)
    (show GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_ccTable.lookup 0 =
      some GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_lowerSoundWith
    onExit pl ctx envCtx m.mallocStackNeed (fun d => boxedFutStackOf m 32 d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_hints] at hd
    rcases hd with rfl | rfl | rfl <;> simp [boxedFutStackOf]
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_hints] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [GeneratedLean.VDec.CliV5StoresGetOpkDecomp.cliStoresGetOpk_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

public abbrev removePreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m removePreKeyVtableAtom

public theorem one_time_pre_key_files_remove_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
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
  refine boxed16_id_v5_ok removePreKeyVtableAtom removePreKeyAtom
    GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_l2
    GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_ccTable
    GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_hints
    selfPtr id physAvail slotsAvail ?_ (by decide)
    (by change pl.resolveTarget (.atom removePreKeyVtableAtom.id 0) 0 = _; simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]) rfl rfl
  have hcode : ctx ⊢ CodeAtomLoaded removePreKeyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven := ctx_entails_no_veneers (ctx := ctx) (atom := removePreKeyAtom) (hpl.no_veneers removePreKeyAtom.id)
  have hExt := boxedFutExt_sound m GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_hints removePreKeyAtom
    GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_ccTable 32 hpl hext.runtimeCtx hext.mallocCtx
    (by decide) (by decide) (by change pl.symAddr rustNoAllocShimSym + 0#64 = _; exact BitVec.add_zero _)
    (by change pl.symAddr rustAllocSym + 0#64 = _; exact BitVec.add_zero _)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
    (cc := GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_cc)
    (show GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_ccTable.lookup 0 =
      some GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_lowerSoundWith
    onExit pl ctx envCtx m.mallocStackNeed (fun d => boxedFutStackOf m 32 d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_hints] at hd
    rcases hd with rfl | rfl | rfl <;> simp [boxedFutStackOf]
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_hints] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [GeneratedLean.VDec.CliV5StoresRmOpkDecomp.cliStoresRmOpk_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

end BoxedFutV5

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
