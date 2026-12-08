/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.ParseAlloc

/-!
# `KyberPreKeyFiles` Trait Methods, `.rodata` Helpers, & `RawVec` / Slice Shims (`Cli.StoresKyber1`)

Proves `.rodata` vtable/string extraction (`get_kyber_pre_key_vtable_loaded`,
`mark_kyber_pre_key_used_vtable_loaded`, `rodata_base_keys_word8`, `rodata_reused_base_key_words`,
`rodata_malformed_file_words`), `stores_do_reserve_{fresh,grow}_ok`, `stores_slice_concat2_ne_ok`,
and the async trait methods `KyberPreKeyFiles::{get_kyber_pre_key, mark_kyber_pre_key_used}`
(unreachable `save_kyber_pre_key`, `save_one_time`, and `save_last_resort` omitted) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  ptsToU64 ptsToUninit ptsToUninit_add
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (
  CodeAtom ObjDataAtom RelocSite LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_extract_subslice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveFreshSpec doReserveGrowSpec
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliFinishGrowAtom cliDoReserveAtom cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliSliceConcat2ExactSpec cli_slice_concat2_exact_raw_ok
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxedFuture16IdOwn BoxedFuture32MarkKyberOwn
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresCodeCtxPart1 CliStoresCodeCtxPart2
  CliStoresDataCtxPart1 CliStoresDataCtxPart2 CliStoresLoadedCtx
  CliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  pers_pair DynFutureVtableLoaded dyn_future_vtable_of_rodata
  boxedFuture16IdTraitSpec mov_w_id ptsToU32_pair_eq ptsToU64_pair_eq
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_29Atom
  lanon_003f00a79e91920624d59726495b7b90_32Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  lanon_003f00a79e91920624d59726495b7b90_92Atom
  lanon_003f00a79e91920624d59726495b7b90_94Atom
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev getKyberPreKeyVtableAtom := lanon_003f00a79e91920624d59726495b7b90_92Atom
abbrev markKyberPreKeyUsedVtableAtom := lanon_003f00a79e91920624d59726495b7b90_94Atom
abbrev getKyberPreKeyAtom :=
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom
abbrev markKyberPreKeyUsedAtom :=
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom
abbrev getKyberPreKeyPollAtom :=
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom
abbrev markKyberPreKeyUsedPollAtom :=
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom

/-! ## 1. `.rodata` Vtable & String-Slice Extraction Lemmas -/

theorem get_kyber_pre_key_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      DynFutureVtableLoaded pl getKyberPreKeyVtableAtom getKyberPreKeyPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getKyberPreKeyVtableAtom getKyberPreKeyPollAtom 16)

theorem mark_kyber_pre_key_used_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      DynFutureVtableLoaded pl markKyberPreKeyUsedVtableAtom markKyberPreKeyUsedPollAtom 32 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl markKyberPreKeyUsedVtableAtom markKyberPreKeyUsedPollAtom 32)

private theorem rodata_word64_of_atom (atom : ObjDataAtom) (pl : LinkPlacement) (off : Nat)
    (w : BitVec 64)
    (hok : AtomSep.ObjLink.checkRODataRelocs atom = true := by decide)
    (hlen : off + 8 ≤ atom.size := by decide)
    (hb : AtomSep.Pure.readSlice (AtomSep.ObjLink.realizeRODataBytes atom pl) off 8 =
      leBytes64 w := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded w := by
  have h := roDataAtomLoaded_extract_subslice atom pl off 8 hok hlen
  unfold ptsToU64; rw [hb] at h; exact h

theorem rodata_base_keys_word8 (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_29Atom.id) .discarded
        0x656b2d657361622e#64 := by
  have h := rodata_word64_of_atom lanon_003f00a79e91920624d59726495b7b90_29Atom pl 0
    0x656b2d657361622e#64
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel) h

@[expose] def reusedBaseKeyBytes : List (BitVec 8) :=
  [0x72#8, 0x65#8, 0x75#8, 0x73#8, 0x65#8, 0x64#8, 0x20#8, 0x62#8,
   0x61#8, 0x73#8, 0x65#8, 0x20#8, 0x6b#8, 0x65#8, 0x79#8]

@[expose] def malformedFileBytes : List (BitVec 8) :=
  [0x6d#8, 0x61#8, 0x6c#8, 0x66#8, 0x6f#8, 0x72#8, 0x6d#8, 0x65#8,
   0x64#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8]

theorem rodata_reused_base_key_words (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_32Atom.id) .discarded
        0x6220646573756572#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_32Atom.id + 7#64) .discarded
        0x79656b2065736162#64 := by
  have h0 := rodata_word64_of_atom lanon_003f00a79e91920624d59726495b7b90_32Atom pl 0
    0x6220646573756572#64
  have h7 := rodata_word64_of_atom lanon_003f00a79e91920624d59726495b7b90_32Atom pl 7
    0x79656b2065736162#64
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (pers_pair h0 h7)

theorem rodata_malformed_file_words (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64 := by
  have h0 := rodata_word64_of_atom lanon_003f00a79e91920624d59726495b7b90_67Atom pl 0
    0x656d726f666c616d#64
  have h6 := rodata_word64_of_atom lanon_003f00a79e91920624d59726495b7b90_67Atom pl 6
    0x656c69662064656d#64
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (pers_pair h0 h6)

/-! ## 2. `stores_do_reserve_{fresh,grow}_ok` & `stores_slice_concat2_ne_ok` -/

section StoresKyberContracts
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
  {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
  {sessDeserBounded : List (BitVec 8) → Prop}
  {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
  {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}

private def mkStoresAlloc
    (hpl : CliStoresPlacement pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)

theorem stores_do_reserve_fresh_ok
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_do_reserve_fresh_code_gen_ok (mkStoresAlloc hpl hext) selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail hpl.runtime hpl.no_veneers
    (hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    (hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    hext.runtimeCtx

theorem stores_do_reserve_grow_ok
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  cli_do_reserve_grow_code_gen_ok (mkStoresAlloc hpl hext) selfPtr oldPtr elemAlign elemSize
    oldCap bs physAvail slotsAvail hpl.no_veneers
    (hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    (hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))

theorem stores_slice_concat2_ne_ok
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (_hz0 : s0.length ≠ 0) (_hz1 : s1.length ≠ 0)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1
        s0 s1 physAvail slotsAvail m.mallocStackNeed) :=
  cli_slice_concat2_exact_raw_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
    physAvail slotsAvail m.mallocStackNeed
    (hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    hpl.no_veneers
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx)
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun dq src => AbiCallOk.mono_ctx
      (hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
      (memcpy_uninit_sym_ok dq src hpl.sym_memcpy))

end StoresKyberContracts

/-! ## 3. `KyberPreKeyFiles::{get_kyber_pre_key, mark_kyber_pre_key_used}` Trait Methods -/

abbrev getKyberPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m getKyberPreKeyVtableAtom

theorem kyber_pre_key_files_get_kyber_pre_key_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyAtom.id) ctx
      (getKyberPreKeySpec m selfPtr id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hv14 := hpl.no_veneers getKyberPreKeyAtom.id 0x14
  have hv20 := hpl.no_veneers getKyberPreKeyAtom.id 0x20
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getKyberPreKeySpec, boxedFuture16IdTraitSpec]
  sym_open_inv as ⟨hx0, hx1, hphys, hslots⟩; subst hx0 hx1
  sym_stack_alloc 32; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (16#64 : BitVec 64).toNat ∧ (16#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (16#64 : BitVec 64).toNat ∧
      mallocPhysCost (16#64 : BitVec 64).toNat ≤ physAvail ∧
      mallocSlotsCost (16#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture16IdOwn
    have h12 : ∀ p : BitVec 64, (p + 8#64) + 4#64 = p + 12#64 := fun _ => by bv_omega
    have h13 : ∀ p : BitVec 64, (p + 12#64) + 1#64 = p + 13#64 := fun _ => by bv_omega
    simp only [mov_w_id, h12, h13]; refine Entails.trans ?_ (bupd_intro _)
    sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

@[expose] def markKyberPreKeyUsedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = id ∧ rb.x2.truncate 32 = signedId ∧ rb.x3 = baseKeyPtr ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x1 = pl.atomAddr markKyberPreKeyUsedVtableAtom.id⌝ ∗
    BoxedFuture32MarkKyberOwn m.Block rb'.x0 selfPtr baseKeyPtr id signedId 0#8 ∗
    m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)

#derive_abi_frames markKyberPreKeyUsedSpec

theorem kyber_pre_key_files_mark_kyber_pre_key_used_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedAtom.id) ctx
      (markKyberPreKeyUsedSpec m selfPtr baseKeyPtr id signedId physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hv20 := hpl.no_veneers markKyberPreKeyUsedAtom.id 0x20
  have hv2c := hpl.no_veneers markKyberPreKeyUsedAtom.id 0x2c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [markKyberPreKeyUsedSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hphys, hslots⟩; subst hx0 hx1 hx2 hx3
  sym_stack_alloc 48; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧
      mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture32MarkKyberOwn
    simp only [mov_w_id,
      show ∀ p : BitVec 64, (p + 16#64) + 4#64 = p + 20#64 from fun _ => by bv_omega,
      show ∀ p : BitVec 64, (p + 16#64) + 8#64 = p + 24#64 from fun _ => by bv_omega,
      show ∀ p : BitVec 64, (p + 24#64) + 1#64 = p + 25#64 from fun _ => by bv_omega,
      ← ptsToU64_pair_eq, ← ptsToU32_pair_eq]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

end LibsignalBinary.Proofs.Cli.StoresKyber1
