/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresGetKpkDecomp
import GeneratedLean.VDec.CliV5StoresMarkKpkDecomp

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
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5StoresGetKpkDecomp (
  cliStoresGetKpk_cc cliStoresGetKpk_ccTable cliStoresGetKpk_hints cliStoresGetKpk_l2 cliStoresGetKpk_lowerSoundWith
)
open GeneratedLean.VDec.CliV5StoresMarkKpkDecomp (
  cliStoresMarkKpk_cc cliStoresMarkKpk_ccTable cliStoresMarkKpk_hints cliStoresMarkKpk_l2 cliStoresMarkKpk_lowerSoundWith
)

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

private def kpkShimCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      VerifiedLibraries.RustStd.rustNoAllocShimSpec)
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
    (fun _ => AtomSep.emp) (fun _ _ => AtomSep.emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim hCc

private def kpkAllocCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ccTable : CallConvTable Arm64Loc}
    (physAvail slotsAvail : Nat)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
    (hCc : ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
    (fun xs => match xs with
      | [sz, al] =>
        ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
          mallocPhysCost sz.toNat ≤ physAvail ∧ mallocSlotsCost sz.toNat ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ Arm64.USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr sz.toNat ∗ m.Block ptr sz.toNat ∗
        m.Heap (physAvail - mallocPhysCost sz.toNat) (slotsAvail - mallocSlotsCost sz.toNat)
      | _, _ => ⌜False⌝)
    (fun rb => by dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, aapcs64GprVals]; exact Entails.rfl)
    halloc hCc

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
  let callees : List (Arm64ExtCallee onExit ctx cliStoresGetKpk_ccTable .sysv) :=
    [kpkShimCallee (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx),
     kpkAllocCallee physAvail slotsAvail (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx)]
  let extraSym : SymId → BitVec 64 := fun s =>
    if s = 2 then pl.atomAddr getKyberPreKeyVtableAtom.id
    else if s = 3 then pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
    else 0#64
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getKyberPreKeyAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers getKyberPreKeyAtom.id))
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 4 0 cliStoresGetKpk_l2 (FrameChunksAbLayout cliStoresGetKpk_hints.frameSize cliStoresGetKpk_hints.chunks))
      (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr getKyberPreKeyAtom.id) callees extraSym)
      (Arm64ExtCallee.stackOf 4 (32 + m.mallocStackNeed) callees) .sysv :=
    arm64ProgLinked_midFn_ext (cc := cliStoresGetKpk_cc)
      (by decide) (by dsimp [List.map, callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by dsimp [List.map, callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
      (fun envCtx hSym _hInd _hConv hEnv =>
        cliStoresGetKpk_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
          (fun d => Arm64ExtCallee.stackOf 4 (32 + m.mallocStackNeed) callees d.sym)
          hcode hven
          (by intro d hd; simp [cliStoresGetKpk_hints] at hd; rcases hd with rfl | rfl | rfl <;>
                dsimp [callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.stackOf,
                  Arm64ExtCallee.ofAbiCallOk, VerifiedLibraries.RustStd.rustNoAllocShimSpec,
                  VerifiedLibraries.RustStd.rdlAllocSpec] <;> omega)
          (Arm64ExtCallee.lowerCallsBridge hEnv (by
            intro desc hMem
            simp [cliStoresGetKpk_hints] at hMem
            rcases hMem with rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, by simp [callees, kpkShimCallee, kpkAllocCallee, extraSym, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]⟩))
          (by intro d hd; simp [cliStoresGetKpk_hints] at hd; rcases hd with rfl;
              rw [hSym]; simp [callees, kpkShimCallee, kpkAllocCallee, extraSym, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl))
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 2)
    (abiSpec := getKyberPreKeySpec m selfPtr id physAvail slotsAvail) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, getKyberPreKeySpec, boxedFuture16IdTraitSpec]; omega)
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = selfPtr ∧ x1.truncate 32 = id ∧ mallocPhysCost 16 ≤ physAvail ∧ mallocSlotsCost 16 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] =>
        ⌜r1 = pl.atomAddr getKyberPreKeyVtableAtom.id⌝ ∗
        BoxedFuture16IdOwn m.Block r0 selfPtr id 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 16) (slotsAvail - mallocSlotsCost 16)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        prog_inline; intro ab _; dsimp only
        rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hphys, hslots⟩ => ?_
        subst hx0 hx1
        prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => ptr
        change BitVec 64 at ptr
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩ => ?_
        prog_steps_block
        prog_branch
        prog_steps_block
        rw [show ptr + 8#64 + 4#64 = ptr + 12#64 by bv_omega]
        prog_steps_block
        dsimp only [matchGprList]
        unfold BoxedFuture16IdOwn AtomSep.ptsToU64 AtomSep.ptsToU32 AtomSep.ptsToU8
        rw [show ptr + 12#64 + 1#64 = ptr + 13#64 by bv_omega, show (16#64 : BitVec 64).toNat = 16 from rfl]
        sep_cancel
        · dsimp [progArch, midArch, arm64V4Arch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf,
            callees, kpkShimCallee, kpkAllocCallee, extraSym, Arm64ExtCallee.ofAbiCallOk]; rfl
        · exact ⟨hnew_ne, by omega, hnew_bnd⟩)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.ofAbiCallOk] using hRes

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

private theorem leBytes64_bvInsertBits_32 (a b : BitVec 32) :
    leBytes64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)) =
      leBytes32 a ++ leBytes32 b := by
  have hbit : ∀ k (hk : k < 64),
      (bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)).getLsbD k =
        if k < 32 then a.getLsbD k else b.getLsbD (k - 32) := by
    intro k hk; unfold bvInsertBits
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      hk, decide_true, Bool.true_and]
    by_cases h32 : k < 32
    · simp [h32]
    · have hge : 32 ≤ k := by omega
      have hlt : k - 32 < 32 := by omega
      have ht : Nat.testBit 4294967295 (k - 32) = true := by
        rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hlt
      have hlt64 : k - 32 < 64 := by omega
      simp [h32, hge, hlt, hlt64, ht]
  have hlo : ∀ s (hs : s + 8 ≤ 32),
      BitVec.extractLsb' s 8 (bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)) =
        BitVec.extractLsb' s 8 a := fun s hs => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hbit (s + i) (by omega)]; simp [show s + i < 32 by omega]
  have hhi : ∀ s (hs : s + 8 ≤ 32),
      BitVec.extractLsb' (32 + s) 8 (bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)) =
        BitVec.extractLsb' s 8 b := fun s hs => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hbit (32 + s + i) (by omega)]; simp [show ¬ (32 + s + i < 32) by omega, show 32 + s + i - 32 = s + i by omega]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
  rw [hlo 0 (by decide), hlo 8 (by decide), hlo 16 (by decide), hlo 24 (by decide),
    hhi 0 (by decide), hhi 8 (by decide), hhi 16 (by decide), hhi 24 (by decide)]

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
  let callees : List (Arm64ExtCallee onExit ctx cliStoresMarkKpk_ccTable .sysv) :=
    [kpkShimCallee (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx),
     kpkAllocCallee physAvail slotsAvail (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx)]
  let extraSym : SymId → BitVec 64 := fun s =>
    if s = 2 then pl.atomAddr markKyberPreKeyUsedVtableAtom.id
    else if s = 3 then pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
    else 0#64
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded markKyberPreKeyUsedAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers markKyberPreKeyUsedAtom.id))
  have hLinked : Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 4 0 cliStoresMarkKpk_l2 (FrameChunksAbLayout cliStoresMarkKpk_hints.frameSize cliStoresMarkKpk_hints.chunks))
      (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr markKyberPreKeyUsedAtom.id) callees extraSym)
      (Arm64ExtCallee.stackOf 4 (48 + m.mallocStackNeed) callees) .sysv :=
    arm64ProgLinked_midFn_ext (cc := cliStoresMarkKpk_cc)
      (by decide) (by dsimp [List.map, callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
      (by dsimp [List.map, callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
      (fun envCtx hSym _hInd _hConv hEnv =>
        cliStoresMarkKpk_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
          (fun d => Arm64ExtCallee.stackOf 4 (48 + m.mallocStackNeed) callees d.sym)
          hcode hven
          (by intro d hd; simp [cliStoresMarkKpk_hints] at hd; rcases hd with rfl | rfl | rfl <;>
                dsimp [callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.stackOf,
                  Arm64ExtCallee.ofAbiCallOk, VerifiedLibraries.RustStd.rustNoAllocShimSpec,
                  VerifiedLibraries.RustStd.rdlAllocSpec] <;> omega)
          (Arm64ExtCallee.lowerCallsBridge hEnv (by
            intro desc hMem
            simp [cliStoresMarkKpk_hints] at hMem
            rcases hMem with rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, by simp [callees, kpkShimCallee, kpkAllocCallee, extraSym, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]⟩))
          (by intro d hd; simp [cliStoresMarkKpk_hints] at hd; rcases hd with rfl;
              rw [hSym]; simp [callees, kpkShimCallee, kpkAllocCallee, extraSym, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl))
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 2)
    (abiSpec := markKyberPreKeyUsedSpec m selfPtr baseKeyPtr id signedId physAvail slotsAvail) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by dsimp [callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, markKyberPreKeyUsedSpec]; omega)
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
        ⌜x0 = selfPtr ∧ x1.truncate 32 = id ∧ x2.truncate 32 = signedId ∧ x3 = baseKeyPtr ∧
          mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] =>
        ⌜r1 = pl.atomAddr markKyberPreKeyUsedVtableAtom.id⌝ ∗
        BoxedFuture32MarkKyberOwn m.Block r0 selfPtr baseKeyPtr id signedId 0#8 ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3], _ =>
        prog_inline; intro ab _; dsimp only
        rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hphys, hslots⟩ => ?_
        subst hx0 hx1 hx2 hx3
        prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => ptr
        change BitVec 64 at ptr
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩ => ?_
        prog_steps_block
        prog_branch
        rw [show (32#64 : BitVec 64).toNat = 32 from rfl,
          ptsToUninit_add (addr := ptr) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := ptr + 8#64) (m := 8) (n := 16) (by decide),
          show ptr + 8#64 + 8#64 = ptr + 16#64 by bv_omega,
          ptsToUninit_add (addr := ptr + 16#64) (m := 8) (n := 8) (by decide),
          show ptr + 16#64 + 8#64 = ptr + 24#64 by bv_omega,
          ptsToUninit_add (addr := ptr + 24#64) (m := 1) (n := 7) (by decide),
          show ptr + 24#64 + 1#64 = ptr + 25#64 by bv_omega]
        prog_steps_block
        dsimp only [matchGprList]
        unfold BoxedFuture32MarkKyberOwn
        rw [show Val.encodeLE MemW.w64 (Val.int W.w64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x1))
              (BitVec.zeroExtend 64 (BitVec.truncate 32 x2)))) =
            leBytes32 (BitVec.truncate 32 x1) ++ leBytes32 (BitVec.truncate 32 x2) by
          exact leBytes64_bvInsertBits_32 (BitVec.truncate 32 x1) (BitVec.truncate 32 x2)]
        rw [show AtomSep.ptsTo (ptr + 16#64) .full (leBytes32 (BitVec.truncate 32 x1) ++ leBytes32 (BitVec.truncate 32 x2)) =
            AtomSep.ptsToU32 (ptr + 16#64) .full (BitVec.truncate 32 x1) ∗
              AtomSep.ptsToU32 (ptr + 20#64) .full (BitVec.truncate 32 x2) by
          have hp := ptsToU32_pair_eq (ptr + 16#64) (BitVec.truncate 32 x1) (BitVec.truncate 32 x2)
          rw [show ptr + 16#64 + 4#64 = ptr + 20#64 by bv_omega] at hp
          exact hp.symm]
        unfold AtomSep.ptsToU64 AtomSep.ptsToU8
        rw [show Val.encodeLE MemW.w8 (Val.int W.w8 0#8) = [0#8] from rfl,
          show Val.encodeLE MemW.w64 (Val.int W.w64 x3) = leBytes64 x3 from rfl,
          show Val.encodeLE MemW.w64 (Val.int W.w64 x0) = leBytes64 x0 from rfl]
        sep_cancel
        · dsimp [progArch, midArch, arm64V4Arch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf,
            callees, kpkShimCallee, kpkAllocCallee, extraSym, Arm64ExtCallee.ofAbiCallOk]; rfl
        · exact ⟨hnew_ne, by omega, hnew_bnd⟩)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, kpkShimCallee, kpkAllocCallee, Arm64ExtCallee.ofAbiCallOk] using hRes

end LibsignalBinary.Proofs.Cli.StoresKyber1
