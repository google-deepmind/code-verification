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
open Carbon (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  ptsToU64 ptsToUninit ptsToUninit_add
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (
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
  doReserveFreshSpec doReserveGrowSpec do_reserve_fresh_atom_ok do_reserve_grow_atom_ok
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliFinishGrowAtom cliDoReserveAtom)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliSliceConcat2ExactSpec optAllocPhysCost optAllocSlotsCost
  max_malloc_req_lt_pow63 bit63_false_of_lt_pow63 ofNat64_ne_zero ofNat64_add ofNat64_sub
  ldp_pair_fst ldp_pair_snd reaches_pull_pure_4 name_alloc_ptr pack_exact_sret ptsTo_opt_merge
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
    (hok : Carbon.ObjLink.checkRODataRelocs atom = true := by decide)
    (hlen : off + 8 ≤ atom.size := by decide)
    (hb : Carbon.Pure.readSlice (Carbon.ObjLink.realizeRODataBytes atom pl) off 8 =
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

private abbrev stdFinishGrowAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
private abbrev stdDoReserveAtom :=
  VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
private abbrev stdFgSym : String :=
  "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"

private def twinPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == stdFinishGrowAtom.id then pl.atomAddr cliFinishGrowAtom.id
      else if id == stdDoReserveAtom.id then pl.atomAddr cliDoReserveAtom.id
      else pl.atomAddr id
    symAddr := fun s => if s == stdFgSym then pl.atomAddr cliFinishGrowAtom.id else pl.symAddr s
    veneerAt := fun _ _ => none }

private theorem twinPl_addr_fg (pl : LinkPlacement) :
    (twinPl pl).atomAddr stdFinishGrowAtom.id = pl.atomAddr cliFinishGrowAtom.id := by
  unfold twinPl; dsimp only; rw [beq_self_eq_true]; rfl

private theorem twinPl_addr_dr (pl : LinkPlacement) :
    (twinPl pl).atomAddr stdDoReserveAtom.id = pl.atomAddr cliDoReserveAtom.id := by
  have hne : (stdDoReserveAtom.id == stdFinishGrowAtom.id) = false := by decide
  unfold twinPl; dsimp only; rw [hne, beq_self_eq_true]; rfl

private theorem twinPl_sym {s : String} (pl : LinkPlacement)
    (h : (s == stdFgSym) = false := by decide) :
    (twinPl pl).symAddr s = pl.symAddr s := by unfold twinPl; dsimp only; rw [h]; rfl

private def twinMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : MallocngIface onExit (twinPl pl) :=
  { m with
    malloc_ok := by rw [twinPl_sym pl]; exact m.malloc_ok
    libc_malloc_impl_ok := by rw [twinPl_sym pl]; exact m.libc_malloc_impl_ok
    realloc_null_ok := by rw [twinPl_sym pl]; exact m.realloc_null_ok
    libc_realloc_null_ok := by rw [twinPl_sym pl]; exact m.libc_realloc_null_ok
    realloc_ok := by rw [twinPl_sym pl]; exact m.realloc_ok
    libc_realloc_ok := by rw [twinPl_sym pl]; exact m.libc_realloc_ok
    free_ok := by rw [twinPl_sym pl]; exact m.free_ok
    libc_free_ok := by rw [twinPl_sym pl]; exact m.libc_free_ok }

private def twinRelocOk (o1 o2 : Option RelocSite) : Bool :=
  match o1, o2 with
  | none, none => true
  | some r1, some r2 =>
    r1.kind == .call26 && r2.kind == .call26 && r1.addend == 0 && r2.addend == 0 &&
    (match r1.target, r2.target with
     | .sym s1 false, .sym s2 false => s1 == s2 && (s1 != stdFgSym)
     | .atom id1 0, .sym s2 false => id1 == cliFinishGrowAtom.id && s2 == stdFgSym
     | .atom id1 0, .atom id2 0 => id1 == cliFinishGrowAtom.id && id2 == stdFinishGrowAtom.id
     | _, _ => false)
  | _, _ => false

private def twinWordsOk (a1 a2 : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | 1, off => twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off)
      (Carbon.ObjLink.relocSiteAt a2.relocs off)
  | k + 2, off =>
    match Carbon.ObjLink.relaxableAdrpAddAt a1 off, Carbon.ObjLink.relaxableAdrpAddAt a2 off with
    | none, none =>
      match Carbon.ObjLink.relaxableGotPairAt a1 off, Carbon.ObjLink.relaxableGotPairAt a2 off with
      | none, none =>
        match Carbon.ObjLink.relaxableTlsIePairAt a1 off, Carbon.ObjLink.relaxableTlsIePairAt a2 off with
        | none, none =>
          twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off)
            (Carbon.ObjLink.relocSiteAt a2.relocs off) &&
          twinWordsOk a1 a2 (k + 1) (off + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural n => n

private theorem twinWord_realizes_eq {id1 : Carbon.ObjLink.AtomId} (id2 : Carbon.ObjLink.AtomId)
    {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {o1 o2 : Option RelocSite} (hven : pl.veneerAt id1 off = none) :
    twinRelocOk o1 o2 = true →
    (match o1 with | none => wElf == w0 | some r => Carbon.ObjLink.singleRelocRealizesWord id1 pl pc off w0 wElf r) =
    (match o2 with | none => wElf == w0 | some r => Carbon.ObjLink.singleRelocRealizesWord id2 (twinPl pl) pc off w0 wElf r) := by
  intro hok; cases o1 <;> cases o2 <;> simp only [twinRelocOk] at hok ⊢
  · contradiction
  · contradiction
  · rename_i r1 r2; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hk1, hk2⟩, ha1⟩, ha2⟩, htgt⟩
    unfold Carbon.ObjLink.singleRelocRealizesWord; rw [hk1, hk2, ha1, ha2, hven]; dsimp only [twinPl]
    rcases rt1 : r1.target with ⟨idA, offA⟩ | ⟨s1, w1⟩ <;>
      rcases rt2 : r2.target with ⟨idB, offB⟩ | ⟨s2, w2⟩ <;> rw [rt1, rt2] at htgt
    · cases offA <;> cases offB <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · cases offA <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · simp at htgt
    · cases w1 <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, hne⟩
      simp [LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        beq_eq_false_iff_ne.mpr hne]

private theorem twinWords_realizes_eq (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (hno_ven : ∀ off, pl.veneerAt a1.id off = none) (base : BitVec 64) :
    ∀ (n off : Nat) (r1 r2 : List (BitVec 8)), twinWordsOk a1 a2 n off = true →
      Carbon.ObjLink.codeAtomRealizesWords a1 pl base n off r1 r2 =
        Carbon.ObjLink.codeAtomRealizesWords a2 (twinPl pl) base n off r1 r2
  | 0, _, _, _, _ => rfl
  | 1, off, _, _, hok => by
    simp only [twinWordsOk] at hok; simp only [Carbon.ObjLink.codeAtomRealizesWords]
    exact twinWord_realizes_eq a2.id (hno_ven off) hok
  | k + 2, off, r1, r2, hok => by
    simp only [twinWordsOk] at hok; simp only [Carbon.ObjLink.codeAtomRealizesWords]
    cases had1 : Carbon.ObjLink.relaxableAdrpAddAt a1 off <;>
      cases had2 : Carbon.ObjLink.relaxableAdrpAddAt a2 off <;>
      simp only [had1, had2] at hok ⊢ <;> try contradiction
    cases hg1 : Carbon.ObjLink.relaxableGotPairAt a1 off <;>
      cases hg2 : Carbon.ObjLink.relaxableGotPairAt a2 off <;>
      simp only [hg1, hg2] at hok ⊢ <;> try contradiction
    cases ht1 : Carbon.ObjLink.relaxableTlsIePairAt a1 off <;>
      cases ht2 : Carbon.ObjLink.relaxableTlsIePairAt a2 off <;>
      simp only [ht1, ht2, Bool.and_eq_true] at hok ⊢ <;> try contradiction
    exact congr (congrArg (· && ·) (twinWord_realizes_eq a2.id (hno_ven off) hok.1))
      (twinWords_realizes_eq a1 a2 pl hno_ven base (k + 1) (off + 4) (r1.drop 4) (r2.drop 4) hok.2)

private theorem codeAtomLoaded_twin (a1 a2 : CodeAtom) {pl : LinkPlacement}
    (hpl : CliStoresPlacement pl) (haddr : pl.atomAddr a1.id = (twinPl pl).atomAddr a2.id)
    (hbytes : a1.bytes = a2.bytes) (halign : a1.align = a2.align)
    (hrel2 : a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) = true)
    (hwords : twinWordsOk a1 a2 (a1.bytes.length / 4) 0 = true) :
    CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (twinPl pl) := by
  unfold CodeAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal1
  have hreal2 : Carbon.ObjLink.codeAtomRealizesSlice a2 (twinPl pl) slice = true := by
    unfold Carbon.ObjLink.codeAtomRealizesSlice at hreal1 ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal1 ⊢
    rcases hreal1 with ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, _⟩, hw1⟩
    have hw2 := hw1
    rw [twinWords_realizes_eq a1 a2 pl (hpl.no_veneers a1.id) (pl.atomAddr a1.id)
        (a1.bytes.length / 4) 0 a1.bytes slice hwords, haddr, hbytes] at hw2
    rw [hbytes] at hm4 hsl; rw [haddr, halign] at hal; rw [haddr, hbytes] at hbnd
    exact ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, hrel2⟩, hw2⟩
  rw [haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜Carbon.ObjLink.codeAtomRealizesSlice a2 (twinPl pl) s = true⌝ ∗
      Carbon.codeAt ((twinPl pl).atomAddr a2.id) s) slice)

set_option maxRecDepth 4096 in
private theorem fg_twin_loaded {pl : LinkPlacement} (hpl : CliStoresPlacement pl) :
    CodeAtomLoaded cliFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) :=
  codeAtomLoaded_twin cliFinishGrowAtom stdFinishGrowAtom hpl (twinPl_addr_fg pl).symm
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem dr_twin_loaded {pl : LinkPlacement} (hpl : CliStoresPlacement pl) :
    CodeAtomLoaded cliDoReserveAtom pl ⊢ CodeAtomLoaded stdDoReserveAtom (twinPl pl) :=
  codeAtomLoaded_twin cliDoReserveAtom stdDoReserveAtom hpl (twinPl_addr_dr pl).symm
    (by decide) (by decide) (by decide) (by decide)

theorem stores_do_reserve_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) := by
  rw [← twinPl_addr_dr pl]
  exact do_reserve_fresh_atom_ok (twinMallocng m) selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail m.mallocStackNeed
    ((hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)).trans (dr_twin_loaded hpl))
    ((hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)).trans (fg_twin_loaded hpl))
    rfl rfl rfl
    (by rw [twinPl_sym pl]; exact rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx)
    (by rw [twinPl_sym pl]; exact rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx)

theorem stores_do_reserve_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [← twinPl_addr_dr pl]
  exact do_reserve_grow_atom_ok (twinMallocng m) selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
    ((hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)).trans (dr_twin_loaded hpl))
    ((hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)).trans (fg_twin_loaded hpl))
    rfl rfl
    (fun oldReq => by rw [twinPl_sym pl]; exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx)

set_option maxHeartbeats 400000 in
theorem stores_slice_concat2_ne_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (hz0 : s0.length ≠ 0) (hz1 : s1.length ≠ 0)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1
        s0 s1 physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hv5c := hpl.no_veneers cliSliceConcatAtom.id 0x5c; have hv68 := hpl.no_veneers cliSliceConcatAtom.id 0x68
  have hva8 := hpl.no_veneers cliSliceConcatAtom.id 0xa8; have hve0 := hpl.no_veneers cliSliceConcatAtom.id 0xe0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [cliSliceConcat2ExactSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hsret24, _hsl32, hp0_bnd, hp1_bnd, htot_max, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have htot0 : s0.length + s1.length ≠ 0 := by omega
  have htot63 : s0.length + s1.length < 2 ^ 63 := Nat.lt_of_le_of_lt htot_max max_malloc_req_lt_pow63
  have htot64 : s0.length + s1.length < 2 ^ 64 := by omega
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
        BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_tbz
    · sym_steps; sym_branch hbr_z
      · exfalso; simp at hbr_z; exact ofNat64_ne_zero htot0 htot64 hbr_z
      · sym_call hshim; sym_steps
        dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots ⊢
        simp only [htot0, ↓reduceIte] at hphys hslots ⊢
        have htot_nat : (BitVec.ofNat 64 (s0.length + s1.length)).toNat = s0.length + s1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
        have hpure_alloc : 1 ≤ (BitVec.ofNat 64 (s0.length + s1.length)).toNat ∧
            (BitVec.ofNat 64 (s0.length + s1.length)).toNat ≤ MAX_MALLOC_REQ ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (s0.length + s1.length)).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 (s0.length + s1.length)).toNat ≤ physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 (s0.length + s1.length)).toNat ≤ slotsAvail := by
          rw [htot_nat]; exact ⟨by omega, htot_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
        rw [hbuf] at hnew_ne hnew_bnd ⊢; rw [htot_nat] at hnew_bnd ⊢
        sym_steps; sym_branch hbr_oom
        · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
        · sym_steps; sym_branch hbr_hi0
          · exfalso
            simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
              Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
          · sym_steps
            rw [ptsToUninit_add (addr := buf) (m := s0.length) (n := s1.length) (by omega)]
            sym_branch hbr_z0
            · exfalso; simp at hbr_z0; exact ofNat64_ne_zero hz0 (by omega) hbr_z0
            · sym_steps
              have hs0_nat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmc0_pure : s0.length = (BitVec.ofNat 64 s0.length).toNat ∧
                  buf.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 ∧
                  p0.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 :=
                ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
              rw [show ptsToUninit buf s0.length =
                ptsToUninit buf (BitVec.ofNat 64 s0.length).toNat by rw [hs0_nat]]
              sym_call (hmemcpy dq0 s0); sym_steps
              rw [show BitVec.ofNat 64 (s0.length + s1.length) - BitVec.ofNat 64 s0.length =
                BitVec.ofNat 64 s1.length by rw [ofNat64_sub (by omega) htot64, Nat.add_sub_cancel_left]]
              sym_branch hbr_hi1
              · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi1; omega
              · sym_branch hbr_z1
                · exfalso; simp at hbr_z1; exact ofNat64_ne_zero hz1 (by omega) hbr_z1
                · sym_steps
                  have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hdst1_bnd : (buf + BitVec.ofNat 64 s0.length).toNat + s1.length ≤ 2 ^ 64 := by
                    rw [BitVec.toNat_add, hs0_nat, Nat.mod_eq_of_lt (by omega)]; omega
                  have hmc1_pure : s1.length = (BitVec.ofNat 64 s1.length).toNat ∧
                      (buf + BitVec.ofNat 64 s0.length).toNat +
                        (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 ∧
                      p1.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 :=
                    ⟨hs1_nat.symm, by rw [hs1_nat]; exact hdst1_bnd, by rw [hs1_nat]; exact hp1_bnd⟩
                  rw [show ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length =
                    ptsToUninit (buf + BitVec.ofNat 64 s0.length) (BitVec.ofNat 64 s1.length).toNat
                    by rw [hs1_nat]]
                  sym_call (hmemcpy dq1 s1); sym_steps; rw [ofNat64_add htot64]
                  sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                  have hmerge := ptsTo_opt_merge (a := s0) (b := s1) (buf := buf) (by omega)
                  have hlen_app : (s0 ++ s1).length = s0.length + s1.length := List.length_append
                  have hpack := pack_exact_sret (block := m.Block) (sret := rb.x0) (bufPtr := buf)
                    (bs := s0 ++ s1) hsret24 (by rw [hlen_app]; exact htot63) hnew_ne (by rw [hlen_app]; exact hnew_bnd)
                  simp only [hlen_app, htot0, ↓reduceIte] at hpack
                  refine Entails.trans ?_ (bupd_intro _); sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
    · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

/-! ## 3. `KyberPreKeyFiles::{get_kyber_pre_key, mark_kyber_pre_key_used}` Trait Methods -/

abbrev getKyberPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) := boxedFuture16IdTraitSpec m getKyberPreKeyVtableAtom

theorem getKyberPreKeySpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (getKyberPreKeySpec m s id pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem getKyberPreKeySpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s : BitVec 64) (id : BitVec 32) (pa sa : Nat) :
    (getKyberPreKeySpec m s id pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

theorem markKyberPreKeyUsedSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s bk : BitVec 64) (id sid : BitVec 32) (pa sa : Nat) :
    (markKyberPreKeyUsedSpec m s bk id sid pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem markKyberPreKeyUsedSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (s bk : BitVec 64) (id sid : BitVec 32) (pa sa : Nat) :
    (markKyberPreKeyUsedSpec m s bk id sid pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
