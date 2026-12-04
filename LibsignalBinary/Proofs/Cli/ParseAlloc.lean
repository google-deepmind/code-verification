/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `libsignal_cli` `RawVecInner`, `grow_one`, & `ToOwned` Contracts (`Cli.ParseAlloc`)

Proves `0-sorry` `AbiCallOk` contracts and `.FrameX16` / `.FrameX30` lemmas for:
1. `<RawVecInner>::finish_grow` (`cliFinishGrowAtom`, `45i`) and
   `<RawVecInner>::reserve::do_reserve_and_handle` (`cliDoReserveAtom`, `35i`) via COMDAT-twin
   reduction to `VerifiedLibraries.RustStd`,
2. `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`, `26i`, `elemSize = 48`),
3. `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, `47i`, zero-size & non-OOM fresh),
4. `<str as ToOwned>::to_owned` (`strToOwnedAtom`, `25i`),
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseAlloc

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_zero
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc bupd_intro bupd_mono
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  finishGrowFreshSpec finishGrowReallocSpec doReserveFreshSpec doReserveGrowSpec
  finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok
  do_reserve_fresh_atom_ok do_reserve_grow_atom_ok
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx growOneDirEntrySym
)
open LibsignalBinary.Generated.Cli (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
abbrev cliFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
abbrev growOneDirEntryAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliTryAllocateInAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
abbrev strToOwnedAtom :=
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
/-! ## 1. Shared Framing & COMDAT-Twin Infrastructure -/
private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk
theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := by simp [leBytes64]
  have h1 : (leBytes64 v1).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide)
  rw [h0] at happ; exact happ.symm
private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega
private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]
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
    (twinPl pl).symAddr s = pl.symAddr s := by
  unfold twinPl; dsimp only; rw [h]; rfl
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
    (match o1 with
     | none => wElf == w0
     | some r => Carbon.ObjLink.singleRelocRealizesWord id1 pl pc off w0 wElf r) =
    (match o2 with
     | none => wElf == w0
     | some r => Carbon.ObjLink.singleRelocRealizesWord id2 (twinPl pl) pc off w0 wElf r) := by
  intro hok
  cases o1 <;> cases o2 <;> simp only [twinRelocOk] at hok ⊢
  · contradiction
  · contradiction
  · rename_i r1 r2
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hk1, hk2⟩, ha1⟩, ha2⟩, htgt⟩
    unfold Carbon.ObjLink.singleRelocRealizesWord
    rw [hk1, hk2, ha1, ha2, hven]; dsimp only [twinPl]
    rcases rt1 : r1.target with ⟨idA, offA⟩ | ⟨s1, w1⟩ <;>
      rcases rt2 : r2.target with ⟨idB, offB⟩ | ⟨s2, w2⟩ <;>
      rw [rt1, rt2] at htgt
    · cases offA <;> cases offB <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget,
        Carbon.ObjLink.LinkPlacement.targetBase]
    · cases offA <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget,
        Carbon.ObjLink.LinkPlacement.targetBase]
    · simp at htgt
    · cases w1 <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, hne⟩
      simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget,
        Carbon.ObjLink.LinkPlacement.targetBase, beq_eq_false_iff_ne.mpr hne]
private theorem twinWords_realizes_eq (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (hno_ven : ∀ off, pl.veneerAt a1.id off = none) (base : BitVec 64) :
    ∀ (n off : Nat) (r1 r2 : List (BitVec 8)),
      twinWordsOk a1 a2 n off = true →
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
      (twinWords_realizes_eq a1 a2 pl hno_ven base (k + 1) (off + 4)
        (List.drop 4 r1) (List.drop 4 r2) hok.2)
private theorem codeAtomLoaded_twin (a1 a2 : CodeAtom) {pl : LinkPlacement}
    (hpl : CliParsePlacement pl)
    (haddr : pl.atomAddr a1.id = (twinPl pl).atomAddr a2.id)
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
private theorem fg_twin_loaded {pl : LinkPlacement} (hpl : CliParsePlacement pl) :
    CodeAtomLoaded cliFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) :=
  codeAtomLoaded_twin cliFinishGrowAtom stdFinishGrowAtom hpl (twinPl_addr_fg pl).symm
    (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
private theorem dr_twin_loaded {pl : LinkPlacement} (hpl : CliParsePlacement pl) :
    CodeAtomLoaded cliDoReserveAtom pl ⊢ CodeAtomLoaded stdDoReserveAtom (twinPl pl) :=
  codeAtomLoaded_twin cliDoReserveAtom stdDoReserveAtom hpl (twinPl_addr_dr pl).symm
    (by decide) (by decide) (by decide) (by decide)
/-! ## 2. `RawVecInner::{finish_grow, do_reserve_and_handle}` (`cliFinishGrowAtom`, `cliDoReserveAtom`) -/
theorem cli_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) := by
  rw [← twinPl_addr_fg pl]
  exact finish_grow_fresh_atom_ok (twinMallocng m) outPtr physAvail slotsAvail m.mallocStackNeed
    (Entails.trans (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) (fg_twin_loaded hpl))
    rfl rfl
    (by rw [twinPl_sym pl]; exact rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (by rw [twinPl_sym pl]; exact rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
theorem cli_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [← twinPl_addr_fg pl]
  exact finish_grow_realloc_atom_ok (twinMallocng m) outPtr oldPtr bs physAvail slotsAvail
    (Nat.max 64 m.reallocStackNeed)
    (Entails.trans (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) (fg_twin_loaded hpl))
    rfl
    (fun oldReq => by rw [twinPl_sym pl]; exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl.runtime hrt hm)
theorem cli_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) := by
  rw [← twinPl_addr_dr pl]
  exact do_reserve_fresh_atom_ok (twinMallocng m) selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail m.mallocStackNeed
    (Entails.trans (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) (dr_twin_loaded hpl))
    (Entails.trans (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) (fg_twin_loaded hpl))
    rfl rfl rfl
    (by rw [twinPl_sym pl]; exact rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (by rw [twinPl_sym pl]; exact rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
theorem cli_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [← twinPl_addr_dr pl]
  exact do_reserve_grow_atom_ok (twinMallocng m) selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
    (Entails.trans (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) (dr_twin_loaded hpl))
    (Entails.trans (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) (fg_twin_loaded hpl))
    rfl rfl
    (fun oldReq => by rw [twinPl_sym pl]; exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl.runtime hrt hm)
/-! ## 3. `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`, `48` B, `align = 8`) -/
@[expose] def rawVecGrowOneCap (oldCap : Nat) : Nat := Nat.max (2 * oldCap) 4
@[expose] def rawVecGrowOneFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newReq ≤ physAvail ∧ mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - mallocPhysCost newReq) (slotsAvail - mallocSlotsCost newReq)
theorem rawVecGrowOneFreshSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (es pa sa sn : Nat) :
    (rawVecGrowOneFreshSpec heap block selfPtr oldPtr es pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem rawVecGrowOneFreshSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (es pa sa sn : Nat) :
    (rawVecGrowOneFreshSpec heap block selfPtr oldPtr es pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[expose] def rawVecGrowOneGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newReq ≤ physAvail ∧ reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq) (slotsAvail - reallocSlotsCost newReq)
theorem rawVecGrowOneGrowSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (es oc : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (rawVecGrowOneGrowSpec heap block selfPtr oldPtr es oc bs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem rawVecGrowOneGrowSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (es oc : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (rawVecGrowOneGrowSpec heap block selfPtr oldPtr es oc bs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem grow_one_cap_reg {oldCap : Nat}
    (hmax : 48 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hlt := max_malloc_req_lt_pow63
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  dsimp only; simp only [decide_eq_true_eq, hdbl_eq]; exact bv_max_if hdbl_lt (by decide)
private theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
private theorem movw_48 : BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 48#64 := rfl
private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
        else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl
theorem grow_one_dir_entry_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowOneFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hreqMax, hphys, hslots⟩ => ?_
  subst hx0; sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hsz4 : (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat = 48 * 4 := rfl
  have h1_fg : 1 ≤ (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat := by decide
  have hmax_fg : (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := hreqMax
  have h8_fg : (8#64 : BitVec 64).toNat ≤ 16 := by decide
  have h8_le : (8#64 : BitVec 64).toNat ≤ (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat := by decide
  have hp_fg : mallocPhysCost ((48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat) ≤ physAvail := hphys
  have hs_fg : mallocSlotsCost ((48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat) ≤ slotsAvail := hslots
  have hfg := cli_finish_grow_fresh_atom_ok m ((rb.sp - 64#64) + 8#64) physAvail slotsAvail hpl hctx hrt hm
  sym_call hfg; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
theorem grow_one_dir_entry_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_dir_entry]
  exact grow_one_dir_entry_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm

theorem grow_one_dir_entry_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowOneGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hold1, holdNe, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt := max_malloc_req_lt_pow63
  have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [ho] at ht; change oldCap = 0 at ht; omega
  have hmo : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = 48 * oldCap := by
    change 48 * _ = _; rw [ho]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg hreqMax, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hbs_fg : bs.length ≤ 48 * (BitVec.ofNat 64 oldCap).toNat := by rwa [ho]
  have hle_fg : 48 * (BitVec.ofNat 64 oldCap).toNat ≤
      48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by
    rw [ho, hc]; exact Nat.mul_le_mul_left 48 (by omega)
  have h1_fg : 1 ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hmax_fg : 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat ≤ MAX_MALLOC_REQ := by rwa [hc]
  have h8_fg : 8 ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hp_fg : reallocPhysCost (48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ physAvail := by rwa [hc]
  have hs_fg : reallocSlotsCost (48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ slotsAvail := by rwa [hc]
  sep_rw [Entails.of_eq (show m.Block oldPtr (48 * oldCap) =
    m.Block oldPtr ((48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat) by rw [hmo])]
  sep_rw [Entails.of_eq (show ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (48 * oldCap - bs.length) =
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
      ((48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) by rw [hmo])]
  have hfg := cli_finish_grow_realloc_atom_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail hpl hctx hrt hm
  sym_call hfg; rw [ho, hc]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

theorem grow_one_dir_entry_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_dir_entry]
  exact grow_one_dir_entry_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm

/-! ## 4. `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, `47i`) -/

/-- Non-OOM contract for `<RawVecInner>::try_allocate_in(sret: x0, cap: x1, align: x2, elemSize: x3)`
when `1 ≤ elemSize * cap ≤ MAX_MALLOC_REQ` and `align ∈ {1, 2, 4, 8, 16}`: writes
`Ok(RawVecInner)` (`[0#64, cap, newPtr]`) to `sret`. -/
@[expose] def cliTryAllocateInFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let req := elemSize * cap
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = BitVec.ofNat 64 cap ∧
      rb.x2 = BitVec.ofNat 64 elemAlign ∧
      rb.x3 = BitVec.ofNat 64 elemSize ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      cap < 2 ^ 63 ∧ elemSize < 2 ^ 63 ∧
      (elemAlign = 1 ∨ elemAlign = 2 ∨ elemAlign = 4 ∨ elemAlign = 8 ∨ elemAlign = 16) ∧
      elemAlign ≤ req ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let req := elemSize * cap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + req ≤ USER_VA_LIMIT ∧
        newPtr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full newPtr ∗
      ptsToUninit newPtr req ∗
      block newPtr req ∗
      heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem cliTryAllocateInFreshSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap elemAlign elemSize pa sa asn : Nat) :
    (cliTryAllocateInFreshSpec heap block sretPtr cap elemAlign elemSize pa sa asn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cliTryAllocateInFreshSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap elemAlign elemSize pa sa asn : Nat) :
    (cliTryAllocateInFreshSpec heap block sretPtr cap elemAlign elemSize pa sa asn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem umulh64_eq_zero {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (hab : a * b < 2 ^ 63) :
    BitVec.truncate 64
      (((BitVec.ofNat 64 a).zeroExtend 128 * (BitVec.ofNat 64 b).zeroExtend 128) >>> 64) =
      0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 128), Nat.mod_eq_of_lt (by omega : b < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 128),
    Nat.div_eq_of_lt (by omega : a * b < 2 ^ 64)]
  rfl

theorem cli_try_allocate_in_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliTryAllocateInAtom.id) ctx
      (cliTryAllocateInFreshSpec m.Heap m.Block sretPtr cap elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliTryAllocateInAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven40 := hpl.no_veneers cliTryAllocateInAtom.id 0x40
  have hven4c := hpl.no_veneers cliTryAllocateInAtom.id 0x4c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [cliTryAllocateInFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hsret24, hcap63, hsz63, halignOk,
      halignLe, hreq1, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : elemSize * cap < 2 ^ 63 := Nat.lt_of_le_of_lt hreqMax max_malloc_req_lt_pow63
  have hm_eq : BitVec.ofNat 64 elemSize * BitVec.ofNat 64 cap = BitVec.ofNat 64 (elemSize * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : elemSize < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : elemSize * cap < 2 ^ 64)]
  have hreq_tn : (BitVec.ofNat 64 (elemSize * cap)).toNat = elemSize * cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_le16 : elemAlign ≤ 16 := by omega
  have hal_pos : 1 ≤ elemAlign := by omega
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have humulh := umulh64_eq_zero hsz63 hcap63 hlt63
  sym_stack_alloc 48
  sym_steps
  rw [hx1, hx2, hx3]
  sym_branch hbr_hi
  · rw [humulh] at hbr_hi; exact absurd hbr_hi (by decide)
  · sym_steps
    rw [hm_eq]
    sym_branch hbr_max
    · exfalso
      have hsub_tn : (0x8000000000000000#64 - BitVec.ofNat 64 elemAlign).toNat = 2 ^ 63 - elemAlign := by
        rw [BitVec.toNat_sub_of_le]
        · rw [hal_tn]; rfl
        · rw [BitVec.le_def, hal_tn]; change elemAlign ≤ 2 ^ 63; omega
      simp only [BitVec.lt_def, hsub_tn, hreq_tn, decide_eq_true_eq] at hbr_max
      have : MAX_MALLOC_REQ ≤ 2 ^ 63 - 16 := by decide
      omega
    · sym_branch hbr_z
      · exfalso
        have hz : (BitVec.ofNat 64 (elemSize * cap)).toNat = 0 := by
          rw [beq_iff_eq.mp hbr_z]; rfl
        omega
      · sym_steps
        sym_call hshim
        sym_steps
        have hpure_alloc :
            1 ≤ (BitVec.ofNat 64 (elemSize * cap)).toNat ∧
              (BitVec.ofNat 64 (elemSize * cap)).toNat ≤ MAX_MALLOC_REQ ∧
              (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
              (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 (elemSize * cap)).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 (elemSize * cap)).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.ofNat 64 (elemSize * cap)).toNat ≤ slotsAvail := by
          rw [hreq_tn, hal_tn]
          exact ⟨hreq1, hreqMax, hal_le16, halignLe, hphys, hslots⟩
        sym_call halloc
        sym_open_inv as ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩
        rw [hreq_tn] at hnew_va hnew_bnd ⊢
        sym_branch hbr_oom
        · exfalso; exact hnew_ne (beq_iff_eq.mp hbr_oom)
        · have huninit24 : ptsToUninit rb.x0 24 =
              (ptsToUninit rb.x0 8 ∗ ptsToUninit (rb.x0 + 8#64) 16) :=
            Carbon.ptsToUninit_add (m := 8) (n := 16) (by decide)
          rw [huninit24]
          sym_steps
          sym_stack_free
          sym_ret
          have hp16 : ptsTo (rb.x0 + 8#64) .full
              (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 rb_ret.x0) =
              (ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
               ptsToU64 (rb.x0 + 16#64) .full rb_ret.x0) := by
            have h := (ptsToU64_pair_eq (rb.x0 + 8#64) (BitVec.ofNat 64 cap) rb_ret.x0).symm
            rwa [show (rb.x0 + 8#64) + 8#64 = rb.x0 + 16#64 by bv_omega] at h
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0))
          refine Entails.trans ?_ (bupd_intro _)
          rw [hp16]
          exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by sep_frame)

/-! ## 5. `<str as ToOwned>::to_owned` (`strToOwnedAtom`, `25i`) -/

/-- Non-empty `<str as ToOwned>::to_owned(sret: x0, srcPtr: x1, len: x2)` contract (`1 ≤ bs.length`). -/
@[expose] def strToOwnedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = srcPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      1 ≤ bs.length ∧
      bs.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost bs.length ≤ physAvail ∧
      mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo srcPtr dqSrc bs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own block sretPtr .full bs ∗
    ptsTo srcPtr dqSrc bs ∗
    heap (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length)

theorem strToOwnedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8)) (pa sa asn : Nat) :
    (strToOwnedSpec heap block sretPtr srcPtr dqSrc bs pa sa asn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strToOwnedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8)) (pa sa asn : Nat) :
    (strToOwnedSpec heap block sretPtr srcPtr dqSrc bs pa sa asn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem str_to_owned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dqSrc bs physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded strToOwnedAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven1c := hpl.no_veneers strToOwnedAtom.id 0x1c
  have hven28 := hpl.no_veneers strToOwnedAtom.id 0x28
  have hven3c := hpl.no_veneers strToOwnedAtom.id 0x3c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSrc bs hpl.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [strToOwnedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsret24, hsrcBnd, hbs1, hbsMax, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have hbs63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hbsMax max_malloc_req_lt_pow63
  have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_call hshim
  sym_steps
  have hpure_alloc :
      1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
        (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧
        (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
        mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
        mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
    rw [hbs_tn]; exact ⟨hbs1, hbsMax, by decide, hbs1, hphys, hslots⟩
  sym_call halloc
  sym_open_inv as ⟨hnew_ne, _, _, hnew_bnd⟩
  obtain ⟨bufPtr, hbuf⟩ : ∃ bufPtr, rb_ret.x0 = bufPtr := ⟨rb_ret.x0, rfl⟩
  rw [hbuf] at hnew_ne hnew_bnd ⊢
  rw [hbs_tn] at hnew_bnd ⊢
  sym_branch hbr_oom
  · exfalso; exact hnew_ne (beq_iff_eq.mp hbr_oom)
  · sym_steps
    have hmc0 : bs.length = (BitVec.ofNat 64 bs.length).toNat := hbs_tn.symm
    have hmc1 : bufPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
      rwa [hbs_tn]
    have hmc2 : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
      rwa [hbs_tn]
    rw [show ptsToUninit bufPtr bs.length =
      ptsToUninit bufPtr (BitVec.ofNat 64 bs.length).toNat by rw [hbs_tn]]
    sym_call hmemcpy
    have huninit24 : ptsToUninit rb.x0 24 =
        (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8) :=
      Carbon.ptsToUninit_add (m := 16) (n := 8) (by decide)
    rw [huninit24]
    sym_steps
    sym_stack_free
    sym_ret
    have hnz : bs.length ≠ 0 := by omega
    have hp16 : ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 bufPtr) =
        (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb.x0 + 8#64) .full bufPtr) :=
      (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 bs.length) bufPtr).symm
    refine Entails.trans ?_ (bupd_intro _)
    rw [hp16]
    have hvec : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (rb.x0 + 8#64) .full bufPtr ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr .full bs ∗ m.Block bufPtr bs.length) ⊢
        RustVecU8Own m.Block rb.x0 .full bs := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ bs.length)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      exact pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, hbs63, hnew_ne, hnew_bnd⟩ (by sep_cancel)
    sep_rw [hvec]
    sep_frame

end LibsignalBinary.Proofs.Cli.ParseAlloc
