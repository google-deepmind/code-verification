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
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
/-! # `libsignal-protocol` Allocation, Slice, & Clone Contracts (`Protocol.AllocGrow`) — Reusable `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` lemmas -/
set_option autoImplicit false

public section
namespace LibsignalBinary.Proofs.Protocol.AllocGrow
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_r false_elim)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec finishGrowFreshSpec finishGrowReallocSpec doReserveFreshSpec doReserveGrowSpec finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok do_reserve_fresh_atom_ok do_reserve_grow_atom_ok rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_pos)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own)
open LibsignalBinary.Generated.Protocol (rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsaH01afIOROt_18libsignal_protocolAtom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtom rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtom rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQAtom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom)
abbrev protoFinishGrowAtom := rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsaH01afIOROt_18libsignal_protocolAtom
abbrev protoDoReserveAtom := rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtom
abbrev growOneChainAtom := rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtom
abbrev growOneSpeAtom := rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQAtom
abbrev vecAppendElementsAtom := rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom
abbrev vecIntoBoxedSliceAtom := rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom
abbrev boxSliceTryCloneAtom := rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom
abbrev vecVecU8CloneAtom := rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom
@[expose] def growOneSpeSym : String := "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_"
@[expose] def growOneChainSym : String := "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_"
@[expose] def growOneMessageKeySym : String := "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyE8grow_oneBW_"
/-! ## 1. Shared Helpers & COMDAT-Twin Reduction (`finish_grow` & `do_reserve_and_handle`) -/
private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
private theorem pure_eq_true {P : Prop} (h : P) : (⌜P⌝ : SepProp) = ⌜True⌝ :=
  congrArg Carbon.pure (propext ⟨fun _ => trivial, fun _ => h⟩)
private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)
private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := (by sep_perm); rw [h]; exact Reaches.pure_left hk
private theorem reaches_exists_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α : Type} {A B C rest : SepProp} {F : α → SepProp} {post : BitVec 64 → SepProp} (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ F x ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, F x) ∗ rest) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left hk
private theorem reaches_pure_in_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ rest) post := by have h : (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ rest)) := (by sep_perm); rw [h]; exact Reaches.pure_left hk
private theorem reaches_exists_4th_end {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α : Type} {A B C : SepProp} {F : α → SepProp} {post : BitVec 64 → SepProp} (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ F x) post) : Reaches onExit pc (A ∗ B ∗ C ∗ ∃ₛ x, F x) post := by
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left hk
private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) : ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by have hsp_lt := sp.isLt; have hsub : (sp - 64#64).toNat = sp.toNat - 64 := (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl); rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
private theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) : (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) = ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := (by simp [leBytes64]); have h1 : (leBytes64 v1).length = 8 := (by simp [leBytes64]); have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide); rw [h0] at happ; exact happ.symm
private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := (by rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy])
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]
private abbrev stdFinishGrowAtom := VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
private abbrev stdDoReserveAtom := VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
private abbrev stdFgSym : String := "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"
private def twinPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == stdFinishGrowAtom.id then pl.atomAddr protoFinishGrowAtom.id
      else if id == stdDoReserveAtom.id then pl.atomAddr protoDoReserveAtom.id
      else pl.atomAddr id
    symAddr := fun s => if s == stdFgSym then pl.atomAddr protoFinishGrowAtom.id else pl.symAddr s
    veneerAt := fun _ _ => none }
private theorem twinPl_addr_fg (pl : LinkPlacement) : (twinPl pl).atomAddr stdFinishGrowAtom.id = pl.atomAddr protoFinishGrowAtom.id := by unfold twinPl; dsimp only; rw [beq_self_eq_true]; rfl
private theorem twinPl_addr_dr (pl : LinkPlacement) : (twinPl pl).atomAddr stdDoReserveAtom.id = pl.atomAddr protoDoReserveAtom.id := by have hne : (stdDoReserveAtom.id == stdFinishGrowAtom.id) = false := (by decide); unfold twinPl; dsimp only; rw [hne, beq_self_eq_true]; rfl
private theorem twinPl_sym {s : String} (pl : LinkPlacement) (h : (s == stdFgSym) = false := by decide) : (twinPl pl).symAddr s = pl.symAddr s := by unfold twinPl; dsimp only; rw [h]; rfl
private def twinMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) : MallocngIface onExit (twinPl pl) :=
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
     | .atom id1 0, .sym s2 false => id1 == protoFinishGrowAtom.id && s2 == stdFgSym
     | .atom id1 0, .atom id2 0 => id1 == protoFinishGrowAtom.id && id2 == stdFinishGrowAtom.id
     | _, _ => false)
  | _, _ => false
private def twinWordsOk (a1 a2 : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | 1, off => twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off) (Carbon.ObjLink.relocSiteAt a2.relocs off)
  | k + 2, off =>
    match Carbon.ObjLink.relaxableAdrpAddAt a1 off, Carbon.ObjLink.relaxableAdrpAddAt a2 off with
    | none, none =>
      match Carbon.ObjLink.relaxableGotPairAt a1 off, Carbon.ObjLink.relaxableGotPairAt a2 off with
      | none, none =>
        match Carbon.ObjLink.relaxableTlsIePairAt a1 off, Carbon.ObjLink.relaxableTlsIePairAt a2 off with
        | none, none =>
          twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off) (Carbon.ObjLink.relocSiteAt a2.relocs off) &&
          twinWordsOk a1 a2 (k + 1) (off + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural n => n
private theorem twinWord_realizes_eq {id1 : Carbon.ObjLink.AtomId} (id2 : Carbon.ObjLink.AtomId) {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {o1 o2 : Option RelocSite} (hven : pl.veneerAt id1 off = none) : twinRelocOk o1 o2 = true →
    (match o1 with | none => wElf == w0 | some r => Carbon.ObjLink.singleRelocRealizesWord id1 pl pc off w0 wElf r) = (match o2 with | none => wElf == w0 | some r => Carbon.ObjLink.singleRelocRealizesWord id2 (twinPl pl) pc off w0 wElf r) := by
  intro hok; cases o1 <;> cases o2 <;> simp only [twinRelocOk] at hok ⊢
  · contradiction
  · contradiction
  · rename_i r1 r2; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hk1, hk2⟩, ha1⟩, ha2⟩, htgt⟩
    unfold Carbon.ObjLink.singleRelocRealizesWord; rw [hk1, hk2, ha1, ha2, hven]; dsimp only [twinPl]
    rcases rt1 : r1.target with ⟨idA, offA⟩ | ⟨s1, w1⟩ <;> rcases rt2 : r2.target with ⟨idB, offB⟩ | ⟨s2, w2⟩ <;> rw [rt1, rt2] at htgt
    · cases offA <;> cases offB <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget, Carbon.ObjLink.LinkPlacement.targetBase]
    · cases offA <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget, Carbon.ObjLink.LinkPlacement.targetBase]
    · simp at htgt
    · cases w1 <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, hne⟩
      simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget, Carbon.ObjLink.LinkPlacement.targetBase, beq_eq_false_iff_ne.mpr hne]
private theorem twinWords_realizes_eq (a1 a2 : CodeAtom) (pl : LinkPlacement) (hno_ven : ∀ off, pl.veneerAt a1.id off = none) (base : BitVec 64) : ∀ (n off : Nat) (r1 r2 : List (BitVec 8)), twinWordsOk a1 a2 n off = true → Carbon.ObjLink.codeAtomRealizesWords a1 pl base n off r1 r2 =
    Carbon.ObjLink.codeAtomRealizesWords a2 (twinPl pl) base n off r1 r2
  | 0, _, _, _, _ => rfl
  | 1, off, _, _, hok => by
    simp only [twinWordsOk] at hok; simp only [Carbon.ObjLink.codeAtomRealizesWords]
    exact twinWord_realizes_eq a2.id (hno_ven off) hok
  | k + 2, off, r1, r2, hok => by
    simp only [twinWordsOk] at hok; simp only [Carbon.ObjLink.codeAtomRealizesWords]
    cases had1 : Carbon.ObjLink.relaxableAdrpAddAt a1 off <;> cases had2 : Carbon.ObjLink.relaxableAdrpAddAt a2 off <;>
      simp only [had1, had2] at hok ⊢ <;> try contradiction
    cases hg1 : Carbon.ObjLink.relaxableGotPairAt a1 off <;> cases hg2 : Carbon.ObjLink.relaxableGotPairAt a2 off <;>
      simp only [hg1, hg2] at hok ⊢ <;> try contradiction
    cases ht1 : Carbon.ObjLink.relaxableTlsIePairAt a1 off <;> cases ht2 : Carbon.ObjLink.relaxableTlsIePairAt a2 off <;>
      simp only [ht1, ht2, Bool.and_eq_true] at hok ⊢ <;> try contradiction
    exact congr (congrArg (· && ·) (twinWord_realizes_eq a2.id (hno_ven off) hok.1)) (twinWords_realizes_eq a1 a2 pl hno_ven base (k + 1) (off + 4) (List.drop 4 r1) (List.drop 4 r2) hok.2)
private theorem codeAtomLoaded_twin (a1 a2 : CodeAtom) {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) (haddr : pl.atomAddr a1.id = (twinPl pl).atomAddr a2.id) (hbytes : a1.bytes = a2.bytes) (halign : a1.align = a2.align) (hrel2 : a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) = true)
    (hwords : twinWordsOk a1 a2 (a1.bytes.length / 4) 0 = true) : CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (twinPl pl) := by
  unfold CodeAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal1
  have hreal2 : Carbon.ObjLink.codeAtomRealizesSlice a2 (twinPl pl) slice = true := by
    unfold Carbon.ObjLink.codeAtomRealizesSlice at hreal1 ⊢; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal1 ⊢
    rcases hreal1 with ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, _⟩, hw1⟩
    have hw2 := hw1; rw [twinWords_realizes_eq a1 a2 pl (hpl.no_veneers a1.id) (pl.atomAddr a1.id) (a1.bytes.length / 4) 0 a1.bytes slice hwords, haddr, hbytes] at hw2; rw [hbytes] at hm4 hsl; rw [haddr, halign] at hal; rw [haddr, hbytes] at hbnd
    exact ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, hrel2⟩, hw2⟩
  rw [haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl) (sepExists_intro (fun s => ⌜Carbon.ObjLink.codeAtomRealizesSlice a2 (twinPl pl) s = true⌝ ∗ Carbon.codeAt ((twinPl pl).atomAddr a2.id) s) slice)
set_option maxRecDepth 4096 in
private theorem fg_twin_loaded {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) : CodeAtomLoaded protoFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) :=
  codeAtomLoaded_twin protoFinishGrowAtom stdFinishGrowAtom hpl (twinPl_addr_fg pl).symm (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
private theorem dr_twin_loaded {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) : CodeAtomLoaded protoDoReserveAtom pl ⊢ CodeAtomLoaded stdDoReserveAtom (twinPl pl) :=
  codeAtomLoaded_twin protoDoReserveAtom stdDoReserveAtom hpl (twinPl_addr_dr pl).symm (by decide) (by decide) (by decide) (by decide)
/-! ## 2. `RawVecInner::finish_grow` & `do_reserve_and_handle` -/
theorem protoFinishGrowFreshSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (pa sa sn : Nat) : (finishGrowFreshSpec heap block outPtr pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoFinishGrowFreshSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (pa sa sn : Nat) : (finishGrowFreshSpec heap block outPtr pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoFinishGrowReallocSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa sn : Nat) : (finishGrowReallocSpec heap block outPtr oldPtr bs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoFinishGrowReallocSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa sn : Nat) : (finishGrowReallocSpec heap block outPtr oldPtr bs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoDoReserveFreshSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (ea es pa sa sn : Nat) : (doReserveFreshSpec heap block selfPtr oldPtr ea es pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoDoReserveFreshSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (ea es pa sa sn : Nat) : (doReserveFreshSpec heap block selfPtr oldPtr ea es pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoDoReserveGrowSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (ea es oc : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) : (doReserveGrowSpec heap block selfPtr oldPtr ea es oc bs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoDoReserveGrowSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (ea es oc : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) : (doReserveGrowSpec heap block selfPtr oldPtr ea es oc bs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem proto_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) := by
  rw [← twinPl_addr_fg pl]
  exact finish_grow_fresh_atom_ok (twinMallocng m) outPtr physAvail slotsAvail m.mallocStackNeed (Entails.trans (Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)) (fg_twin_loaded hpl)) rfl rfl (by rw [twinPl_sym pl]; exact rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (by rw [twinPl_sym pl]; exact rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
theorem proto_finish_grow_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr protoFinishGrowAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) := by rw [hsym]; exact proto_finish_grow_fresh_atom_ok m outPtr physAvail slotsAvail hpl hctx hrt hm
theorem proto_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [← twinPl_addr_fg pl]
  exact finish_grow_realloc_atom_ok (twinMallocng m) outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed) (Entails.trans (Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)) (fg_twin_loaded hpl)) rfl (fun oldReq => by rw [twinPl_sym pl]; exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl.runtime hrt hm)
theorem proto_finish_grow_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr protoFinishGrowAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [hsym]; exact proto_finish_grow_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail hpl hctx hrt hm
theorem proto_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize physAvail slotsAvail m.mallocStackNeed) := by
  rw [← twinPl_addr_dr pl]
  exact do_reserve_fresh_atom_ok (twinMallocng m) selfPtr oldPtr elemAlign elemSize physAvail slotsAvail m.mallocStackNeed (Entails.trans (Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)) (dr_twin_loaded hpl)) (Entails.trans (Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)) (fg_twin_loaded hpl)) rfl rfl rfl
    (by rw [twinPl_sym pl]; exact rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (by rw [twinPl_sym pl]; exact rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
theorem proto_do_reserve_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr protoDoReserveAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize physAvail slotsAvail m.mallocStackNeed) := by rw [hsym]; exact proto_do_reserve_fresh_atom_ok m selfPtr oldPtr elemAlign elemSize physAvail slotsAvail hpl hctx hrt hm
theorem proto_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [← twinPl_addr_dr pl]
  exact do_reserve_grow_atom_ok (twinMallocng m) selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed) (Entails.trans (Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)) (dr_twin_loaded hpl)) (Entails.trans (Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)) (fg_twin_loaded hpl)) rfl rfl
    (fun oldReq => by rw [twinPl_sym pl]; exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl.runtime hrt hm)
theorem proto_do_reserve_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr protoDoReserveAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx
    (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [hsym]; exact proto_do_reserve_grow_atom_ok m selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail hpl hctx hrt hm
/-! ## 3. `RawVec<{Chain, MessageKey, SignalProtocolError}>::grow_one` (`104`B & `48`B) -/
@[expose] def rawVecGrowOneCap (oldCap : Nat) : Nat := Nat.max (2 * oldCap) 4
@[expose] def rawVecGrowOneFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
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
theorem rawVecGrowOneFreshSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (es pa sa sn : Nat) : (rawVecGrowOneFreshSpec heap block selfPtr oldPtr es pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem rawVecGrowOneFreshSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (es pa sa sn : Nat) : (rawVecGrowOneFreshSpec heap block selfPtr oldPtr es pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[expose] def rawVecGrowOneGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap; let newCap := rawVecGrowOneCap oldCap; let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newReq ≤ physAvail ∧ reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap; let newCap := rawVecGrowOneCap oldCap; let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq) (slotsAvail - reallocSlotsCost newReq)
theorem rawVecGrowOneGrowSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (es oc : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) : (rawVecGrowOneGrowSpec heap block selfPtr oldPtr es oc bs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem rawVecGrowOneGrowSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (es oc : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) : (rawVecGrowOneGrowSpec heap block selfPtr oldPtr es oc bs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem grow_one_cap_reg {elemSize oldCap : Nat} (hsz : 1 ≤ elemSize) (hmax : elemSize * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) : (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 oldCap <<< 1 else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hcap_le : rawVecGrowOneCap oldCap ≤ elemSize * rawVecGrowOneCap oldCap := (by simpa using Nat.mul_le_mul_right (rawVecGrowOneCap oldCap) hsz); have hlt := max_malloc_req_lt_pow63; have hdbl_lt : 2 * oldCap < 2 ^ 64 := (by have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega)
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega); dsimp only; simp only [decide_eq_true_eq, hdbl_eq]; exact bv_max_if hdbl_lt (by decide)
private theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
private theorem movw_48 : BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 48#64 := rfl
private theorem movw_104 : BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 := rfl
private theorem cap0_reg : (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64 else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64 else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl
private theorem fg_fresh_pre {sp szBv : BitVec 64} {sz pa sa : Nat} (h64 : 64 ≤ sp.toNat) (hsz : szBv.toNat = sz) (hge8 : 8 ≤ sz * 4) (hmax : sz * 4 ≤ MAX_MALLOC_REQ) (hp : mallocPhysCost (sz * 4) ≤ pa) (hs : mallocSlotsCost (sz * 4) ≤ sa) : True ∧ (sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ True ∧
    1 ≤ szBv.toNat * (4#64 : BitVec 64).toNat ∧ szBv.toNat * (4#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ szBv.toNat * (4#64 : BitVec 64).toNat ∧ mallocPhysCost (szBv.toNat * (4#64 : BitVec 64).toNat) ≤ pa ∧
    mallocSlotsCost (szBv.toNat * (4#64 : BitVec 64).toNat) ≤ sa := by have hb := sp_out_no_wrap h64; have hm : szBv.toNat * (4#64 : BitVec 64).toNat = sz * 4 := (by rw [hsz]; rfl); rw [hm]; exact ⟨trivial, by omega, trivial, by omega, hmax, by decide, hge8, hp, hs⟩
private theorem grow_one_realloc_facts {sz oldCap : Nat} (hsz : 8 ≤ sz) (hold1 : 1 ≤ oldCap) (hmax : sz * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) : (BitVec.ofNat 64 oldCap).toNat = oldCap ∧ (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap ∧
    BitVec.ofNat 64 oldCap ≠ 0#64 ∧ sz * oldCap ≤ sz * rawVecGrowOneCap oldCap ∧ 8 ≤ sz * rawVecGrowOneCap oldCap := by
  have hlt := max_malloc_req_lt_pow63; have hc_le : rawVecGrowOneCap oldCap ≤ sz * rawVecGrowOneCap oldCap := (by simpa using Nat.mul_le_mul_right (rawVecGrowOneCap oldCap) (by omega : 1 ≤ sz)); have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; have h32 : 8 * 4 ≤ sz * rawVecGrowOneCap oldCap := Nat.mul_le_mul hsz hc_ge4; have ho_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  refine ⟨ho_tn, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_, Nat.mul_le_mul_left sz (by omega), by omega⟩; intro hz; have ht := congrArg BitVec.toNat hz; rw [ho_tn] at ht; change oldCap = 0 at ht; omega
set_option hygiene false in
local macro "prove_grow_one_fresh" atom:ident szBv:term : tactic => `(tactic| {
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowOneFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hreqMax, hphys, hslots⟩ => ?_
  subst hx0; sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_8]; (try rw [movw_104]); (try rw [movw_48])
  have ⟨_, hsretBnd, _, _, _, _, _, _, _⟩ := fg_fresh_pre (szBv := $szBv) hsp_bound rfl (by decide) hreqMax hphys hslots
  have hfg := proto_finish_grow_fresh_atom_ok m ((rb.sp - 64#64) + 8#64) physAvail slotsAvail hpl hctx hrt hm
  sym_call hfg; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame })
set_option hygiene false in
local macro "prove_grow_one_grow" atom:ident sz:num szBv:term : tactic => `(tactic| {
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowOneGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hold1, holdNe, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0; obtain ⟨ho, hc, holdBvNe, hleReq, h8Req⟩ := grow_one_realloc_facts (by decide : 8 ≤ $sz) hold1 hreqMax
  have hmo : ($szBv : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = $sz * oldCap := by change $sz * _ = _; rw [ho]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg (elemSize := $sz) (by decide) hreqMax, movw_8]; (try rw [movw_104]); (try rw [movw_48])
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hbs_fg : bs.length ≤ $sz * (BitVec.ofNat 64 oldCap).toNat := by rwa [ho]
  have hle_fg : $sz * (BitVec.ofNat 64 oldCap).toNat ≤ $sz * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [ho, hc]; exact hleReq
  have h1_fg : 1 ≤ $sz * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hmax_fg : $sz * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat ≤ MAX_MALLOC_REQ := by rwa [hc]
  have h8_fg : 8 ≤ $sz * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rwa [hc]
  have hp_fg : reallocPhysCost ($sz * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ physAvail := by rwa [hc]
  have hs_fg : reallocSlotsCost ($sz * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ slotsAvail := by rwa [hc]
  sep_rw [Entails.of_eq (show m.Block oldPtr ($sz * oldCap) = m.Block oldPtr (($szBv : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat) by rw [hmo])]
  sep_rw [Entails.of_eq (show ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) ($sz * oldCap - bs.length) =
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (($szBv : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) by rw [hmo])]
  have hfg := proto_finish_grow_realloc_atom_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs physAvail slotsAvail hpl hctx hrt hm
  sym_call hfg; rw [ho, hc]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame })
theorem grow_one_chain_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 physAvail slotsAvail m.mallocStackNeed) := by prove_grow_one_fresh growOneChainAtom 104#64
theorem grow_one_chain_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneChainSym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 physAvail slotsAvail m.mallocStackNeed) := by rw [growOneChainSym, hpl.sym_27]; exact grow_one_chain_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_message_key_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 physAvail slotsAvail m.mallocStackNeed) := by rw [growOneMessageKeySym, hpl.sym_28]; exact grow_one_chain_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_chain_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by prove_grow_one_grow growOneChainAtom 104 104#64
theorem grow_one_chain_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneChainSym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [growOneChainSym, hpl.sym_27]; exact grow_one_chain_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_message_key_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [growOneMessageKeySym, hpl.sym_28]; exact grow_one_chain_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_spe_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneSpeAtom.id) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by prove_grow_one_fresh growOneSpeAtom 48#64
theorem grow_one_spe_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneSpeSym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by rw [growOneSpeSym, hpl.sym_26]; exact grow_one_spe_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_spe_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneSpeAtom.id) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by prove_grow_one_grow growOneSpeAtom 48 48#64
theorem grow_one_spe_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneSpeSym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [growOneSpeSym, hpl.sym_26]; exact grow_one_spe_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm
/-! ## 4. `Vec<u8>::append_elements` (`vecAppendElementsAtom`) -/
@[expose] def RustVecU8CapOwn (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr dq bs ∗
      (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))
theorem rustVecU8Own_eq_exists_cap (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, RustVecU8CapOwn block hdrPtr dq cap bs := rfl
theorem rustVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp} {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} : RustVecU8CapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => RustVecU8CapOwn block hdrPtr dq c bs) cap
@[expose] def vecAppendCapAfter (cap len otherLen : Nat) : Nat :=
  if len + otherLen ≤ cap then cap else rawVecGrowCapGen 1 cap (len + otherLen)
@[expose] def vecAppendPhysAfter (cap len otherLen physAvail : Nat) : Nat :=
  if len + otherLen ≤ cap then physAvail
  else let nc := rawVecGrowCapGen 1 cap (len + otherLen)
    if cap = 0 then physAvail - mallocPhysCost nc else physAvail - reallocPhysCost nc + freePhysRefund cap
@[expose] def vecAppendSlotsAfter (cap len otherLen slotsAvail : Nat) : Nat :=
  if len + otherLen ≤ cap then slotsAvail
  else let nc := rawVecGrowCapGen 1 cap (len + otherLen)
    if cap = 0 then slotsAvail - mallocSlotsCost nc else slotsAvail - reallocSlotsCost nc
@[expose] def VecAppendBudgetOk (cap len otherLen physAvail slotsAvail : Nat) : Prop :=
  if len + otherLen ≤ cap then True
  else let nc := rawVecGrowCapGen 1 cap (len + otherLen)
    nc ≤ MAX_MALLOC_REQ ∧
      (if cap = 0 then mallocPhysCost nc ≤ physAvail ∧ mallocSlotsCost nc ≤ slotsAvail
       else reallocPhysCost nc ≤ physAvail ∧ reallocSlotsCost nc ≤ slotsAvail)
@[expose] def vecAppendElementsSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8)) (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + subStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = otherPtr ∧ rb.x2 = BitVec.ofNat 64 other.length ∧
      other.length < 2 ^ 63 ∧ otherPtr.toNat + other.length ≤ 2 ^ 64 ∧
      VecAppendBudgetOk cap bs.length other.length physAvail slotsAvail⌝ ∗
    RustVecU8CapOwn block selfPtr .full cap bs ∗ ptsTo otherPtr dq other ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8CapOwn block selfPtr .full (vecAppendCapAfter cap bs.length other.length) (bs ++ other) ∗
    ptsTo otherPtr dq other ∗
    heap (vecAppendPhysAfter cap bs.length other.length physAvail)
      (vecAppendSlotsAfter cap bs.length other.length slotsAvail)
theorem vecAppendElementsSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8)) (pa sa sn : Nat) :
    (vecAppendElementsSpec heap block selfPtr otherPtr dq cap bs other pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vecAppendElementsSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8)) (pa sa sn : Nat) :
    (vecAppendElementsSpec heap block selfPtr otherPtr dq cap bs other pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem pack_rustVecU8CapOwn {block : BitVec 64 → Nat → SepProp} {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ⊢ RustVecU8CapOwn block ptr .full cap bs := by dsimp only [RustVecU8CapOwn]; refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_true hp]; simp only [↓reduceIte]; sep_frame
theorem vec_append_elements_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other physAvail slotsAvail
    (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecAppendElementsAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_memcpy := hpl.no_veneers vecAppendElementsAtom.id 0x3c; have hven_dr := hpl.no_veneers vecAppendElementsAtom.id 0x70
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq other) := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq other hpl.runtime.sym_memcpy); apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [vecAppendElementsSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hother63, hotherBnd, hbud⟩ => ?_; subst hx0 hx1
  conv in RustVecU8CapOwn _ _ _ cap bs => dsimp only [RustVecU8CapOwn]
  refine reaches_exists_4th fun bufPtr => reaches_pure_in_4th fun ⟨hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩ => ?_; have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hoth_tn : (BitVec.ofNat 64 other.length).toNat = other.length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hadd_len : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 other.length = BitVec.ofNat 64 (bs ++ other).length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hbs_tn, hoth_tn, Nat.mod_eq_of_lt (by omega), List.length_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (cap - bs.length) := by
    apply BitVec.eq_of_toNat_eq; have hle : BitVec.ofNat 64 bs.length ≤ BitVec.ofNat 64 cap := (by rw [BitVec.le_def, hbs_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hbsCap); rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, hbs_tn, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhi_iff : (BitVec.ofNat 64 (cap - bs.length) < BitVec.ofNat 64 other.length) ↔ cap < bs.length + other.length := (by rw [BitVec.lt_def, BitVec.toNat_ofNat, hoth_tn, Nat.mod_eq_of_lt (by omega)]; omega); sym_stack_alloc 48; sym_steps; rw [hx2, hsub_eq]; sym_branch hbr_hi
  · have hgrow : ¬ (bs.length + other.length ≤ cap) := (by simp only [decide_eq_true_eq] at hbr_hi; have := hhi_iff.mp hbr_hi; omega); dsimp only [VecAppendBudgetOk] at hbud; simp only [hgrow, ↓reduceIte] at hbud; obtain ⟨hnewMax, hcost⟩ := hbud; let nc := rawVecGrowCapGen 1 cap (bs.length + other.length)
    have hncGe : bs.length + other.length ≤ nc := rawVecGrowCapGen_ge_req 1 cap _; have hncPos : 1 ≤ nc := rawVecGrowCapGen_pos 1 cap _; have hnc63 : nc < 2 ^ 63 := (by have := max_malloc_req_lt_pow63; omega); have hnc_ne0 : nc ≠ 0 := (by omega)
    sym_steps; by_cases hcap0 : cap = 0
    · subst hcap0; have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs_nil; simp only [↓reduceIte, emp_sepConj] at hcost ⊢; have hself16 : rb.x0.toNat + 16 ≤ 2 ^ 64 := (by omega)
      have hmax_dr : 1 * rawVecGrowCapGen 1 0 ((BitVec.ofNat 64 ([] : List (BitVec 8)).length).toNat + (BitVec.ofNat 64 other.length).toNat) ≤ MAX_MALLOC_REQ := (by rw [hoth_tn, Nat.one_mul]; exact hnewMax)
      have hp_dr : mallocPhysCost (1 * rawVecGrowCapGen 1 0 ((BitVec.ofNat 64 ([] : List (BitVec 8)).length).toNat + (BitVec.ofNat 64 other.length).toNat)) ≤ physAvail := (by rw [hoth_tn, Nat.one_mul]; exact hcost.1)
      have hs_dr : mallocSlotsCost (1 * rawVecGrowCapGen 1 0 ((BitVec.ofNat 64 ([] : List (BitVec 8)).length).toNat + (BitVec.ofNat 64 other.length).toNat)) ≤ slotsAvail := (by rw [hoth_tn, Nat.one_mul]; exact hcost.2); have hdr := proto_do_reserve_fresh_atom_ok m rb.x0 bufPtr 1 1 physAvail slotsAvail hpl hctx hrt hm
      sym_call hdr; simp only [List.length_nil, Nat.zero_add, hoth_tn, Nat.one_mul]; sym_open_inv as ⟨newPtr, hnewNe, _, _, hnewBnd⟩; have hnc0 : rawVecGrowCapGen 1 0 other.length = nc := (by simp [nc])
      have hsp : ptsToUninit newPtr (rawVecGrowCapGen 1 0 other.length) = (ptsToUninit newPtr other.length ∗ ptsToUninit (newPtr + BitVec.ofNat 64 other.length) (rawVecGrowCapGen 1 0 other.length - other.length)) := by
        have h := ptsToUninit_add (addr := newPtr) (m := other.length) (n := rawVecGrowCapGen 1 0 other.length - other.length) (by omega)
        rwa [show other.length + (rawVecGrowCapGen 1 0 other.length - other.length) = rawVecGrowCapGen 1 0 other.length by omega] at h
      sep_rw [Entails.of_eq hsp]; sym_steps; try simp only [List.length_nil, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      have hmc1 : newPtr.toNat + (BitVec.ofNat 64 other.length).toNat ≤ 2 ^ 64 := (by rw [hoth_tn]; omega); have hmc2 : rb.x1.toNat + (BitVec.ofNat 64 other.length).toNat ≤ 2 ^ 64 := (by rw [hoth_tn]; exact hotherBnd); have hmc0 : other.length = (BitVec.ofNat 64 other.length).toNat := hoth_tn.symm
      sym_call hmemcpy; sym_steps; sym_stack_free; try simp only [List.length_nil, BitVec.ofNat_eq_ofNat, BitVec.zero_add]
      sym_ret; have hno0 : ¬ (other.length ≤ 0) := by simpa using hgrow
      simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, Nat.zero_add, hno0, ↓reduceIte]; have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := rb.x0) (bufPtr := newPtr) (cap := rawVecGrowCapGen 1 0 other.length) (bs := other) ⟨hself24, by omega, by omega, hnewNe, hnewBnd⟩
      simp only [show rawVecGrowCapGen 1 0 other.length ≠ 0 by omega, ↓reduceIte] at hpack; sep_rw [hpack]; sep_frame
    · simp only [hcap0, ↓reduceIte] at hcost ⊢; have hself16 : rb.x0.toNat + 16 ≤ 2 ^ 64 := (by omega); have hcap1 : 1 ≤ cap := (by omega); have hbs1 : bs.length ≤ 1 * cap := (by omega)
      have hmax_dr : 1 * rawVecGrowCapGen 1 cap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 other.length).toNat) ≤ MAX_MALLOC_REQ := (by rw [hbs_tn, hoth_tn, Nat.one_mul]; exact hnewMax)
      have hp_dr : reallocPhysCost (1 * rawVecGrowCapGen 1 cap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 other.length).toNat)) ≤ physAvail := (by rw [hbs_tn, hoth_tn, Nat.one_mul]; exact hcost.1)
      have hs_dr : reallocSlotsCost (1 * rawVecGrowCapGen 1 cap ((BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 other.length).toNat)) ≤ slotsAvail := (by rw [hbs_tn, hoth_tn, Nat.one_mul]; exact hcost.2); sep_rw [Entails.of_eq (show m.Block bufPtr cap = m.Block bufPtr (1 * cap) by rw [Nat.one_mul])]
      sep_rw [Entails.of_eq (show ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) = ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (1 * cap - bs.length) by rw [Nat.one_mul])]; have hdr := proto_do_reserve_grow_atom_ok m rb.x0 bufPtr 1 1 cap bs physAvail slotsAvail hpl hctx hrt hm
      sym_call hdr; rw [hbs_tn, hoth_tn, Nat.one_mul, Nat.one_mul]; sym_open_inv as ⟨newPtr, hnewNe, _, _, hnewBnd⟩
      have hsp : ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (nc - bs.length) = (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) other.length ∗ ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + other.length)) (nc - (bs.length + other.length))) := by
        have := ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 bs.length) (m := other.length) (n := nc - (bs.length + other.length)) (by omega)
        rwa [show other.length + (nc - (bs.length + other.length)) = nc - bs.length by omega, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      sep_rw [Entails.of_eq hsp]; sym_steps; have hdst_bnd : (newPtr + BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 other.length).toNat ≤ 2 ^ 64 := (by rw [hoth_tn, BitVec.toNat_add, hbs_tn, Nat.mod_eq_of_lt (by omega)]; omega)
      have hmc2 : rb.x1.toNat + (BitVec.ofNat 64 other.length).toNat ≤ 2 ^ 64 := (by rw [hoth_tn]; exact hotherBnd); have hmc0 : other.length = (BitVec.ofNat 64 other.length).toNat := hoth_tn.symm; sym_call hmemcpy; sym_steps; sym_stack_free; rw [hadd_len, List.length_append]; sym_ret
      simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, hgrow, hcap0, ↓reduceIte]; have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := rb.x0) (bufPtr := newPtr) (cap := nc) (bs := bs ++ other) ⟨hself24, by rw [List.length_append]; exact hncGe, hnc63, hnewNe, hnewBnd⟩
      simp only [hnc_ne0, ↓reduceIte, List.length_append] at hpack; have happ_pts := (ptsTo_append (addr := newPtr) (dq := .full) (bs1 := bs) (bs2 := other) (by omega)).symm; sep_rw [Entails.of_eq happ_pts]; sep_rw [hpack]; sep_frame
  · have hfit : bs.length + other.length ≤ cap := (by by_contra hgt; rw [decide_eq_true (hhi_iff.mpr (by omega))] at hbr_hi; cases hbr_hi); sym_branch hbr_oth0
    · have hoth0 : other.length = 0 := (by simp only [beq_iff_eq] at hbr_oth0; have ht := congrArg BitVec.toNat hbr_oth0; rwa [hoth_tn] at ht); have hoth_nil : other = [] := List.eq_nil_of_length_eq_zero hoth0; subst hoth_nil; sym_steps; sym_stack_free; sym_ret
      simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, Nat.add_zero, hbsCap, ↓reduceIte]; have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := rb.x0) (bufPtr := bufPtr) (cap := cap) (bs := bs) ⟨hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩
      by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte, sepConj_emp] at hpack ⊢ <;> (sep_rw [hpack]; sep_frame)
    · have hoth_pos : 1 ≤ other.length := (by by_contra h0; have hz : other.length = 0 := (by omega); simp [hz] at hbr_oth0); have hc_ne0 : cap ≠ 0 := (by omega); simp only [hc_ne0, ↓reduceIte]
      have hsp : ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) = (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) other.length ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + other.length)) (cap - (bs.length + other.length))) := by
        have := ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 bs.length) (m := other.length) (n := cap - (bs.length + other.length)) (by omega)
        rwa [show other.length + (cap - (bs.length + other.length)) = cap - bs.length by omega, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      sep_rw [Entails.of_eq hsp]; sym_steps; have hdst_bnd : (bufPtr + BitVec.ofNat 64 bs.length).toNat + (BitVec.ofNat 64 other.length).toNat ≤ 2 ^ 64 := (by rw [hoth_tn, BitVec.toNat_add, hbs_tn, Nat.mod_eq_of_lt (by omega)]; omega)
      have hmc2 : rb.x1.toNat + (BitVec.ofNat 64 other.length).toNat ≤ 2 ^ 64 := (by rw [hoth_tn]; exact hotherBnd); have hmc0 : other.length = (BitVec.ofNat 64 other.length).toNat := hoth_tn.symm; sym_call hmemcpy; sym_steps; sym_stack_free; rw [hadd_len, List.length_append]; sym_ret
      simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, hfit, ↓reduceIte]; have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := rb.x0) (bufPtr := bufPtr) (cap := cap) (bs := bs ++ other) ⟨hself24, by rw [List.length_append]; exact hfit, hcap63, hbufNe, hbufBnd⟩
      simp only [hc_ne0, ↓reduceIte, List.length_append] at hpack; have happ_pts := (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := other) (by omega)).symm; sep_rw [Entails.of_eq happ_pts]; sep_rw [hpack]; sep_frame
theorem vec_append_elements_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr vecAppendElementsAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx
    (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other physAvail slotsAvail (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) := by rw [hsym]; exact vec_append_elements_atom_ok m selfPtr otherPtr dq cap bs other physAvail slotsAvail hpl hctx hrt hm
/-! ## 5. `Vec<u8>::into_boxed_slice` & `Box<[u8]>::try_clone_from_ref_in` -/
@[expose] def BoxSliceRetOwn (block : BitVec 64 → Nat → SepProp) (retPtr retLen : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length < 2 ^ 63 ∧ retPtr ≠ 0#64 ∧ retPtr.toNat + bs.length ≤ 2 ^ 64 ∧ retLen = BitVec.ofNat 64 bs.length⌝ ∗
  (if bs.length = 0 then emp else ptsTo retPtr .full bs ∗ block retPtr bs.length)
theorem rustBoxSliceOwn_of_ret {block : BitVec 64 → Nat → SepProp} {hdrPtr retPtr retLen : BitVec 64} {bs : List (BitVec 8)} (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) : (ptsToU64 hdrPtr .full retPtr ∗ ptsToU64 (hdrPtr + 8#64) .full retLen ∗ BoxSliceRetOwn block retPtr retLen bs) ⊢ RustBoxSliceOwn block hdrPtr .full bs := by
  dsimp only [BoxSliceRetOwn, RustBoxSliceOwn]
  rw [show (ptsToU64 hdrPtr .full retPtr ∗ ptsToU64 (hdrPtr + 8#64) .full retLen ∗ _) = (⌜bs.length < 2 ^ 63 ∧ retPtr ≠ 0#64 ∧ retPtr.toNat + bs.length ≤ 2 ^ 64 ∧ retLen = BitVec.ofNat 64 bs.length⌝ ∗ ptsToU64 hdrPtr .full retPtr ∗ ptsToU64 (hdrPtr + 8#64) .full retLen ∗ if bs.length = 0 then emp else ptsTo retPtr .full bs ∗ block retPtr bs.length) by sep_perm]
  refine pure_sepConj_elim_left fun ⟨hb63, hne, hbnd, hlen⟩ => ?_; subst hlen; refine Entails.trans ?_ (sepExists_intro _ retPtr); rw [pure_eq_true ⟨hhdr, hb63, hne, hbnd⟩]
  by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_frame
private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit p 24 := by
  have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := (by simp [leBytes64]); have h8 : (leBytes64 w2).length = 8 := (by simp [leBytes64]); have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2) (by rw [h16, h8]; decide)
  rw [h16] at happ; rw [← sepConj_assoc, ptsToU64_pair_eq]; dsimp only [ptsToU64]; rw [← happ]
  simpa [h16, h8] using ptsTo_uninit_of_full p ((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2)
private theorem reaches_reclaim_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 : BitVec 64) (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left Frame (uninit_of_vecHdr24 p w0 w1 w2)) (bupd_frame_r _ Frame))) hk
@[expose] def rdlReallocShrinkSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = 1#64 ∧
      rb.x3 = BitVec.ofNat 64 bs.length ∧ oldPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < oldCap⌝ ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full bs ∗ block rb'.x0 bs.length ∗ heap physAvail slotsAvail
theorem rdlReallocShrinkSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oc pa sa sn : Nat) : (rdlReallocShrinkSpec heap block oldPtr bs oc pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem rdlReallocShrinkSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oc pa sa sn : Nat) : (rdlReallocShrinkSpec heap block oldPtr bs oc pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[expose] def vecIntoBoxedSliceExactSpec (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec := { stackNeed := 32, pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ RustVecU8CapOwn block selfPtr .full bs.length bs, post := fun _ rb' => ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn block rb'.x0 rb'.x1 bs }
theorem vecIntoBoxedSliceExactSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) : (vecIntoBoxedSliceExactSpec block selfPtr bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vecIntoBoxedSliceExactSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) : (vecIntoBoxedSliceExactSpec block selfPtr bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vec_into_boxed_slice_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) :
    AbiCallOk onExit (pl.atomAddr vecIntoBoxedSliceAtom.id) ctx (vecIntoBoxedSliceExactSpec block selfPtr bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecIntoBoxedSliceAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [vecIntoBoxedSliceExactSpec, RustVecU8CapOwn]; refine reaches_pure_4th fun hx0 => ?_; subst hx0
  refine reaches_exists_4th_end fun bufPtr => reaches_pure_4th fun ⟨_hself24, _, hcap63, hbufNe, hbufBnd⟩ => ?_; sym_stack_alloc 32; sym_steps; sym_branch hbr_ls
  · sym_steps; sym_stack_free; refine reaches_reclaim_vecHdr24 rb.x0 (BitVec.ofNat 64 bs.length) bufPtr (BitVec.ofNat 64 bs.length) (by sep_frame; exact Entails.rfl) ?_; sym_ret; dsimp only [BoxSliceRetOwn]; rw [pure_eq_true ⟨hcap63, hbufNe, hbufBnd, rfl⟩]
    by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero] <;> sep_frame
  · exfalso; simp at hbr_ls
theorem vec_into_boxed_slice_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (hsym : pl.symAddr sym = pl.atomAddr vecIntoBoxedSliceAtom.id)
    (hctx : ctx ⊢ ProtocolAllocDropCtx pl) : AbiCallOk onExit (pl.symAddr sym) ctx (vecIntoBoxedSliceExactSpec block selfPtr bs) := by rw [hsym]; exact vec_into_boxed_slice_exact_atom_ok block selfPtr bs hctx
@[expose] def vecIntoBoxedSliceSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + subStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ RustVecU8Own block selfPtr .full bs ∗ heap physAvail slotsAvail
  post := fun _ rb' => ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn block rb'.x0 rb'.x1 bs ∗ heap physAvail slotsAvail
theorem vecIntoBoxedSliceSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa sn : Nat) : (vecIntoBoxedSliceSpec heap block selfPtr bs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vecIntoBoxedSliceSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa sn : Nat) : (vecIntoBoxedSliceSpec heap block selfPtr bs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vec_into_boxed_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail shrinkStackNeed : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : ∀ (bufPtr : BitVec 64) (cap : Nat), 0 < bs.length → bs.length < cap → AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocShrinkSpec m.Heap m.Block bufPtr bs cap physAvail slotsAvail shrinkStackNeed)) :
    AbiCallOk onExit (pl.atomAddr vecIntoBoxedSliceAtom.id) ctx (vecIntoBoxedSliceSpec m.Heap m.Block selfPtr bs physAvail slotsAvail (Nat.max m.freeStackNeed shrinkStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecIntoBoxedSliceAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_realloc := hpl.no_veneers vecIntoBoxedSliceAtom.id 0x2c; have hven_dealloc := hpl.no_veneers vecIntoBoxedSliceAtom.id 0x58
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [vecIntoBoxedSliceSpec, RustVecU8Own]; refine reaches_pure_4th fun hx0 => ?_; subst hx0
  refine reaches_exists_4th fun cap => reaches_exists_4th fun bufPtr =>
    reaches_pure_in_4th fun ⟨_hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩ => ?_
  have hc_tn : (BitVec.ofNat 64 cap).toNat = cap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hb_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hls_iff : (BitVec.ofNat 64 cap ≤ BitVec.ofNat 64 bs.length) ↔ cap ≤ bs.length := (by rw [BitVec.le_def, hc_tn, hb_tn]); sym_stack_alloc 32; sym_steps; sym_branch hbr_ls
  · have hc_eq : cap = bs.length := (by simp only [decide_eq_true_eq] at hbr_ls; have := hls_iff.mp hbr_ls; omega); subst hc_eq; sym_steps; sym_stack_free; refine reaches_reclaim_vecHdr24 rb.x0 (BitVec.ofNat 64 bs.length) bufPtr (BitVec.ofNat 64 bs.length) (by sep_frame; exact Entails.rfl) ?_
    sym_ret; dsimp only [BoxSliceRetOwn]; rw [pure_eq_true ⟨hcap63, hbufNe, hbufBnd, rfl⟩]
    by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero] <;> sep_frame
  · have hlt : bs.length < cap := (by by_contra hge; rw [decide_eq_true (hls_iff.mpr (by omega))] at hbr_ls; cases hbr_ls); have hc_ne0 : cap ≠ 0 := (by omega); simp only [hc_ne0, ↓reduceIte]; sym_steps; sym_branch hbr_len0
    · have hbs0 : bs.length = 0 := (by simp only [beq_iff_eq] at hbr_len0; have ht := congrArg BitVec.toNat hbr_len0; rwa [hb_tn] at ht); have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs0; subst hbs_nil; simp only [List.length_nil, ptsTo_nil, emp_sepConj, BitVec.add_zero, Nat.sub_zero]
      have hfree := rust_dealloc_block_in_runtime_ctx m bufPtr cap physAvail slotsAvail hpl.runtime hrt hm; sym_call hfree; sym_steps; sym_stack_free; refine reaches_reclaim_vecHdr24 rb.x0 (BitVec.ofNat 64 cap) bufPtr 0#64 (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (P' := ptsToUninit rb.x0 24 ∗ (StackBelow rb.sp (32 + m.freeStackNeed.max shrinkStackNeed) ∗ ctx ∗ regsOwn _ ∗ m.Heap physAvail slotsAvail)) (by have hm0 := m.Heap_mono (Nat.le_add_right physAvail (freePhysRefund cap)) (Nat.le_refl slotsAvail); sep_rw [hm0]; sep_frame) ?_
      sym_ret; dsimp only [BoxSliceRetOwn]; rw [pure_eq_true ⟨by decide, by decide, by decide, rfl⟩]; simp only [List.length_nil, ↓reduceIte]; sep_frame
    · have hbs_pos : 0 < bs.length := (by by_contra h0; have hz : bs.length = 0 := (by omega); simp [hz] at hbr_len0); have hbs_ne0 : bs.length ≠ 0 := (by omega); have hbs63 : bs.length < 2 ^ 63 := (by omega); sym_steps; have hcall := hshrink bufPtr cap hbs_pos hlt
      have hpure_sh : True ∧ True ∧ BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧ True ∧ bufPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < cap := ⟨trivial, trivial, rfl, trivial, hbufNe, hbs_pos, hlt⟩; sym_call hcall; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · apply Reaches.assert_pure (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat + bs.length ≤ 2 ^ 64) (by sep_frame); rintro ⟨hnewNe, hnewBnd⟩; sym_steps; sym_stack_free; refine reaches_reclaim_vecHdr24 rb.x0 (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 bs.length) (by sep_frame; exact Entails.rfl) ?_
        sym_ret; dsimp only [BoxSliceRetOwn]; rw [pure_eq_true ⟨hbs63, hnewNe, hnewBnd, rfl⟩]; simp only [hbs_ne0, ↓reduceIte]; sep_frame
theorem vec_into_boxed_slice_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail shrinkStackNeed : Nat) (hsym : pl.symAddr sym = pl.atomAddr vecIntoBoxedSliceAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : ∀ (bufPtr : BitVec 64) (cap : Nat), 0 < bs.length → bs.length < cap → AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
    (rdlReallocShrinkSpec m.Heap m.Block bufPtr bs cap physAvail slotsAvail shrinkStackNeed)) : AbiCallOk onExit (pl.symAddr sym) ctx (vecIntoBoxedSliceSpec m.Heap m.Block selfPtr bs physAvail slotsAvail (Nat.max m.freeStackNeed shrinkStackNeed)) := by rw [hsym]; exact vec_into_boxed_slice_atom_ok m selfPtr bs physAvail slotsAvail shrinkStackNeed hpl hctx hrt hm hshrink
theorem vec_into_boxed_slice_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr vecIntoBoxedSliceAtom.id) ctx (vecIntoBoxedSliceSpec m.Heap m.Block selfPtr [] physAvail slotsAvail m.freeStackNeed) := by simpa [Nat.max_zero] using vec_into_boxed_slice_atom_ok m selfPtr [] physAvail slotsAvail 0 hpl hctx hrt hm (fun _ _ h => by simp at h)
@[expose] def boxSliceTryCloneSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ MAX_MALLOC_REQ ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      (if bs.length = 0 then True else mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail)⌝ ∗
    ptsTo slicePtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    BoxSliceRetOwn block rb'.x0 rb'.x1 bs ∗ ptsTo slicePtr dq bs ∗
    heap (if bs.length = 0 then physAvail else physAvail - mallocPhysCost bs.length)
      (if bs.length = 0 then slotsAvail else slotsAvail - mallocSlotsCost bs.length)
theorem boxSliceTryCloneSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) : (boxSliceTryCloneSpec heap block slicePtr dq bs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem boxSliceTryCloneSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) : (boxSliceTryCloneSpec heap block slicePtr dq bs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem box_slice_try_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded boxSliceTryCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr boxSliceTryCloneAtom.id) ctx (boxSliceTryCloneSpec m.Heap m.Block slicePtr dq bs physAvail slotsAvail m.mallocStackNeed) := by
  have hven_shim := hpl.no_veneers boxSliceTryCloneAtom.id 0x1c; have hven_alloc := hpl.no_veneers boxSliceTryCloneAtom.id 0x28; have hven_mc := hpl.no_veneers boxSliceTryCloneAtom.id 0x3c; have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm; have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq bs hpl.runtime.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [boxSliceTryCloneSpec]; refine reaches_pure_4th fun ⟨hx0, hx1, hnMax, hslBnd, hcost⟩ => ?_; subst hx0; have hn63 : bs.length < 2 ^ 63 := (by have := max_malloc_req_lt_pow63; omega)
  have hn_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); sym_stack_alloc 48; sym_steps; rw [hx1]; sym_branch hbr_len0
  · have hn0 : bs.length = 0 := (by simp only [beq_iff_eq] at hbr_len0; have ht := congrArg BitVec.toNat hbr_len0; rwa [hn_tn] at ht); have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hn0; subst hbs_nil; simp only [List.length_nil] at hx1 ⊢; sym_steps; sym_stack_free; sym_ret
    dsimp only [BoxSliceRetOwn]; rw [pure_eq_true ⟨by decide, by decide, by decide, rfl⟩]; simp only [List.length_nil, ↓reduceIte]; sep_frame
  · have hn_pos : 1 ≤ bs.length := (by by_contra h0; have hz : bs.length = 0 := (by omega); simp [hz] at hbr_len0); have hn_ne0 : bs.length ≠ 0 := (by omega); simp only [hn_ne0, ↓reduceIte] at hcost ⊢; sym_steps; sym_call hshim; sym_steps
    have hpure_alloc : 1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧ (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧ mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧ mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
      rw [hn_tn]; exact ⟨hn_pos, hnMax, by decide, hn_pos, hcost.1, hcost.2⟩
    sym_call halloc; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · sym_steps; rw [hn_tn]; apply Reaches.assert_pure (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧ rb_ret.x0.toNat + bs.length ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + bs.length ≤ 2 ^ 64) (by sep_frame); rintro ⟨hnewNe, _, _, hnewBnd⟩
      have hpure_mc : bs.length = (BitVec.ofNat 64 bs.length).toNat ∧ rb_ret.x0.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧ rb.x0.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := (by rw [hn_tn]; exact ⟨rfl, hnewBnd, hslBnd⟩); sym_call hmemcpy; sym_steps; sym_stack_free; sym_ret
      dsimp only [BoxSliceRetOwn]; rw [pure_eq_true ⟨hn63, hnewNe, hnewBnd, rfl⟩]; simp only [hn_ne0, ↓reduceIte]; sep_frame
theorem box_slice_try_clone_ratchet_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr boxSliceTryCloneAtom.id) ctx (boxSliceTryCloneSpec m.Heap m.Block slicePtr dq bs physAvail slotsAvail m.mallocStackNeed) :=
  box_slice_try_clone_atom_ok m slicePtr dq bs physAvail slotsAvail hpl
    (Entails.trans hctx (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)) hrt hm
theorem box_slice_try_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr boxSliceTryCloneAtom.id)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded boxSliceTryCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (boxSliceTryCloneSpec m.Heap m.Block slicePtr dq bs physAvail slotsAvail m.mallocStackNeed) := by rw [hsym]; exact box_slice_try_clone_atom_ok m slicePtr dq bs physAvail slotsAvail hpl hcode hrt hm
/-! ## 6. `<Vec<Vec<u8>> as Clone>::clone` (`vecVecU8CloneAtom`) -/
@[expose] def vecSliceClonePhysCost : List (List (BitVec 8)) → Nat
  | [] => 0
  | v :: vs => (if v.length = 0 then 0 else mallocPhysCost v.length) + vecSliceClonePhysCost vs
@[expose] def vecSliceCloneSlotsCost : List (List (BitVec 8)) → Nat
  | [] => 0
  | v :: vs => (if v.length = 0 then 0 else mallocSlotsCost v.length) + vecSliceCloneSlotsCost vs
@[expose] def vecVecU8ClonePhysCost (vecs : List (List (BitVec 8))) : Nat :=
  if vecs.length = 0 then 0 else mallocPhysCost (24 * vecs.length) + vecSliceClonePhysCost vecs
@[expose] def vecVecU8CloneSlotsCost (vecs : List (List (BitVec 8))) : Nat :=
  if vecs.length = 0 then 0 else mallocSlotsCost (24 * vecs.length) + vecSliceCloneSlotsCost vecs
@[expose] def vecVecU8CloneEmptySpec (outPtr srcBufPtr : BitVec 64) : AbiSpec := { stackNeed := 96, pre := fun rb => ⌜rb.x0 = outPtr ∧ rb.x1 = srcBufPtr ∧ rb.x2 = 0#64 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 24, post := fun _ _ => ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full 8#64 ∗ ptsToU64 (outPtr + 16#64) .full 0#64 }
theorem vecVecU8CloneEmptySpec_frameX16 (outPtr srcBufPtr : BitVec 64) : (vecVecU8CloneEmptySpec outPtr srcBufPtr).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vecVecU8CloneEmptySpec_frameX30 (outPtr srcBufPtr : BitVec 64) : (vecVecU8CloneEmptySpec outPtr srcBufPtr).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vec_vec_u8_clone_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (outPtr srcBufPtr : BitVec 64) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) : AbiCallOk onExit (pl.atomAddr vecVecU8CloneAtom.id) ctx (vecVecU8CloneEmptySpec outPtr srcBufPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecVecU8CloneAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [vecVecU8CloneEmptySpec]; refine reaches_pure_4th fun ⟨hx0, hx1, hx2, _hout24⟩ => ?_
  subst hx0 hx1; sym_stack_alloc 96; sym_steps; rw [hx2]; sym_branch hbr0; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
theorem vec_vec_u8_clone_empty_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (outPtr srcBufPtr : BitVec 64) (hsym : pl.symAddr sym = pl.atomAddr vecVecU8CloneAtom.id) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (vecVecU8CloneEmptySpec outPtr srcBufPtr) := by rw [hsym]; exact vec_vec_u8_clone_empty_atom_ok outPtr srcBufPtr hctx
@[expose] def vecVecU8CloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = srcBufPtr ∧ rb.x2 = BitVec.ofNat 64 vecs.length ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧ 24 * vecs.length ≤ MAX_MALLOC_REQ ∧
      (∀ v ∈ vecs, v.length ≤ MAX_MALLOC_REQ) ∧
      vecVecU8ClonePhysCost vecs ≤ physAvail ∧ vecVecU8CloneSlotsCost vecs ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ RustVecU8SliceOwn srcBlock srcBufPtr dq vecs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecVecU8Own dstBlock outPtr .full vecs ∗ RustVecU8SliceOwn srcBlock srcBufPtr dq vecs ∗
    heap (physAvail - vecVecU8ClonePhysCost vecs) (slotsAvail - vecVecU8CloneSlotsCost vecs)
theorem vecVecU8CloneSpec_frameX16 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (pa sa sn : Nat) : (vecVecU8CloneSpec heap dstBlock srcBlock outPtr srcBufPtr dq vecs pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem vecVecU8CloneSpec_frameX30 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (pa sa sn : Nat) : (vecVecU8CloneSpec heap dstBlock srcBlock outPtr srcBufPtr dq vecs pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private def SimdCsEq (r0 r : MachineRegs) : Prop :=
  r.simd.v8.truncate 64 = r0.simd.v8.truncate 64 ∧ r.simd.v9.truncate 64 = r0.simd.v9.truncate 64 ∧
    r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧ r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧
    r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧ r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧
    r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧ r.simd.v15.truncate 64 = r0.simd.v15.truncate 64
private theorem simdCsEq_refl (r : MachineRegs) : SimdCsEq r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem simdCsEq_upd {r0 r1 r2 : MachineRegs} (h1 : SimdCsEq r0 r1) (hs : r1.simd = r2.simd) : SimdCsEq r0 r2 := by dsimp only [SimdCsEq] at h1 ⊢; rwa [← hs]
private theorem simdCsEq_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2) (hs : r1.simd = r1'.simd := by rfl) : SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 ⊢; rw [hs] at h1; obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨d8.trans e8, d9.trans e9, d10.trans e10, d11.trans e11, d12.trans e12, d13.trans e13, d14.trans e14, d15.trans e15⟩
private theorem pack_rustVecU8Own {block : BitVec 64 → Nat → SepProp} {ptr bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) : (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗
    ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))) ⊢ RustVecU8Own block ptr dq bs := by
  rw [rustVecU8Own_eq_exists_cap]; refine Entails.trans ?_ (sepExists_intro (fun c => RustVecU8CapOwn block ptr dq c bs) cap); dsimp only [RustVecU8CapOwn]; refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_true hp]; sep_frame
private theorem ubfm_mul24 (n : Nat) (hn : 24 * n < 2 ^ 64) : (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 else ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 61 - 1)) <<< 3) = BitVec.ofNat 64 (24 * n) := by
  change ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n); apply BitVec.eq_of_toNat_eq; have hn_tn : (BitVec.ofNat 64 n).toNat = n := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hl1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := (by rw [BitVec.toNat_shiftLeft, hn_tn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega); have h3 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := (by rw [BitVec.toNat_add, hn_tn, hl1, Nat.mod_eq_of_lt (by omega)]; omega)
  rw [BitVec.toNat_shiftLeft, h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
private theorem clone_vec_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded vecVecU8CloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (spFrame : BitVec 64) (rb0 : MachineRegs) (x19Val x20Val x23Val : BitVec 64) (hsp_al : spFrame.toNat % 16 = 0) : ∀ (rem : List (List (BitVec 8))) (srcElemPtr outElemPtr : BitVec 64) (pa sa : Nat) (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
    24 * rem.length ≤ MAX_MALLOC_REQ → outElemPtr.toNat + 24 * rem.length ≤ 2 ^ 64 → (∀ u ∈ rem, u.length ≤ MAX_MALLOC_REQ) → vecSliceClonePhysCost rem ≤ pa → vecSliceCloneSlotsCost rem ≤ sa → rb.sp = spFrame → rb.x19 = x19Val → rb.x20 = x20Val → rb.x23 = x23Val →
    rb.x22 = srcElemPtr → rb.x27 = outElemPtr + 16#64 → rb.x28 = BitVec.ofNat 64 rem.length → rb.x21 = BitVec.ofNat 64 (24 * rem.length) → SimdCsEq rb0 rb → (∀ rb' : MachineRegs, rb'.sp = spFrame → rb'.x19 = x19Val → rb'.x20 = x20Val → rb'.x23 = x23Val → SimdCsEq rb0 rb' →
    Reaches onExit (pl.atomAddr vecVecU8CloneAtom.id + 0xc8#64) (ctx ∗ regsOwn rb' ∗ StackBelow spFrame m.mallocStackNeed ∗ RustVecU8SliceOwn m.Block outElemPtr .full rem ∗ RustVecU8SliceOwn srcBlock srcElemPtr dq rem ∗ m.Heap (pa - vecSliceClonePhysCost rem) (sa - vecSliceCloneSlotsCost rem) ∗ Frame) finalPost) →
    Reaches onExit (pl.atomAddr vecVecU8CloneAtom.id + 0x74#64) (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit outElemPtr (24 * rem.length) ∗ RustVecU8SliceOwn srcBlock srcElemPtr dq rem ∗ m.Heap pa sa ∗ Frame) finalPost
  | [], srcElemPtr, outElemPtr, pa, sa, rb, Frame, finalPost, _, _, _, _, _, hsp, hx19, hx20, hx23, _, _, _, hx21, hsimd, hcont => by
    simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, Nat.sub_zero] at hx21 hcont ⊢; have hrb21 : rb = { rb with x21 := 0#64 } := (by cases rb; subst hx21; rfl)
    rw [hrb21]; sym_branch hbr0; rw [← hrb21]; exact Reaches.mono_pre (by sep_frame) (hcont rb hsp hx19 hx20 hx23 hsimd)
  | v :: vs, srcElemPtr, outElemPtr, pa, sa, rb, Frame, finalPost, h24Max, houtBnd, hallMax, hpa, hsa,
      hsp, hx19, hx20, hx23, hx22, hx27, hx28, hx21, hsimd, hcont => by
    have hven_shim := hpl.no_veneers vecVecU8CloneAtom.id 0x84; have hven_alloc := hpl.no_veneers vecVecU8CloneAtom.id 0x90; have hven_mc := hpl.no_veneers vecVecU8CloneAtom.id 0xa4; have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
    have halloc := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm; have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq v) := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq v hpl.runtime.sym_memcpy); have hlt63 := max_malloc_req_lt_pow63
    have hvMax : v.length ≤ MAX_MALLOC_REQ := hallMax v (List.mem_cons_self ..); have hv63 : v.length < 2 ^ 63 := (by omega); have hv_tn : (BitVec.ofNat 64 v.length).toNat = v.length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have h24_lt63 : 24 * (v :: vs).length < 2 ^ 63 := (by omega)
    have hn_lt63 : (v :: vs).length < 2 ^ 63 := (by simp only [List.length_cons] at h24_lt63 ⊢; omega); have hn_tn : (BitVec.ofNat 64 (v :: vs).length).toNat = (v :: vs).length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have h24_tn : (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat = 24 * (v :: vs).length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have h24_ne0 : BitVec.ofNat 64 (24 * (v :: vs).length) ≠ 0#64 := (by intro h; have ht := congrArg BitVec.toNat h; rw [h24_tn] at ht; simp at ht)
    have hcarve24 : ptsToUninit outElemPtr (24 * (v :: vs).length) = (ptsToUninit outElemPtr 24 ∗ ptsToUninit (outElemPtr + 24#64) (24 * vs.length)) := by
      have := ptsToUninit_add (addr := outElemPtr) (m := 24) (n := 24 * vs.length) (by simp only [List.length_cons] at houtBnd; omega)
      simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using this
    have hsub1 : BitVec.ofNat 64 (vs.length + 1) - 1#64 = BitVec.ofNat 64 vs.length := by
      apply BitVec.eq_of_toNat_eq; have h1 : (BitVec.ofNat 64 (vs.length + 1)).toNat = vs.length + 1 := hn_tn; have hle : 1#64 ≤ BitVec.ofNat 64 (vs.length + 1) := (by rw [BitVec.le_def, h1]; change 1 ≤ vs.length + 1; omega)
      rw [BitVec.toNat_sub_of_le hle, h1]; symm; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hn_lt63; omega)]; simp
    have hsub24 : BitVec.ofNat 64 (24 * (vs.length + 1)) - 24#64 = BitVec.ofNat 64 (24 * vs.length) := by
      apply BitVec.eq_of_toNat_eq; have h1 : (BitVec.ofNat 64 (24 * (vs.length + 1))).toNat = 24 * (vs.length + 1) := h24_tn; have hle : 24#64 ≤ BitVec.ofNat 64 (24 * (vs.length + 1)) := (by rw [BitVec.le_def, h1, show (24#64 : BitVec 64).toNat = 24 from rfl]; omega)
      rw [BitVec.toNat_sub_of_le hle, h1, show (24#64 : BitVec 64).toNat = 24 from rfl]; symm; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at h24_lt63; omega)]; omega
    have hx27_sub16 : outElemPtr + 16#64 - 16#64 = outElemPtr := (by bv_omega); have hx27_next : outElemPtr + BitVec.ofNat 64 (16 + 24) = (outElemPtr + 24#64) + 16#64 := (by bv_omega); have hx27_next' : outElemPtr + 16#64 + 24#64 = (outElemPtr + 24#64) + 16#64 := (by bv_omega)
    have hout24 : outElemPtr.toNat + 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at houtBnd; omega
    have houtBnd' : (outElemPtr + 24#64).toNat + 24 * vs.length ≤ 2 ^ 64 := by
      by_cases hvs0 : vs = []
      · subst hvs0; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (outElemPtr + 24#64).isLt
      · have hpos : 1 ≤ vs.length := List.length_pos_iff_ne_nil.mpr hvs0; rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]; simp only [List.length_cons] at houtBnd; omega
    dsimp only [RustVecU8SliceOwn]; sep_rw [Entails.of_eq hcarve24]
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow spFrame m.mallocStackNeed ∗ RustVecU8Own srcBlock srcElemPtr dq v ∗ ptsToUninit outElemPtr 24 ∗ ptsToUninit (outElemPtr + 24#64) (24 * vs.length) ∗ RustVecU8SliceOwn srcBlock (srcElemPtr + 24#64) dq vs ∗ m.Heap pa sa ∗ Frame) (by sep_frame) ?_
    dsimp only [RustVecU8Own]; refine reaches_exists_4th fun vCap => reaches_exists_4th fun vBuf => reaches_pure_in_4th fun ⟨hsrc24, hvLeCap, hvCap63, hvBufNe, hvBufBnd⟩ => ?_
    have hpackSrc := pack_rustVecU8Own (block := srcBlock) (ptr := srcElemPtr) (bufPtr := vBuf) (dq := dq) (cap := vCap) (bs := v) ⟨hsrc24, hvLeCap, hvCap63, hvBufNe, hvBufBnd⟩; have hsp_cur : rb.sp.toNat % 16 = 0 := (by rw [hsp]; exact hsp_al)
    have hrb_loop : rb = { rb with sp := spFrame, x19 := x19Val, x20 := x20Val, x21 := BitVec.ofNat 64 (24 * (v :: vs).length), x22 := srcElemPtr, x23 := x23Val, x27 := outElemPtr + 16#64, x28 := BitVec.ofNat 64 (v :: vs).length } := (by cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx27 hx28; rfl)
    rw [hrb_loop]; sym_branch hbr21
    · exfalso; simp only [beq_iff_eq] at hbr21; exact h24_ne0 hbr21
    · sym_step; sym_branch hbr_v0
      · have hv0 : v.length = 0 := (by simp only [beq_iff_eq] at hbr_v0; have ht := congrArg BitVec.toNat hbr_v0; rwa [hv_tn] at ht); have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hv0; subst hv_nil; sym_steps to 0x70; rw [hx27_next]
        (try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl])
        rw [hsub1, hsub24, ← ptsToU64_pair_eq]; have hpackOut := pack_rustVecU8Own (block := m.Block) (ptr := outElemPtr) (bufPtr := 1#64) (dq := .full) (cap := 0) (bs := []) ⟨hout24, Nat.zero_le 0, by decide, by decide, by decide⟩; simp only [↓reduceIte, List.length_nil, sepConj_emp] at hpackOut; sym_branch hbr_end
        · have hvs0 : vs.length = 0 := by
            simp only [beq_iff_eq] at hbr_end; have ht := congrArg BitVec.toNat hbr_end
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hn_lt63; omega)] at ht
          have hvs_nil : vs = [] := List.eq_nil_of_length_eq_zero hvs0; subst hvs_nil; sym_bind_regs rbCur; refine Reaches.mono_pre ?_ (hcont rbCur rfl rfl rfl rfl (simdCsEq_upd hsimd rfl))
          simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, ↓reduceIte, Nat.add_zero]; sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_frame
        · refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit (outElemPtr + 24#64) (24 * vs.length) ∗ RustVecU8SliceOwn srcBlock (srcElemPtr + 24#64) dq vs ∗ m.Heap pa sa ∗ (RustVecU8Own m.Block outElemPtr .full [] ∗ RustVecU8Own srcBlock srcElemPtr dq [] ∗ Frame)) (by sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_frame) ?_
          exact clone_vec_loop m srcBlock dq hpl hcode hrt hm spFrame rb0 x19Val x20Val x23Val hsp_al vs (srcElemPtr + 24#64) (outElemPtr + 24#64) pa sa _ _ finalPost (by simp only [List.length_cons] at h24Max; omega) houtBnd' (fun u hu => hallMax u (List.mem_cons_of_mem _ hu)) (by simpa [vecSliceClonePhysCost] using hpa) (by simpa [vecSliceCloneSlotsCost] using hsa)
            rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl)
            (fun rb' h1 h2 h3 h4 h5 => Reaches.mono_pre
              (by simp only [RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, List.length_nil, ↓reduceIte, Nat.zero_add]; sep_frame)
              (hcont rb' h1 h2 h3 h4 h5))
      · have hv_pos : 1 ≤ v.length := (by by_contra h0; have hz : v.length = 0 := (by omega); simp [hz] at hbr_v0); have hv_ne0 : v.length ≠ 0 := (by omega); have hvCap_ne0 : vCap ≠ 0 := (by omega); simp only [hvCap_ne0, ↓reduceIte] at hpackSrc ⊢
        simp only [vecSliceClonePhysCost, vecSliceCloneSlotsCost, hv_ne0, ↓reduceIte] at hpa hsa ⊢; sym_steps; sym_call hshim; have hsimd1 := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›; sym_steps
        have hpure_alloc : 1 ≤ (BitVec.ofNat 64 v.length).toNat ∧ (BitVec.ofNat 64 v.length).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 v.length).toNat ∧ mallocPhysCost (BitVec.ofNat 64 v.length).toNat ≤ pa ∧ mallocSlotsCost (BitVec.ofNat 64 v.length).toNat ≤ sa := by
          rw [hv_tn]; exact ⟨hv_pos, hvMax, by decide, hv_pos, by omega, by omega⟩
        sym_call halloc; have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · sym_steps; rw [hv_tn]; let newBuf := rb_ret.x0; apply Reaches.assert_pure (φ := newBuf ≠ 0#64 ∧ newBuf.toNat % 16 = 0 ∧ newBuf.toNat + v.length ≤ USER_VA_LIMIT ∧ newBuf.toNat + v.length ≤ 2 ^ 64) (by sep_frame); rintro ⟨hnewNe, _, _, hnewBnd⟩
          have hpure_mc : v.length = (BitVec.ofNat 64 v.length).toNat ∧ newBuf.toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 ∧ vBuf.toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 := (by rw [hv_tn]; exact ⟨rfl, hnewBnd, by omega⟩); sym_call hmemcpy; have hsimd3 := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›
          sym_steps to 0xbc; rw [hx27_next]; rw [hsub1, hsub24, ← ptsToU64_pair_eq]; have hpackOut := pack_rustVecU8Own (block := m.Block) (ptr := outElemPtr) (bufPtr := newBuf) (dq := .full) (cap := v.length) (bs := v) ⟨hout24, Nat.le_refl _, hv63, hnewNe, hnewBnd⟩
          simp only [hv_ne0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hpackOut; sym_branch hbr_more
          · refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit (outElemPtr + 24#64) (24 * vs.length) ∗ RustVecU8SliceOwn srcBlock (srcElemPtr + 24#64) dq vs ∗ m.Heap (pa - mallocPhysCost v.length) (sa - mallocSlotsCost v.length) ∗ (RustVecU8Own m.Block outElemPtr .full v ∗ RustVecU8Own srcBlock srcElemPtr dq v ∗ Frame))
              (by sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_frame) ?_
            exact clone_vec_loop m srcBlock dq hpl hcode hrt hm spFrame rb0 x19Val x20Val x23Val hsp_al vs (srcElemPtr + 24#64) (outElemPtr + 24#64) (pa - mallocPhysCost v.length) (sa - mallocSlotsCost v.length) _ _ finalPost (by simp only [List.length_cons] at h24Max; omega) houtBnd' (fun u hu => hallMax u (List.mem_cons_of_mem _ hu)) (by omega) (by omega)
              rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd3 rfl)
              (fun rb' h1 h2 h3 h4 h5 => Reaches.mono_pre
                (by simp only [RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, hv_ne0, ↓reduceIte, Nat.sub_sub]; sep_frame)
                (hcont rb' h1 h2 h3 h4 h5))
          · have hvs0 : vs.length = 0 := by
              simp only [bne_eq_false_iff_eq] at hbr_more; have ht := congrArg BitVec.toNat hbr_more
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hn_lt63; omega)] at ht
            have hvs_nil : vs = [] := List.eq_nil_of_length_eq_zero hvs0; subst hvs_nil; sym_step; sym_bind_regs rbEnd; refine Reaches.mono_pre ?_ (hcont rbEnd rfl rfl rfl rfl (simdCsEq_upd hsimd3 rfl))
            simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, hv_ne0, ↓reduceIte, Nat.add_zero]; sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_frame
theorem vec_vec_u8_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr vecVecU8CloneAtom.id) ctx (vecVecU8CloneSpec m.Heap m.Block srcBlock outPtr srcBufPtr dq vecs physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecVecU8CloneAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_shim := hpl.no_veneers vecVecU8CloneAtom.id 0x34; have hven_alloc := hpl.no_veneers vecVecU8CloneAtom.id 0x40; have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm; apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [vecVecU8CloneSpec]; refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hout24, h24Max, hallMax, hpa, hsa⟩ => ?_
  subst hx0 hx1; cases vecs with
  | nil =>
    simp only [List.length_nil] at hx2 ⊢; sym_stack_alloc 96; sym_steps; rw [hx2]; sym_branch hbr0; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    have hpack : (ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 8#64 ∗ ptsToU64 (rb0.x0 + 16#64) .full 0#64) ⊢ RustVecVecU8Own m.Block rb0.x0 .full [] := by
      dsimp only [RustVecVecU8Own]
      refine Entails.trans ?_ (sepExists_intro (fun cap => ∃ₛ bufPtr : BitVec 64, ⌜rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧ [].length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 [].length) ∗
        if cap = 0 then emp else RustVecU8SliceOwn m.Block bufPtr .full [] ∗
          (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * [].length)) (24 * (cap - [].length)) ∗ m.Block bufPtr (24 * cap) else emp)) 0)
      refine Entails.trans ?_ (sepExists_intro _ (8#64 : BitVec 64)); rw [pure_eq_true ⟨hout24, Nat.zero_le 0, by decide, by decide, by decide, by decide, by decide⟩]; simp only [↓reduceIte, sepConj_emp]; sep_frame
    sep_rw [hpack]; sep_frame
  | cons v vs =>
    have hlt63 := max_malloc_req_lt_pow63; have hn_ne0 : (v :: vs).length ≠ 0 := (by simp); have h24_lt63 : 24 * (v :: vs).length < 2 ^ 63 := (by omega); have hn_lt63 : (v :: vs).length < 2 ^ 63 := (by simp only [List.length_cons] at h24_lt63 ⊢; omega)
    have hn_bv_ne0 : BitVec.ofNat 64 (v :: vs).length ≠ 0#64 := (by intro h; have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hn_ne0 ht)
    have h24_tn : (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat = 24 * (v :: vs).length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); simp only [vecVecU8ClonePhysCost, vecVecU8CloneSlotsCost, hn_ne0, ↓reduceIte] at hpa hsa ⊢; sym_stack_alloc 96; sym_steps; rw [hx2]; sym_branch hbr0
    · exfalso; simp only [beq_iff_eq] at hbr0; exact hn_bv_ne0 hbr0
    · sym_steps; sym_call hshim; have hsimd1 := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›; sym_steps; rw [ubfm_mul24 (vs.length + 1) (by simp only [List.length_cons] at h24_lt63; omega)]
      have hpure_alloc : 1 ≤ (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat ∧ (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat ∧ mallocPhysCost (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat ≤ physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat ≤ slotsAvail := by
        rw [h24_tn]; exact ⟨by simp [Nat.mul_add], h24Max, by decide, by simp [Nat.mul_add], by omega, by omega⟩
      sym_call halloc; have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · have h24_tn' : (BitVec.ofNat 64 (24 * (vs.length + 1))).toNat = 24 * (v :: vs).length := h24_tn; rw [h24_tn']; apply Reaches.assert_pure (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧ rb_ret.x0.toNat + 24 * (v :: vs).length ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + 24 * (v :: vs).length ≤ 2 ^ 64) (by sep_frame)
        rintro ⟨houtBufNe, houtBufAl16, _, houtBufBnd⟩; sym_steps to 0x74; have hsp_al : (rb0.sp - 96#64).toNat % 16 = 0 := (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb0.sp.toNat - 96) % 16 = 0; omega)
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow (rb0.sp - 96#64) m.mallocStackNeed ∗ ptsToUninit rb_ret.x0 (24 * (v :: vs).length) ∗ RustVecU8SliceOwn srcBlock rb0.x1 dq (v :: vs) ∗ m.Heap (physAvail - mallocPhysCost (24 * (v :: vs).length)) (slotsAvail - mallocSlotsCost (24 * (v :: vs).length)) ∗ (ptsToUninit rb0.x0 24 ∗ m.Block rb_ret.x0 (24 * (v :: vs).length) ∗
              ptsTo (rb0.sp - 96#64) .full _ ∗ ptsTo ((rb0.sp - 96#64) + 16#64) .full _ ∗ ptsTo ((rb0.sp - 96#64) + 32#64) .full _ ∗
              ptsTo ((rb0.sp - 96#64) + 48#64) .full _ ∗ ptsTo ((rb0.sp - 96#64) + 64#64) .full _ ∗ ptsTo ((rb0.sp - 96#64) + 80#64) .full _))
          (by sep_frame) ?_
        exact clone_vec_loop m srcBlock dq hpl hcode hrt hm (rb0.sp - 96#64) rb0 (BitVec.ofNat 64 (v :: vs).length) rb0.x0 rb_ret.x0 hsp_al (v :: vs) rb0.x1 rb_ret.x0 (physAvail - mallocPhysCost (24 * (v :: vs).length)) (slotsAvail - mallocSlotsCost (24 * (v :: vs).length)) _ _ _ h24Max houtBufBnd hallMax (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl)
          (fun rb' hsp' hx19' hx20' hx23' hsimd' => by
            have hrb' : rb' = { rb' with sp := rb0.sp - 96#64, x19 := BitVec.ofNat 64 (v :: vs).length, x20 := rb0.x0, x23 := rb_ret.x0 } := (by cases rb'; subst hsp' hx19' hx20' hx23'; rfl); rw [hrb', Nat.sub_sub, Nat.sub_sub]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]
            obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd'; sym_ret
            have hpack : (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 (v :: vs).length) ∗ ptsToU64 (rb0.x0 + 8#64) .full rb_ret.x0 ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 (v :: vs).length) ∗ RustVecU8SliceOwn m.Block rb_ret.x0 .full (v :: vs) ∗ m.Block rb_ret.x0 (24 * (v :: vs).length)) ⊢ RustVecVecU8Own m.Block rb0.x0 .full (v :: vs) := by
              dsimp only [RustVecVecU8Own]
              refine Entails.trans ?_ (sepExists_intro (fun cap => ∃ₛ bufPtr : BitVec 64, ⌜rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧ (v :: vs).length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 (v :: vs).length) ∗
                if cap = 0 then emp else RustVecU8SliceOwn m.Block bufPtr .full (v :: vs) ∗
                  (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (cap - (v :: vs).length)) ∗ m.Block bufPtr (24 * cap) else emp)) (v :: vs).length)
              refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0); rw [pure_eq_true ⟨hout24, Nat.le_refl _, hn_lt63, h24_lt63, houtBufNe, by omega, houtBufBnd⟩]; simp only [hn_ne0, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero]; sep_frame
            sep_rw [hpack]; sep_frame)
theorem vec_vec_u8_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr vecVecU8CloneAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx
    (vecVecU8CloneSpec m.Heap m.Block srcBlock outPtr srcBufPtr dq vecs physAvail slotsAvail m.mallocStackNeed) := by rw [hsym]; exact vec_vec_u8_clone_atom_ok m srcBlock outPtr srcBufPtr dq vecs physAvail slotsAvail hpl hctx hrt hm
end LibsignalBinary.Proofs.Protocol.AllocGrow
