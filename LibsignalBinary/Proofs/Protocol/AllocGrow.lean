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
import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5GrowOneChainDecomp
import GeneratedLean.VDec.ProtoV5WireMsg6aDecomp
import GeneratedLean.VDec.ProtoV5AllocGrow1Decomp
import GeneratedLean.VDec.ProtoV5AllocGrow2Decomp
import GeneratedLean.VDec.ProtoV5AllocGrow3Decomp
import GeneratedLean.VDec.ProtoV5AllocGrow4Decomp
/-! # `libsignal-protocol` Allocation, Slice, & Clone Contracts (`Protocol.AllocGrow`) — Reusable `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` lemmas -/
set_option autoImplicit false

public section
namespace LibsignalBinary.Proofs.Protocol.AllocGrow
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_left_comm emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_r false_elim)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite)
open AtomSep.ABI.V2 (FnSpecAt atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val CallConv CallConvTable V4Fn V4CallSpec wpBlockTerm wpFnTerm SymId CallConvId AllocaId)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_atomVeneersLoaded atomLiveVeneersLoaded_of_relocs aapcs64CallConv arm64V4Arch FrameChunksAbLayout callConvToCallSig?)
open ProofLib.Core.V5 (MidProg progArch wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtCallee Arm64ExtSound Arm64ProgLinked abiCallOk_of_midFn_ext abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add matchGprList allocaRes_extract_bounds aapcs64GprVals midAllocaRes_arm64_eq)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec finishGrowFreshSpec finishGrowReallocSpec doReserveFreshSpec doReserveGrowSpec finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok do_reserve_fresh_atom_ok do_reserve_grow_atom_ok rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_pos)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolPqxdhCanonCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own)
open LibsignalBinary.Generated.Protocol (rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsaH01afIOROt_18libsignal_protocolAtom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtom rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtom rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQAtom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtom rNvMs1_NtCshlmZ2E5RoO1_5alloc5boxedINtB5_3BoxShE21try_clone_from_ref_inCsaH01afIOROt_18libsignal_protocolAtom rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom)
open GeneratedLean.VDec.ProtoV5GrowOneChainDecomp (protoGrowOneChain_ccTable protoGrowOneChain_hints protoGrowOneChain_l2 protoGrowOneChain_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.ProtoV5WireMsg6aDecomp (protoWireMsg6a_cc protoWireMsg6a_ccTable protoWireMsg6a_hints protoWireMsg6a_l1 protoWireMsg6a_l2 protoWireMsg6a_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.ProtoV5AllocGrow1Decomp (protoAllocGrow1_ccTable protoAllocGrow1_hints protoAllocGrow1_l2 protoAllocGrow1_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5AllocGrow2Decomp (protoAllocGrow2_ccTable protoAllocGrow2_hints protoAllocGrow2_l2 protoAllocGrow2_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.ProtoV5AllocGrow3Decomp (protoAllocGrow3_ccTable protoAllocGrow3_hints protoAllocGrow3_l2 protoAllocGrow3_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5AllocGrow4Decomp (protoAllocGrow4_cc protoAllocGrow4_ccTable protoAllocGrow4_hints protoAllocGrow4_l1 protoAllocGrow4_l2 protoAllocGrow4_lowerSoundWith_liveVeneers)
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
private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide +kernel
private theorem pure_eq_true {P : Prop} (h : P) : (⌜P⌝ : SepProp) = ⌜True⌝ :=
  congrArg AtomSep.pure (propext ⟨fun _ => trivial, fun _ => h⟩)
private theorem ctx_liveVeneers {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {hints : Arm64AtomHints} {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl :=
  Entails.trans (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id)))
    atomLiveVeneersLoaded_of_atomVeneersLoaded
private theorem ctx_veneers {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id))
private theorem abiCallOk_forall_x0 {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {sn : Nat} {pre : BitVec 64 → MachineRegs → SepProp} {post : BitVec 64 → MachineRegs → MachineRegs → SepProp}
    (hok : ∀ x0 : BitVec 64, AbiCallOk onExit entry ctx ⟨sn, pre x0, post x0⟩) :
    AbiCallOk onExit entry ctx ⟨sn, fun rb => pre rb.x0 rb, fun rb rb' => post rb.x0 rb rb'⟩ :=
  fun rb cap hsp hcap => hok rb.x0 rb cap hsp hcap
private theorem abiCallOk_forall_param {α : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {sn : Nat} {pre : α → MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (hok : ∀ a : α, AbiCallOk onExit entry ctx ⟨sn, pre a, post⟩) :
    AbiCallOk onExit entry ctx ⟨sn, fun rb => ∃ₛ a : α, pre a rb, post⟩ := by
  intro rb cap hsp hcap
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left fun a => hok a rb cap hsp hcap
private theorem alloca32_off8_no_wrap {ab0 : BitVec 64} (h32 : ab0.toNat + 32 ≤ 2 ^ 64) :
    (ab0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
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
private theorem twinPl_addr_dr (pl : LinkPlacement) : (twinPl pl).atomAddr stdDoReserveAtom.id = pl.atomAddr protoDoReserveAtom.id := by have hne : (stdDoReserveAtom.id == stdFinishGrowAtom.id) = false := (by decide +kernel); unfold twinPl; dsimp only; rw [hne, beq_self_eq_true]; rfl
private theorem twinPl_sym {s : String} (pl : LinkPlacement) (h : (s == stdFgSym) = false := by decide +kernel) : (twinPl pl).symAddr s = pl.symAddr s := by unfold twinPl; dsimp only; rw [h]; rfl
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
  | 1, off => twinRelocOk (AtomSep.ObjLink.relocSiteAt a1.relocs off) (AtomSep.ObjLink.relocSiteAt a2.relocs off)
  | k + 2, off =>
    match AtomSep.ObjLink.relaxableAdrpAddAt a1 off, AtomSep.ObjLink.relaxableAdrpAddAt a2 off with
    | none, none =>
      match AtomSep.ObjLink.relaxableGotPairAt a1 off, AtomSep.ObjLink.relaxableGotPairAt a2 off with
      | none, none =>
        match AtomSep.ObjLink.relaxableTlsIePairAt a1 off, AtomSep.ObjLink.relaxableTlsIePairAt a2 off with
        | none, none =>
          twinRelocOk (AtomSep.ObjLink.relocSiteAt a1.relocs off) (AtomSep.ObjLink.relocSiteAt a2.relocs off) &&
          twinWordsOk a1 a2 (k + 1) (off + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural n => n
private theorem twinWord_realizes_eq {id1 : AtomSep.ObjLink.AtomId} (id2 : AtomSep.ObjLink.AtomId) {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {o1 o2 : Option RelocSite} (hven : pl.veneerAt id1 off = none) : twinRelocOk o1 o2 = true →
    (match o1 with | none => wElf == w0 | some r => AtomSep.ObjLink.singleRelocRealizesWord id1 pl pc off w0 wElf r) = (match o2 with | none => wElf == w0 | some r => AtomSep.ObjLink.singleRelocRealizesWord id2 (twinPl pl) pc off w0 wElf r) := by
  intro hok; cases o1 <;> cases o2 <;> simp only [twinRelocOk] at hok ⊢
  · contradiction
  · contradiction
  · rename_i r1 r2; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hk1, hk2⟩, ha1⟩, ha2⟩, htgt⟩
    unfold AtomSep.ObjLink.singleRelocRealizesWord; rw [hk1, hk2, ha1, ha2, hven]; dsimp only [twinPl]
    rcases rt1 : r1.target with ⟨idA, offA⟩ | ⟨s1, w1⟩ <;> rcases rt2 : r2.target with ⟨idB, offB⟩ | ⟨s2, w2⟩ <;> rw [rt1, rt2] at htgt
    · cases offA <;> cases offB <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    · cases offA <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, rfl⟩
      simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    · simp at htgt
    · cases w1 <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htgt <;> try contradiction
      rcases htgt with ⟨rfl, hne⟩
      simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, beq_eq_false_iff_ne.mpr hne]
private theorem twinWords_realizes_eq (a1 a2 : CodeAtom) (pl : LinkPlacement) (hno_ven : ∀ off, pl.veneerAt a1.id off = none) (base : BitVec 64) : ∀ (n off : Nat) (r1 r2 : List (BitVec 8)), twinWordsOk a1 a2 n off = true → AtomSep.ObjLink.codeAtomRealizesWords a1 pl base n off r1 r2 =
    AtomSep.ObjLink.codeAtomRealizesWords a2 (twinPl pl) base n off r1 r2
  | 0, _, _, _, _ => rfl
  | 1, off, _, _, hok => by
    simp only [twinWordsOk] at hok; simp only [AtomSep.ObjLink.codeAtomRealizesWords]
    exact twinWord_realizes_eq a2.id (hno_ven off) hok
  | k + 2, off, r1, r2, hok => by
    simp only [twinWordsOk] at hok; simp only [AtomSep.ObjLink.codeAtomRealizesWords]
    cases had1 : AtomSep.ObjLink.relaxableAdrpAddAt a1 off <;> cases had2 : AtomSep.ObjLink.relaxableAdrpAddAt a2 off <;>
      simp only [had1, had2] at hok ⊢ <;> try contradiction
    cases hg1 : AtomSep.ObjLink.relaxableGotPairAt a1 off <;> cases hg2 : AtomSep.ObjLink.relaxableGotPairAt a2 off <;>
      simp only [hg1, hg2] at hok ⊢ <;> try contradiction
    cases ht1 : AtomSep.ObjLink.relaxableTlsIePairAt a1 off <;> cases ht2 : AtomSep.ObjLink.relaxableTlsIePairAt a2 off <;>
      simp only [ht1, ht2, Bool.and_eq_true] at hok ⊢ <;> try contradiction
    exact congr (congrArg (· && ·) (twinWord_realizes_eq a2.id (hno_ven off) hok.1)) (twinWords_realizes_eq a1 a2 pl hno_ven base (k + 1) (off + 4) (List.drop 4 r1) (List.drop 4 r2) hok.2)
private theorem codeAtomLoaded_twin (a1 a2 : CodeAtom) {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) (haddr : pl.atomAddr a1.id = (twinPl pl).atomAddr a2.id) (hbytes : a1.bytes = a2.bytes) (halign : a1.align = a2.align) (hrel2 : a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) = true)
    (hwords : twinWordsOk a1 a2 (a1.bytes.length / 4) 0 = true) : CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (twinPl pl) := by
  unfold CodeAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal1
  have hreal2 : AtomSep.ObjLink.codeAtomRealizesSlice a2 (twinPl pl) slice = true := by
    unfold AtomSep.ObjLink.codeAtomRealizesSlice at hreal1 ⊢; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal1 ⊢
    rcases hreal1 with ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, _⟩, hw1⟩
    have hw2 := hw1; rw [twinWords_realizes_eq a1 a2 pl (hpl.no_veneers a1.id) (pl.atomAddr a1.id) (a1.bytes.length / 4) 0 a1.bytes slice hwords, haddr, hbytes] at hw2; rw [hbytes] at hm4 hsl; rw [haddr, halign] at hal; rw [haddr, hbytes] at hbnd
    exact ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, hrel2⟩, hw2⟩
  rw [haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl) (sepExists_intro (fun s => ⌜AtomSep.ObjLink.codeAtomRealizesSlice a2 (twinPl pl) s = true⌝ ∗ AtomSep.codeAt ((twinPl pl).atomAddr a2.id) s) slice)
set_option maxRecDepth 4096 in
private theorem fg_twin_loaded {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) : CodeAtomLoaded protoFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) :=
  codeAtomLoaded_twin protoFinishGrowAtom stdFinishGrowAtom hpl (twinPl_addr_fg pl).symm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 4096 in
private theorem dr_twin_loaded {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) : CodeAtomLoaded protoDoReserveAtom pl ⊢ CodeAtomLoaded stdDoReserveAtom (twinPl pl) :=
  codeAtomLoaded_twin protoDoReserveAtom stdDoReserveAtom hpl (twinPl_addr_dr pl).symm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-! ## 2. `RawVecInner::finish_grow` & `do_reserve_and_handle` -/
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
#derive_abi_frames rawVecGrowOneFreshSpec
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
#derive_abi_frames rawVecGrowOneGrowSpec
private theorem grow_one_cap_v5 {elemSize oldCap : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (if (4#64 : BitVec 64).ult (BitVec.ofNat 64 oldCap <<< 1) then BitVec.ofNat 64 oldCap <<< 1 else 4#64) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hcap_le : rawVecGrowOneCap oldCap ≤ elemSize * rawVecGrowOneCap oldCap := by
    simpa using Nat.mul_le_mul_right (rawVecGrowOneCap oldCap) hsz
  have hlt := max_malloc_req_lt_pow63
  have hdbl_le : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [hdbl_eq]; simp only [BitVec.ult, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hdbl_lt, decide_eq_true_eq]
  unfold rawVecGrowOneCap
  by_cases h : 4 < 2 * oldCap
  · simp [h, Nat.max_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.max_eq_right (Nat.le_of_not_lt h)]
private theorem grow_one_realloc_facts {sz oldCap : Nat} (hsz : 8 ≤ sz) (hold1 : 1 ≤ oldCap)
    (hmax : sz * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (BitVec.ofNat 64 oldCap).toNat = oldCap ∧ (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap ∧
    BitVec.ofNat 64 oldCap ≠ 0#64 ∧ sz * oldCap ≤ sz * rawVecGrowOneCap oldCap ∧ 8 ≤ sz * rawVecGrowOneCap oldCap := by
  have hlt := max_malloc_req_lt_pow63
  have hc_le : rawVecGrowOneCap oldCap ≤ sz * rawVecGrowOneCap oldCap := by
    simpa using Nat.mul_le_mul_right (rawVecGrowOneCap oldCap) (by omega : 1 ≤ sz)
  have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have h32 : 8 * 4 ≤ sz * rawVecGrowOneCap oldCap := Nat.mul_le_mul hsz hc_ge4
  have ho_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨ho_tn, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_, Nat.mul_le_mul_left sz (by omega), by omega⟩
  intro hz; have ht := congrArg BitVec.toNat hz; rw [ho_tn] at ht; change oldCap = 0 at ht; omega
private def fgFreshPre (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, x1, _, x3, x4, x5] => let nr := x5.toNat * x3.toNat; ⌜x0.toNat + 24 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧ 1 ≤ nr ∧ nr ≤ MAX_MALLOC_REQ ∧ x4.toNat ≤ 16 ∧ x4.toNat ≤ nr ∧ mallocPhysCost nr ≤ pa ∧ mallocSlotsCost nr ≤ sa⌝ ∗ ptsToUninit x0 24 ∗ heap pa sa
  | _ => ⌜False⌝
private def fgFreshPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, _, _, x3, _, x5], _ => let nr := x5.toNat * x3.toNat; ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + nr ≤ USER_VA_LIMIT ∧ p.toNat + nr ≤ 2 ^ 64⌝ ∗ ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full p ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 nr) ∗ ptsToUninit p nr ∗ block p nr ∗ heap (pa - mallocPhysCost nr) (sa - mallocSlotsCost nr)
  | _, _ => ⌜False⌝
private def fgReallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5] => let oq := x5.toNat * x1.toNat; let nr := x5.toNat * x3.toNat; ⌜x0.toNat + 24 ≤ 2 ^ 64 ∧ x1 ≠ 0#64 ∧ x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oq ∧ oq ≤ nr ∧ 1 ≤ nr ∧ nr ≤ MAX_MALLOC_REQ ∧ x4.toNat ≤ 16 ∧ x4.toNat ≤ nr ∧ reallocPhysCost nr ≤ pa ∧ reallocSlotsCost nr ≤ sa⌝ ∗ ptsToUninit x0 24 ∗ ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oq - bs.length) ∗ block oldPtr oq ∗ heap pa sa
  | _ => ⌜False⌝
private def fgReallocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, _, x3, _, x5], _ => let oq := x5.toNat * x1.toNat; let nr := x5.toNat * x3.toNat; ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + nr ≤ USER_VA_LIMIT ∧ p.toNat + nr ≤ 2 ^ 64⌝ ∗ ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full p ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 nr) ∗ ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (nr - bs.length) ∗ block p nr ∗ heap (pa - reallocPhysCost nr + freePhysRefund oq) (sa - reallocSlotsCost nr)
  | _, _ => ⌜False⌝
private def fgFreshCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hCc : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 0 1 6 0 (pl.atomAddr protoFinishGrowAtom.id) (fgFreshPre m.Heap pa sa) (fgFreshPost m.Heap m.Block pa sa)
    (fun _ => by dsimp [aapcs64GprVals, fgFreshPre, finishGrowFreshSpec]; refine pure_sepConj_elim_left fun ⟨a,b,c,d,e,f,g,h⟩ => pure_sepConj_intro_left ⟨rfl,a,b,c,d,e,f,g,h⟩ (Entails.refl _))
    (fun rb rb' => sepExists_intro (fun p : BitVec 64 => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + rb.x5.toNat * rb.x3.toNat ≤ USER_VA_LIMIT ∧ p.toNat + rb.x5.toNat * rb.x3.toNat ≤ 2 ^ 64⌝ ∗ ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full p ∗ ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat)) ∗ ptsToUninit p (rb.x5.toNat * rb.x3.toNat) ∗ m.Block p (rb.x5.toNat * rb.x3.toNat) ∗ m.Heap (pa - mallocPhysCost (rb.x5.toNat * rb.x3.toNat)) (sa - mallocSlotsCost (rb.x5.toNat * rb.x3.toNat))) rb'.x0)
    (abiCallOk_forall_x0 fun outPtr => proto_finish_grow_fresh_atom_ok m outPtr pa sa hpl hctx hrt hm) hCc
private def fgReallocCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hCc : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 0 1 6 0 (pl.atomAddr protoFinishGrowAtom.id) (fgReallocPre m.Heap m.Block oldPtr bs pa sa) (fgReallocPost m.Heap m.Block bs pa sa)
    (fun _ => by dsimp [aapcs64GprVals, fgReallocPre, finishGrowReallocSpec]; refine pure_sepConj_elim_left fun ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ => pure_sepConj_intro_left ⟨rfl,a,b,c,d,e,f,g,h,i,j,k,l⟩ (Entails.refl _))
    (fun rb rb' => sepExists_intro (fun p : BitVec 64 => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + rb.x5.toNat * rb.x3.toNat ≤ USER_VA_LIMIT ∧ p.toNat + rb.x5.toNat * rb.x3.toNat ≤ 2 ^ 64⌝ ∗ ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full p ∗ ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat)) ∗ ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (rb.x5.toNat * rb.x3.toNat - bs.length) ∗ m.Block p (rb.x5.toNat * rb.x3.toNat) ∗ m.Heap (pa - reallocPhysCost (rb.x5.toNat * rb.x3.toNat) + freePhysRefund (rb.x5.toNat * rb.x1.toNat)) (sa - reallocSlotsCost (rb.x5.toNat * rb.x3.toNat))) rb'.x0)
    (abiCallOk_forall_x0 fun outPtr => proto_finish_grow_realloc_atom_ok m outPtr oldPtr bs pa sa hpl hctx hrt hm) hCc
private def growOneFreshPre (heap : Nat → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (sz pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ sz * 4 ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (sz * 4) ≤ pa ∧ mallocSlotsCost (sz * 4) ≤ sa⌝ ∗ ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap pa sa
  | _ => ⌜False⌝
private def growOneFreshPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sz pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ => ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + sz * 4 ≤ USER_VA_LIMIT ∧ p.toNat + sz * 4 ≤ 2 ^ 64⌝ ∗ ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p (sz * 4) ∗ block p (sz * 4) ∗ heap (pa - mallocPhysCost (sz * 4)) (sa - mallocSlotsCost (sz * 4))
private def growOneGrowPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (sz oldCap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0] => let oq := sz * oldCap; let nr := sz * rawVecGrowOneCap oldCap; ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oq ∧ nr ≤ MAX_MALLOC_REQ ∧ reallocPhysCost nr ≤ pa ∧ reallocSlotsCost nr ≤ sa⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oq - bs.length) ∗ block oldPtr oq ∗ heap pa sa
  | _ => ⌜False⌝
private def growOneGrowPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sz oldCap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ => let oq := sz * oldCap; let nc := rawVecGrowOneCap oldCap; let nr := sz * nc; ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + nr ≤ USER_VA_LIMIT ∧ p.toNat + nr ≤ 2 ^ 64⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 nc) ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (nr - bs.length) ∗ block p nr ∗ heap (pa - reallocPhysCost nr + freePhysRefund oq) (sa - reallocSlotsCost nr)
private theorem grow_one_fresh_aux {sz : Nat} (hge8 : 8 ≤ sz * 4) {ab0 : BitVec 64} {pa sa : Nat} (h32 : ab0.toNat + 32 ≤ 2 ^ 64) (hmax : sz * 4 ≤ MAX_MALLOC_REQ) (hp : mallocPhysCost (sz * 4) ≤ pa) (hs : mallocSlotsCost (sz * 4) ≤ sa) (hsz : (BitVec.ofNat 64 sz).toNat * (4#64 : BitVec 64).toNat = sz * 4) :
    (ab0 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ (0#64 : BitVec 64) = 0#64 ∧ 1 ≤ (BitVec.ofNat 64 sz).toNat * (4#64 : BitVec 64).toNat ∧ (BitVec.ofNat 64 sz).toNat * (4#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 sz).toNat * (4#64 : BitVec 64).toNat ∧ mallocPhysCost ((BitVec.ofNat 64 sz).toNat * (4#64 : BitVec 64).toNat) ≤ pa ∧ mallocSlotsCost ((BitVec.ofNat 64 sz).toNat * (4#64 : BitVec 64).toNat) ≤ sa := by
  rw [hsz]; exact ⟨alloca32_off8_no_wrap h32, rfl, by omega, hmax, by decide +kernel, hge8, hp, hs⟩
theorem grow_one_chain_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cFg := fgFreshCallee (ccTable := protoGrowOneChain_ccTable) m physAvail slotsAvail hpl hctx hrt hm (by decide +kernel)
  refine abiCallOk_of_midFn_ext 1 0 1 0 protoGrowOneChain_l2 [cFg] (64 + (48 + m.mallocStackNeed)) (growOneFreshPre m.Heap selfPtr oldPtr 104 physAvail slotsAvail) (growOneFreshPost m.Heap m.Block selfPtr 104 physAvail slotsAvail)
    (fun _ => by dsimp only [rawVecGrowOneFreshSpec, growOneFreshPre, aapcs64GprVals]; exact Entails.refl _) (fun _ _ => by dsimp only [rawVecGrowOneFreshSpec, growOneFreshPost, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => protoGrowOneChain_lowerSoundWith_liveVeneers onExit pl ctx envCtx (48 + m.mallocStackNeed) (fun d => Arm64ExtCallee.stackOf 1 (64 + (48 + m.mallocStackNeed)) [cFg] d.sym) hcode (ctx_liveVeneers hpl)
      (by intro d hd; simp [protoGrowOneChain_hints] at hd; subst hd; simp [Arm64ExtCallee.stackOf, cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp [protoGrowOneChain_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
      dsimp only [growOneFreshPre, growOneFreshPost]; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, _, hmax, hp, hs⟩ => ?_; subst hx0
      prog_inline; intro ab _; refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds protoGrowOneChain_l2.allocas ab)) ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hAbBnd => ?_; have hAb32 : (ab 0).toNat + 32 ≤ 2 ^ 64 := hAbBnd 0 ⟨32, 16⟩ rfl
      prog_alloca_split (ab 0) into [8, 24]; prog_steps_block
      rw [show (if (4#64 : BitVec 64).ult (0#64 <<< 1) = true then 0#64 <<< 1 else 4#64) = 4#64 from rfl]
      prog_ext_call! => _; · exact grow_one_fresh_aux (sz := 104) (by decide +kernel) hAb32 hmax hp hs rfl
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hNew => ?_
      rw [show (104#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat = 104 * 4 from rfl] at hNew ⊢
      prog_steps_block; prog_steps_block; prog_reclaim; dsimp only [matchGprList, ptsToU64]; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
      refine Entails.trans ?_ (sepExists_intro _ newPtr); exact pure_sepConj_intro_left hNew (by sep_cancel))
    (by decide +kernel) (by dsimp only [rawVecGrowOneFreshSpec]; omega) (by simp [cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk]) (by simp [cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk])
theorem grow_one_chain_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneChainSym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 physAvail slotsAvail m.mallocStackNeed) := by rw [growOneChainSym, hpl.sym_27]; exact grow_one_chain_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_message_key_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 physAvail slotsAvail m.mallocStackNeed) := by rw [growOneMessageKeySym, hpl.sym_28]; exact grow_one_chain_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_chain_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cFg := fgReallocCallee (ccTable := protoGrowOneChain_ccTable) m oldPtr bs physAvail slotsAvail hpl hctx hrt hm (by decide +kernel)
  refine abiCallOk_of_midFn_ext 1 0 1 0 protoGrowOneChain_l2 [cFg] (64 + (48 + Nat.max 64 m.reallocStackNeed)) (growOneGrowPre m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail) (growOneGrowPost m.Heap m.Block selfPtr 104 oldCap bs physAvail slotsAvail)
    (fun _ => by dsimp only [rawVecGrowOneGrowSpec, growOneGrowPre, aapcs64GprVals]; exact Entails.refl _) (fun _ _ => by dsimp only [rawVecGrowOneGrowSpec, growOneGrowPost, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => protoGrowOneChain_lowerSoundWith_liveVeneers onExit pl ctx envCtx (48 + Nat.max 64 m.reallocStackNeed) (fun d => Arm64ExtCallee.stackOf 1 (64 + (48 + Nat.max 64 m.reallocStackNeed)) [cFg] d.sym) hcode (ctx_liveVeneers hpl)
      (by intro d hd; simp [protoGrowOneChain_hints] at hd; subst hd; simp [Arm64ExtCallee.stackOf, cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp [protoGrowOneChain_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
      dsimp only [growOneGrowPre, growOneGrowPost]; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, _, hold1, holdNe, hbsOld, hmax, hp, hs⟩ => ?_; subst hx0
      obtain ⟨ho, hc, holdBvNe, hleReq, h8Req⟩ := grow_one_realloc_facts (by decide +kernel : 8 ≤ 104) hold1 hmax
      have hcapEq := grow_one_cap_v5 (elemSize := 104) (by decide +kernel) hmax
      prog_inline; intro ab _; refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds protoGrowOneChain_l2.allocas ab)) ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hAbBnd => ?_; have hAb32 : (ab 0).toNat + 32 ≤ 2 ^ 64 := hAbBnd 0 ⟨32, 16⟩ rfl
      have hmo : 104 * oldCap = (104#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat := by change 104 * oldCap = 104 * _; rw [ho]
      have hmn : 104 * rawVecGrowOneCap oldCap = (104#64 : BitVec 64).toNat * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by change 104 * _ = 104 * _; rw [hc]
      have hsub : (104 * oldCap).sub bs.length = (104#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length := by rw [← hmo]; rfl
      prog_alloca_split (ab 0) into [8, 24]; prog_steps_block; rw [hcapEq]; conv_lhs => rw [hsub, hmo]
      prog_ext_call! => _; · rw [← hmo, ← hmn]; exact ⟨alloca32_off8_no_wrap hAb32, holdBvNe, rfl, holdNe, hbsOld, hleReq, by omega, hmax, by decide +kernel, h8Req, hp, hs⟩
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hNew => ?_
      rw [← hmn] at hNew; rw [← hmo, ← hmn]; prog_steps_block; prog_steps_block; prog_reclaim; dsimp only [matchGprList, ptsToU64]; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
      refine Entails.trans ?_ (sepExists_intro _ newPtr); exact pure_sepConj_intro_left hNew (by sep_cancel))
    (by decide +kernel) (by dsimp only [rawVecGrowOneGrowSpec]; omega) (by simp [cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk]) (by simp [cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk])
theorem grow_one_chain_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneChainSym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [growOneChainSym, hpl.sym_27]; exact grow_one_chain_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_message_key_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by rw [growOneMessageKeySym, hpl.sym_28]; exact grow_one_chain_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_spe_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneSpeAtom.id) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneSpeAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cFg := fgFreshCallee (ccTable := protoAllocGrow2_ccTable) m physAvail slotsAvail hpl hctx hrt hm (by decide +kernel)
  refine abiCallOk_of_midFn_ext 1 0 1 0 protoAllocGrow2_l2 [cFg] (64 + (48 + m.mallocStackNeed)) (growOneFreshPre m.Heap selfPtr oldPtr 48 physAvail slotsAvail) (growOneFreshPost m.Heap m.Block selfPtr 48 physAvail slotsAvail)
    (fun _ => by dsimp only [rawVecGrowOneFreshSpec, growOneFreshPre, aapcs64GprVals]; exact Entails.refl _) (fun _ _ => by dsimp only [rawVecGrowOneFreshSpec, growOneFreshPost, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => protoAllocGrow2_lowerSoundWith_liveVeneers onExit pl ctx envCtx (48 + m.mallocStackNeed) (fun d => Arm64ExtCallee.stackOf 1 (64 + (48 + m.mallocStackNeed)) [cFg] d.sym) hcode (ctx_liveVeneers hpl)
      (by intro d hd; simp [protoAllocGrow2_hints] at hd; subst hd; simp [Arm64ExtCallee.stackOf, cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp [protoAllocGrow2_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
      dsimp only [growOneFreshPre, growOneFreshPost]; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, _, hmax, hp, hs⟩ => ?_; subst hx0
      prog_inline; intro ab _; refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds protoAllocGrow2_l2.allocas ab)) ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hAbBnd => ?_; have hAb32 : (ab 0).toNat + 32 ≤ 2 ^ 64 := hAbBnd 0 ⟨32, 16⟩ rfl
      prog_alloca_split (ab 0) into [8, 24]; prog_steps_block
      rw [show (if (4#64 : BitVec 64).ult (0#64 <<< 1) = true then 0#64 <<< 1 else 4#64) = 4#64 from rfl]
      prog_ext_call! => _; · exact grow_one_fresh_aux (sz := 48) (by decide +kernel) hAb32 hmax hp hs rfl
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hNew => ?_
      rw [show (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat = 48 * 4 from rfl] at hNew ⊢
      prog_steps_block; prog_steps_block; prog_reclaim; dsimp only [matchGprList, ptsToU64]; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
      refine Entails.trans ?_ (sepExists_intro _ newPtr); exact pure_sepConj_intro_left hNew (by sep_cancel))
    (by decide +kernel) (by dsimp only [rawVecGrowOneFreshSpec]; omega) (by simp [cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk]) (by simp [cFg, fgFreshCallee, Arm64ExtCallee.ofAbiCallOk])
theorem grow_one_spe_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr growOneSpeSym) ctx (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by rw [growOneSpeSym, hpl.sym_26]; exact grow_one_spe_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm
theorem grow_one_spe_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr growOneSpeAtom.id) ctx (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneSpeAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cFg := fgReallocCallee (ccTable := protoAllocGrow2_ccTable) m oldPtr bs physAvail slotsAvail hpl hctx hrt hm (by decide +kernel)
  refine abiCallOk_of_midFn_ext 1 0 1 0 protoAllocGrow2_l2 [cFg] (64 + (48 + Nat.max 64 m.reallocStackNeed)) (growOneGrowPre m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail) (growOneGrowPost m.Heap m.Block selfPtr 48 oldCap bs physAvail slotsAvail)
    (fun _ => by dsimp only [rawVecGrowOneGrowSpec, growOneGrowPre, aapcs64GprVals]; exact Entails.refl _) (fun _ _ => by dsimp only [rawVecGrowOneGrowSpec, growOneGrowPost, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => protoAllocGrow2_lowerSoundWith_liveVeneers onExit pl ctx envCtx (48 + Nat.max 64 m.reallocStackNeed) (fun d => Arm64ExtCallee.stackOf 1 (64 + (48 + Nat.max 64 m.reallocStackNeed)) [cFg] d.sym) hcode (ctx_liveVeneers hpl)
      (by intro d hd; simp [protoAllocGrow2_hints] at hd; subst hd; simp [Arm64ExtCallee.stackOf, cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp [protoAllocGrow2_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
      dsimp only [growOneGrowPre, growOneGrowPost]; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, _, hold1, holdNe, hbsOld, hmax, hp, hs⟩ => ?_; subst hx0
      obtain ⟨ho, hc, holdBvNe, hleReq, h8Req⟩ := grow_one_realloc_facts (by decide +kernel : 8 ≤ 48) hold1 hmax
      have hcapEq := grow_one_cap_v5 (elemSize := 48) (by decide +kernel) hmax
      prog_inline; intro ab _; refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds protoAllocGrow2_l2.allocas ab)) ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hAbBnd => ?_; have hAb32 : (ab 0).toNat + 32 ≤ 2 ^ 64 := hAbBnd 0 ⟨32, 16⟩ rfl
      have hmo : 48 * oldCap = (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat := by change 48 * oldCap = 48 * _; rw [ho]
      have hmn : 48 * rawVecGrowOneCap oldCap = (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by change 48 * _ = 48 * _; rw [hc]
      have hsub : (48 * oldCap).sub bs.length = (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length := by rw [← hmo]; rfl
      prog_alloca_split (ab 0) into [8, 24]; prog_steps_block; rw [hcapEq]; conv_lhs => rw [hsub, hmo]
      prog_ext_call! => _; · rw [← hmo, ← hmn]; exact ⟨alloca32_off8_no_wrap hAb32, holdBvNe, rfl, holdNe, hbsOld, hleReq, by omega, hmax, by decide +kernel, h8Req, hp, hs⟩
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hNew => ?_
      rw [← hmn] at hNew; rw [← hmo, ← hmn]; prog_steps_block; prog_steps_block; prog_reclaim; dsimp only [matchGprList, ptsToU64]; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
      refine Entails.trans ?_ (sepExists_intro _ newPtr); exact pure_sepConj_intro_left hNew (by sep_cancel))
    (by decide +kernel) (by dsimp only [rawVecGrowOneGrowSpec]; omega) (by simp [cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk]) (by simp [cFg, fgReallocCallee, Arm64ExtCallee.ofAbiCallOk])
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
#derive_abi_frames vecAppendElementsSpec
private theorem pack_rustVecU8CapOwn {block : BitVec 64 → Nat → SepProp} {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ⊢ RustVecU8CapOwn block ptr .full cap bs := by dsimp only [RustVecU8CapOwn]; refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_true hp]; simp only [↓reduceIte]; sep_frame
private def memcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] => ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝
private def memcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝
private def rustAllocPre (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [req, align] => ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧ mallocPhysCost req.toNat ≤ pa ∧ mallocSlotsCost req.toNat ≤ sa⌝ ∗ heap pa sa
  | _ => ⌜False⌝
private def rustAllocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [req, _], [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗ heap (pa - mallocPhysCost req.toNat) (sa - mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝
private def memcpyCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 (pl.symAddr "memcpy") (memcpyPre dq srcBs) (memcpyPost dq srcBs)
    (fun _ => by dsimp [aapcs64GprVals, memcpyPre, memcpyUninitSpec]; exact Entails.refl _) (fun _ _ => by dsimp [aapcs64GprVals, memcpyPost, memcpyUninitSpec]; exact Entails.refl _)
    (AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)) hCc
private def doReserveFreshU8Callee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hCc : ccTable.lookup 2 = some (aapcs64CallConv 5 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 1 2 5 0 (pl.atomAddr protoDoReserveAtom.id)
    (fun xs => match xs with | [x0, x1, x2, x3, x4] => let nc := rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat); ∃ₛ oldPtr : BitVec 64, ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ x3 = 1#64 ∧ x4 = 1#64 ∧ nc ≤ MAX_MALLOC_REQ ∧ mallocPhysCost nc ≤ pa ∧ mallocSlotsCost nc ≤ sa⌝ ∗ ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun xs _ => match xs with | [_, x1, x2, _, _] => let nc := rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat); ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + nc ≤ USER_VA_LIMIT ∧ p.toNat + nc ≤ 2 ^ 64⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 nc) ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p nc ∗ m.Block p nc ∗ m.Heap (pa - mallocPhysCost nc) (sa - mallocSlotsCost nc) | _ => ⌜False⌝)
    (fun _ => by dsimp [aapcs64GprVals, doReserveFreshSpec]; refine sepExists_elim fun oldPtr => pure_sepConj_elim_left fun ⟨a,b,c,d,e,f,g⟩ => Entails.trans (by rw [Nat.one_mul]; exact pure_sepConj_intro_left ⟨a,b,c,d,by omega,by omega,by omega,e,f,g⟩ (Entails.refl _)) (sepExists_intro _ oldPtr))
    (fun _ _ => by dsimp [aapcs64GprVals, doReserveFreshSpec]; rw [Nat.one_mul]; exact Entails.refl _)
    (abiCallOk_forall_param fun oldPtr => proto_do_reserve_fresh_atom_ok m selfPtr oldPtr 1 1 pa sa hpl hctx hrt hm) hCc
private def doReserveGrowU8Callee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hCc : ccTable.lookup 2 = some (aapcs64CallConv 5 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 1 2 5 0 (pl.atomAddr protoDoReserveAtom.id)
    (fun xs => match xs with | [x0, x1, x2, x3, x4] => let nc := rawVecGrowCapGen 1 cap (x1.toNat + x2.toNat); ∃ₛ oldPtr : BitVec 64, ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ x3 = 1#64 ∧ x4 = 1#64 ∧ 1 ≤ cap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ cap ∧ nc ≤ MAX_MALLOC_REQ ∧ reallocPhysCost nc ≤ pa ∧ reallocSlotsCost nc ≤ sa⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block oldPtr cap ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun xs _ => match xs with | [_, x1, x2, _, _] => let nc := rawVecGrowCapGen 1 cap (x1.toNat + x2.toNat); ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + nc ≤ USER_VA_LIMIT ∧ p.toNat + nc ≤ 2 ^ 64⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 nc) ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (nc - bs.length) ∗ m.Block p nc ∗ m.Heap (pa - reallocPhysCost nc + freePhysRefund cap) (sa - reallocSlotsCost nc) | _ => ⌜False⌝)
    (fun _ => by dsimp [aapcs64GprVals, doReserveGrowSpec]; refine sepExists_elim fun oldPtr => pure_sepConj_elim_left fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => Entails.trans (by rw [Nat.one_mul, Nat.one_mul]; exact pure_sepConj_intro_left ⟨a,b,c,d,by omega,by omega,by omega,e,f,g,h,i,j⟩ (Entails.refl _)) (sepExists_intro _ oldPtr))
    (fun _ _ => by dsimp [aapcs64GprVals, doReserveGrowSpec]; rw [Nat.one_mul, Nat.one_mul]; exact Entails.refl _)
    (abiCallOk_forall_param fun oldPtr => proto_do_reserve_grow_atom_ok m selfPtr oldPtr 1 1 cap bs pa sa hpl hctx hrt hm) hCc
theorem vec_append_elements_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hcanon : ctx ⊢ ProtocolPqxdhCanonCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other physAvail slotsAvail
    (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecAppendElementsAtom pl := Entails.trans hcanon (by unfold ProtocolPqxdhCanonCtx; sep_cancel)
  let maxSt := 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)
  let cMc := memcpyCallee (onExit := onExit) (ccTable := protoAllocGrow3_ccTable) 0 1 dq other hpl hrt (by decide +kernel)
  let cDr := if cap = 0 then doReserveFreshU8Callee (ccTable := protoAllocGrow3_ccTable) m selfPtr physAvail slotsAvail hpl hctx hrt hm (by decide +kernel) else doReserveGrowU8Callee (ccTable := protoAllocGrow3_ccTable) m selfPtr cap bs physAvail slotsAvail hpl hctx hrt hm (by decide +kernel)
  have hcDr_sym : cDr.sym = 1 := by dsimp only [cDr]; split <;> rfl
  have hcDr_addr : cDr.addr = pl.atomAddr protoDoReserveAtom.id := by dsimp only [cDr]; split <;> rfl
  have hcDr_stk : cDr.stackNeed ≤ maxSt := by dsimp only [cDr, maxSt]; split; exact Nat.add_le_add_left (Nat.le_max_left _ _) 112; exact Nat.add_le_add_left (Nat.le_max_right _ _) 112
  refine abiCallOk_of_midFn_ext 2 0 3 1 protoAllocGrow3_l2 [cMc, cDr] (48 + maxSt)
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = selfPtr ∧ x1 = otherPtr ∧ x2 = BitVec.ofNat 64 other.length ∧ other.length < 2 ^ 63 ∧ otherPtr.toNat + other.length ≤ 2 ^ 64 ∧ VecAppendBudgetOk cap bs.length other.length physAvail slotsAvail⌝ ∗ RustVecU8CapOwn m.Block selfPtr .full cap bs ∗ ptsTo otherPtr dq other ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => RustVecU8CapOwn m.Block selfPtr .full (vecAppendCapAfter cap bs.length other.length) (bs ++ other) ∗ ptsTo otherPtr dq other ∗ m.Heap (vecAppendPhysAfter cap bs.length other.length physAvail) (vecAppendSlotsAfter cap bs.length other.length slotsAvail))
    (fun _ => by dsimp [vecAppendElementsSpec, aapcs64GprVals]; exact Entails.refl _) (fun _ _ => by dsimp [vecAppendElementsSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => protoAllocGrow3_lowerSoundWith onExit pl ctx envCtx maxSt (fun d => Arm64ExtCallee.stackOf 2 (48 + maxSt) [cMc, cDr] d.sym) hcode (ctx_veneers hpl)
      (by
        intro d hd; simp only [protoAllocGrow3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl
        · simp [Arm64ExtCallee.stackOf, cMc, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, memcpyUninitSpec]
        · simp [Arm64ExtCallee.stackOf, cMc, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, hcDr_sym]; exact hcDr_stk)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd; simp only [protoAllocGrow3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl
        · exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cMc, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩
        · exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cMc, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, hcDr_sym, hcDr_addr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hother63, hotherBnd, hbud⟩ => ?_; subst hx0 hx1 hx2
      conv_lhs => dsimp only [RustVecU8CapOwn]
      rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun bufPtr => ?_
      rw [sepConj_assoc, sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩ => ?_
      have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hoth_tn : (BitVec.ofNat 64 other.length).toNat = other.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hadd_len : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 other.length = BitVec.ofNat 64 (bs ++ other).length := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hbs_tn, hoth_tn, Nat.mod_eq_of_lt (by omega), List.length_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsub_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (cap - bs.length) := by
        apply BitVec.eq_of_toNat_eq; have hle : BitVec.ofNat 64 bs.length ≤ BitVec.ofNat 64 cap := by rw [BitVec.le_def, hbs_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hbsCap
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, hbs_tn, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      prog_inline; intro ab _; prog_steps_block
      have hult_iff : ((BitVec.ofNat 64 cap - BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 other.length) = true) ↔ ¬ (bs.length + other.length ≤ cap) := by rw [hsub_eq]; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hoth_tn]; omega
      by_cases hfit : bs.length + other.length ≤ cap
      · rw [Bool.eq_false_iff.mpr (fun h => hult_iff.mp h hfit)]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        by_cases hoth0 : other.length = 0
        · have hoth_nil : other = [] := List.eq_nil_of_length_eq_zero hoth0; subst hoth_nil
          simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]; prog_steps_block; rw [ProofLib.V4.Tactics.val_encodeLE_w64]
          simp only [matchGprList, vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, Nat.add_zero, List.append_nil, hbsCap, ↓reduceIte]
          have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := x0) (bufPtr := bufPtr) (cap := cap) (bs := bs) ⟨hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩
          refine Entails.trans ?_ (sepConj_mono_left _ hpack); dsimp only [ptsToU64]; sep_cancel
        · have hothNe : BitVec.ofNat 64 other.length ≠ 0#64 := fun h => hoth0 (by have ht := congrArg BitVec.toNat h; rwa [hoth_tn] at ht)
          rw [beq_eq_false_iff_ne.mpr hothNe]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hc_ne0 : cap ≠ 0 := by omega
          simp only [hc_ne0, ↓reduceIte]
          have hsp : ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) = (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 other.length).toNat ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + other.length)) (cap - (bs.length + other.length))) := by
            rw [hoth_tn]; have := ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 bs.length) (m := other.length) (n := cap - (bs.length + other.length)) (by omega); rwa [show other.length + (cap - (bs.length + other.length)) = cap - bs.length by omega, BitVec.add_assoc, ← BitVec.ofNat_add] at this
          rw [hsp]; prog_steps_block; prog_ext_call! => r0
          · rw [hoth_tn, BitVec.toNat_add, hbs_tn, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, by omega, hotherBnd⟩
          prog_steps_block; rw [hadd_len, List.length_append, ProofLib.V4.Tactics.val_encodeLE_w64]
          simp only [matchGprList, vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, hfit, ↓reduceIte]
          have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := x0) (bufPtr := bufPtr) (cap := cap) (bs := bs ++ other) ⟨hself24, by rw [List.length_append]; exact hfit, hcap63, hbufNe, hbufBnd⟩
          simp only [hc_ne0, ↓reduceIte, List.length_append] at hpack
          have happ_pts := (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := other) (by omega)).symm
          refine Entails.trans ?_ (sepConj_mono_left _ hpack); rw [← happ_pts]; dsimp only [ptsToU64]; sep_cancel
      · rw [hult_iff.mpr hfit]; simp only [↓reduceIte]; dsimp only [VecAppendBudgetOk] at hbud; simp only [hfit, ↓reduceIte] at hbud; obtain ⟨hnewMax, hcost⟩ := hbud
        let nc := rawVecGrowCapGen 1 cap (bs.length + other.length)
        have hncGe : bs.length + other.length ≤ nc := rawVecGrowCapGen_ge_req 1 cap _
        have hncPos : 1 ≤ nc := rawVecGrowCapGen_pos 1 cap _
        have hnc63 : nc < 2 ^ 63 := by have := max_malloc_req_lt_pow63; omega
        have hnc_ne0 : nc ≠ 0 := by omega
        prog_steps_block
        by_cases hcap0 : cap = 0
        · subst hcap0; have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs_nil
          simp only [↓reduceIte, List.length_nil, Nat.zero_add] at hcost hnewMax ⊢
          rw [show cDr = doReserveFreshU8Callee (ccTable := protoAllocGrow3_ccTable) m x0 physAvail slotsAvail hpl hctx hrt hm (by decide +kernel) by simp [cDr]]
          prog_ext_call! => _; · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, hoth_tn]; exact ⟨trivial, by omega, trivial, trivial, hnewMax, hcost.1, hcost.2⟩
          rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, hoth_tn] at hnewBnd ⊢
          have hge0 : other.length ≤ rawVecGrowCapGen 1 0 other.length := by simpa using rawVecGrowCapGen_ge_req 1 0 other.length
          have hsp : ptsToUninit newPtr (rawVecGrowCapGen 1 0 other.length) = (ptsToUninit newPtr (BitVec.ofNat 64 other.length).toNat ∗ ptsToUninit (newPtr + BitVec.ofNat 64 other.length) (rawVecGrowCapGen 1 0 other.length - other.length)) := by
            rw [hoth_tn]; have h := ptsToUninit_add (addr := newPtr) (m := other.length) (n := rawVecGrowCapGen 1 0 other.length - other.length) (by omega); rwa [show other.length + (rawVecGrowCapGen 1 0 other.length - other.length) = rawVecGrowCapGen 1 0 other.length by omega] at h
          rw [hsp]; prog_steps_block; prog_steps_block; prog_ext_call! => r0; prog_steps_block; rw [ProofLib.V4.Tactics.val_encodeLE_w64]
          have hno0 : ¬ (other.length ≤ 0) := by simpa using hfit
          simp only [matchGprList, vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, Nat.zero_add, List.nil_append, hno0, ↓reduceIte]
          have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := x0) (bufPtr := newPtr) (cap := rawVecGrowCapGen 1 0 other.length) (bs := other) ⟨hself24, hge0, by have := max_malloc_req_lt_pow63; omega, hnewNe, hnewBnd⟩
          simp only [show rawVecGrowCapGen 1 0 other.length ≠ 0 by omega, ↓reduceIte] at hpack; refine Entails.trans ?_ (sepConj_mono_left _ hpack); dsimp only [ptsToU64]; sep_cancel
        · simp only [hcap0, ↓reduceIte] at hcost ⊢
          rw [show cDr = doReserveGrowU8Callee (ccTable := protoAllocGrow3_ccTable) m x0 cap bs physAvail slotsAvail hpl hctx hrt hm (by decide +kernel) by simp [cDr, hcap0]]
          prog_ext_call! => _; · rw [hbs_tn, hoth_tn]; exact ⟨rfl, by omega, rfl, rfl, by omega, hbufNe, hbsCap, hnewMax, hcost.1, hcost.2⟩
          rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
          rw [hbs_tn, hoth_tn] at hnewBnd ⊢
          have hsp : ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (nc - bs.length) = (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 other.length).toNat ∗ ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + other.length)) (nc - (bs.length + other.length))) := by
            rw [hoth_tn]; have := ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 bs.length) (m := other.length) (n := nc - (bs.length + other.length)) (by omega); rwa [show other.length + (nc - (bs.length + other.length)) = nc - bs.length by omega, BitVec.add_assoc, ← BitVec.ofNat_add] at this
          rw [hsp]; prog_steps_block; prog_steps_block; prog_ext_call! => r0
          · rw [hoth_tn, BitVec.toNat_add, hbs_tn, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, by omega, hotherBnd⟩
          prog_steps_block; rw [hadd_len, List.length_append, ProofLib.V4.Tactics.val_encodeLE_w64]
          simp only [matchGprList, vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter, hfit, hcap0, ↓reduceIte]
          have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := x0) (bufPtr := newPtr) (cap := nc) (bs := bs ++ other) ⟨hself24, by rw [List.length_append]; exact hncGe, hnc63, hnewNe, hnewBnd⟩
          simp only [hnc_ne0, ↓reduceIte, List.length_append] at hpack
          have happ_pts := (ptsTo_append (addr := newPtr) (dq := .full) (bs1 := bs) (bs2 := other) (by omega)).symm
          refine Entails.trans ?_ (sepConj_mono_left _ hpack); rw [← happ_pts]; dsimp only [ptsToU64]; sep_cancel)
    (by decide +kernel) (by dsimp only [vecAppendElementsSpec, maxSt]; omega) (by simp [cMc, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, hcDr_sym]) (by simp [cMc, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, hcDr_sym])
theorem vec_append_elements_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr vecAppendElementsAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hcanon : ctx ⊢ ProtocolPqxdhCanonCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx
    (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other physAvail slotsAvail (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) := by rw [hsym]; exact vec_append_elements_atom_ok m selfPtr otherPtr dq cap bs other physAvail slotsAvail hpl hctx hcanon hrt hm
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
  have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := (by simp [leBytes64]); have h8 : (leBytes64 w2).length = 8 := (by simp [leBytes64]); have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2) (by rw [h16, h8]; decide +kernel)
  rw [h16] at happ; rw [← sepConj_assoc, ← AtomSep.ptsToU64_pair_eq]; dsimp only [ptsToU64]; rw [← happ]
  simpa [h16, h8] using ptsTo_uninit_of_full p ((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2)
private def pruneHints (hints : Arm64AtomHints) (live : List Nat) : Arm64AtomHints :=
  { hints with callees := [], blocks := hints.blocks.mapIdx fun i b => if i ∈ live then b else { b with insnsLen := 0, entryLocs := [], dead := true } }
private def pruneFn (fn : V4Fn) (live : List Nat) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b => if i ∈ live then { b with term := match b.term with
      | .condBr c t tA e eA => .condBr c t (if t ∈ live then tA else []) e (if e ∈ live then eA else [])
      | .br t tA => .br t (if t ∈ live then tA else [])
      | other => other } else { params := [], ops := [], term := .unreachable } }
private theorem atomLiveVeneersLoaded_of_noLiveCalls {atom : CodeAtom} {hints : Arm64AtomHints} {pl : LinkPlacement}
    (hchk : atom.relocs.all (fun r => !(r.kind == .call26 || r.kind == .jump26) || !(hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hk ⟨b, hb, hd, hle, hlt⟩ => ?_; exfalso
  have h1 := List.all_eq_true.mp hchk r hr
  have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
  have hany : (hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hd, hle, hlt]⟩
  simp [hk', hany] at h1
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
@[expose] def vecIntoBoxedSliceExactSpec (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec := { stackNeed := 32, pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ RustVecU8CapOwn block selfPtr .full bs.length bs, post := fun _ rb' => ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn block rb'.x0 rb'.x1 bs }
private def wireMsg6aExactHints : Arm64AtomHints := pruneHints protoWireMsg6a_hints [0, 4]
private def wireMsg6aExactFn : V4Fn := pruneFn protoWireMsg6a_l1 [0, 4]
private theorem wireMsg6aExact_atom_ok : ProofLib.Arm64.V4.checkArm64Atom vecIntoBoxedSliceAtom protoWireMsg6a_ccTable wireMsg6aExactHints wireMsg6aExactFn = true := by decide +kernel
theorem vec_into_boxed_slice_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) :
    AbiCallOk onExit (pl.atomAddr vecIntoBoxedSliceAtom.id) ctx (vecIntoBoxedSliceExactSpec block selfPtr bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecIntoBoxedSliceAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded vecIntoBoxedSliceAtom wireMsg6aExactHints pl := Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noLiveCalls (by decide +kernel))
  apply AbiCallOk.elim_post_bupd
  refine abiCallOk_of_midFn_ext (ccTable := protoWireMsg6a_ccTable) (abPred := FrameChunksAbLayout wireMsg6aExactHints.frameSize wireMsg6aExactHints.chunks) 0 0 1 2 wireMsg6aExactFn [] 32
    (fun xs => match xs with | [x0] => ⌜x0 = selfPtr⌝ ∗ RustVecU8CapOwn block selfPtr .full bs.length bs | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0, r1] => |==> (ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn block r0 r1 bs) | _ => ⌜False⌝)
    (fun _ => by dsimp [aapcs64GprVals, vecIntoBoxedSliceExactSpec]; exact Entails.refl _) (fun _ _ => by dsimp [aapcs64GprVals, vecIntoBoxedSliceExactSpec]; exact Entails.refl _)
    (fun envCtx _ _ _ _ => ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit vecIntoBoxedSliceAtom pl ctx protoWireMsg6a_ccTable protoWireMsg6a_cc wireMsg6aExactHints wireMsg6aExactFn envCtx 0 (fun _ => 0) rfl (fun _ h => h) (by decide +kernel) hcode hven wireMsg6aExact_atom_ok (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
    (fun xs hLen => by
      match xs with
      | [x0] =>
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hx0 => ?_; subst hx0
      conv_lhs => dsimp only [RustVecU8CapOwn]
      rw [sepExists_sepConj_right]; refine sepExists_elim fun bufPtr => ?_; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨_, _, hcap63, hbufNe, hbufBnd⟩ => ?_
      prog_inline; intro ab _; prog_steps_block; simp only [BitVec.sub_self, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.not_false, ↓reduceIte]; prog_steps_block
      dsimp only [matchGprList, BoxSliceRetOwn]
      refine Entails.trans ?_ (bupd_mono (P := ptsToUninit x0 24 ∗ (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗ block bufPtr bs.length)) ?_)
      · exact Entails.trans (Entails.trans (by sep_cancel) (sepConj_mono_left _ (uninit_of_vecHdr24 x0 (BitVec.ofNat 64 bs.length) bufPtr (BitVec.ofNat 64 bs.length)))) (bupd_frame_r _ _)
      · rw [pure_eq_true ⟨hcap63, hbufNe, hbufBnd, rfl⟩]; by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero] <;> sep_cancel)
    (by decide +kernel) (by dsimp only [vecIntoBoxedSliceExactSpec]; omega) (by simp) (by simp)
theorem vec_into_boxed_slice_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (hsym : pl.symAddr sym = pl.atomAddr vecIntoBoxedSliceAtom.id)
    (hctx : ctx ⊢ ProtocolAllocDropCtx pl) : AbiCallOk onExit (pl.symAddr sym) ctx (vecIntoBoxedSliceExactSpec block selfPtr bs) := by rw [hsym]; exact vec_into_boxed_slice_exact_atom_ok block selfPtr bs hctx
@[expose] def vecIntoBoxedSliceSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + subStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ RustVecU8Own block selfPtr .full bs ∗ heap physAvail slotsAvail
  post := fun _ rb' => ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn block rb'.x0 rb'.x1 bs ∗ heap physAvail slotsAvail
theorem vec_into_boxed_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail shrinkStackNeed : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : ∀ (bufPtr : BitVec 64) (cap : Nat), 0 < bs.length → bs.length < cap → AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocShrinkSpec m.Heap m.Block bufPtr bs cap physAvail slotsAvail shrinkStackNeed)) :
    AbiCallOk onExit (pl.atomAddr vecIntoBoxedSliceAtom.id) ctx (vecIntoBoxedSliceSpec m.Heap m.Block selfPtr bs physAvail slotsAvail (Nat.max m.freeStackNeed shrinkStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecIntoBoxedSliceAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let maxSt := Nat.max m.freeStackNeed shrinkStackNeed
  let symAddr : SymId → BitVec 64 | 0 => pl.symAddr rustReallocSym | 1 => pl.symAddr rustDeallocSym | 2 => pl.atomAddr vecIntoBoxedSliceAtom.id | _ => 0#64
  let stackOf : SymId → Nat | 0 => shrinkStackNeed | 1 => m.freeStackNeed | 2 => 32 + maxSt | _ => 0
  let shrinkPre : (BitVec 64 × Nat) → List (BitVec 64) → SepProp := fun ⟨bufPtr, cap⟩ xs => match xs with | [x0, x1, x2, x3] => ⌜x0 = bufPtr ∧ x1 = BitVec.ofNat 64 cap ∧ x2 = 1#64 ∧ x3 = BitVec.ofNat 64 bs.length ∧ bufPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < cap⌝ ∗ ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝
  let shrinkPost : (BitVec 64 × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ rs => match rs with | [r0] => ⌜r0 ≠ 0#64 ∧ r0.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo r0 .full bs ∗ m.Block r0 bs.length ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝
  let deallocPre : (BitVec 64 × Nat) → List (BitVec 64) → SepProp := fun ⟨bufPtr, cap⟩ xs => match xs with | [x0, _, _] => ⌜x0 = bufPtr ∧ bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨_, cap⟩ _ _ => m.Heap (physAvail + freePhysRefund cap) slotsAvail
  let shrinkSpecFam : { p : BitVec 64 × Nat // 0 < bs.length ∧ bs.length < p.2 } → ProofLib.V4.V4CallSpec SepProp := fun x => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 4 1 (shrinkPre x.1) (shrinkPost x.1)
  let deallocSpecFam : (BitVec 64 × Nat) → ProofLib.V4.V4CallSpec SepProp := fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 3 0 (deallocPre p) (deallocPost p)
  let ext0 := Arm64EnvCtx.empty symAddr protoWireMsg6a_ccTable; let ext1 := ext0.withCallFam 0 1 shrinkSpecFam; let ext2 := ext1.withCallFam 1 2 deallocSpecFam
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv := arm64ExtSound_withCallFam_abiCallOk_gpr (α := { p : BitVec 64 × Nat // 0 < bs.length ∧ bs.length < p.2 }) (sym := 0) (ccId := 1) (nArgs := 4) (nRets := 1) (abiSpec := fun x => rdlReallocShrinkSpec m.Heap m.Block x.1.1 bs x.1.2 physAvail slotsAvail shrinkStackNeed) (preFn := fun x => shrinkPre x.1) (postFn := fun x => shrinkPost x.1)
    (arm64ExtSound_empty symAddr protoWireMsg6a_ccTable stackOf) (by simp [ext0, Arm64EnvCtx.empty]; decide +kernel) (fun _ => le_refl _) (fun _ _ => by dsimp [aapcs64GprVals, shrinkPre, rdlReallocShrinkSpec]; exact Entails.refl _) (fun _ _ _ => by dsimp [aapcs64GprVals, shrinkPost, rdlReallocShrinkSpec]; exact Entails.refl _) (fun x => hshrink x.1.1 x.1.2 x.2.1 x.2.2)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × Nat) (sym := 1) (ccId := 2) (nArgs := 3) (nRets := 0) (abiSpec := fun p => freeBlockBudgetSpec m.Heap m.Block p.1 p.2 physAvail slotsAvail m.freeStackNeed) (preFn := deallocPre) (postFn := deallocPost)
    hExt1 (by simp [ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel) (fun _ => le_refl _) (fun _ _ => by dsimp [aapcs64GprVals, deallocPre, freeBlockBudgetSpec]; exact Entails.refl _) (fun _ _ _ => by dsimp [aapcs64GprVals, deallocPost, freeBlockBudgetSpec]; exact Entails.refl _) (fun p => rust_dealloc_block_in_runtime_ctx m p.1 p.2 physAvail slotsAvail hpl.runtime hrt hm)
  have hLinked := arm64ProgLinked_add (arm64ProgLinked_empty hExt2) (sym := 2) (mf := { fn := protoWireMsg6a_l2, cc := 0, abPred := FrameChunksAbLayout protoWireMsg6a_hints.frameSize protoWireMsg6a_hints.chunks }) (by simp [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel)
    (fun envCtx _ _ _ hEnv => protoWireMsg6a_lowerSoundWith_liveVeneers onExit pl ctx envCtx maxSt (fun d => stackOf d.sym) hcode (ctx_liveVeneers hpl)
      (by intro d hd; simp only [protoWireMsg6a_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [stackOf, maxSt])
      (fun d cCc sig sp hd hCc hSig hCall => by
        simp only [protoWireMsg6a_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustReallocSym, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, symAddr] using hEnv 0 1 cCc sig sp hCc hSig hCall⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustDeallocSym, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, symAddr] using hEnv 1 2 cCc sig sp hCc hSig hCall⟩))
  apply AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr hLinked (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 2) (tp := 0#64) (by simp [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel) (le_refl _)
    (fun xs => match xs with | [x0] => ⌜x0 = selfPtr⌝ ∗ RustVecU8Own m.Block selfPtr .full bs ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0, r1] => |==> (ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn m.Block r0 r1 bs ∗ m.Heap physAvail slotsAvail) | _ => ⌜False⌝)
    (fun _ => by dsimp [aapcs64GprVals, vecIntoBoxedSliceSpec]; exact Entails.refl _) (fun _ _ => by dsimp [aapcs64GprVals, vecIntoBoxedSliceSpec]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0] =>
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hx0 => ?_; subst hx0
      conv_lhs => dsimp only [RustVecU8Own]
      rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun bufPtr => ?_
      rw [sepConj_assoc, sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨_, hbsCap, hcap63, hbufNe, hbufBnd⟩ => ?_
      simp only [↓reduceIte]; prog_inline; intro ab _; prog_steps_block
      by_cases hceq : cap = bs.length
      · subst hceq; simp only [BitVec.ule, Nat.le_refl, decide_true, ↓reduceIte]; prog_steps_block; dsimp only [matchGprList, BoxSliceRetOwn]
        refine Entails.trans ?_ (bupd_mono (P := ptsToUninit x0 24 ∗ ((if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗ m.Block bufPtr bs.length) ∗ m.Heap physAvail slotsAvail)) ?_)
        · exact Entails.trans (Entails.trans (by sep_cancel) (sepConj_mono_left _ (uninit_of_vecHdr24 x0 (BitVec.ofNat 64 bs.length) bufPtr (BitVec.ofNat 64 bs.length)))) (bupd_frame_r _ _)
        · rw [pure_eq_true ⟨hcap63, hbufNe, hbufBnd, rfl⟩]; by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero] <;> sep_cancel
      · have hlt : bs.length < cap := by omega
        have hc_ne0 : cap ≠ 0 := by omega
        have hc_tn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hb_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hule : (BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 bs.length) = false := by simp only [BitVec.ule, decide_eq_false_iff_not, hc_tn, hb_tn]; omega
        simp only [hc_ne0, ↓reduceIte]; rw [hule]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        by_cases hbs0 : bs.length = 0
        · have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs0; subst hbs_nil
          simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, ptsTo_nil, emp_sepConj, BitVec.add_zero, Nat.sub_zero]; prog_steps_block
          have hCallDealloc : ext2.calls 1 2 (deallocSpecFam (bufPtr, cap)) := Arm64EnvCtx.withCallFam_self ext1 1 2 deallocSpecFam (bufPtr, cap)
          prog_ext_call! hCallDealloc => _; prog_steps_block; dsimp only [matchGprList, BoxSliceRetOwn]
          have hm0 := m.Heap_mono (Nat.le_add_right physAvail (freePhysRefund cap)) (Nat.le_refl slotsAvail)
          refine Entails.trans ?_ (bupd_mono (P := ptsToUninit x0 24 ∗ m.Heap (physAvail + freePhysRefund cap) slotsAvail) ?_)
          · exact Entails.trans (Entails.trans (by sep_cancel) (sepConj_mono_left _ (uninit_of_vecHdr24 x0 (BitVec.ofNat 64 cap) bufPtr 0#64))) (bupd_frame_r _ _)
          · simp only [List.length_nil, ↓reduceIte]; rw [pure_eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩]; sep_rw [hm0]; sep_cancel
        · have hbs_pos : 0 < bs.length := by omega
          have hbs63 : bs.length < 2 ^ 63 := by omega
          have hlen_ne0 : BitVec.ofNat 64 bs.length ≠ 0#64 := fun h => hbs0 (by have ht := congrArg BitVec.toNat h; rwa [hb_tn] at ht)
          rw [beq_eq_false_iff_ne.mpr hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
          have hCallRealloc : ext2.calls 0 1 (shrinkSpecFam ⟨(bufPtr, cap), hbs_pos, hlt⟩) := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 shrinkSpecFam ⟨(bufPtr, cap), hbs_pos, hlt⟩)
          prog_ext_call! hCallRealloc => newPtr; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, hnewBnd⟩ => ?_
          prog_steps_block; rw [beq_eq_false_iff_ne.mpr hnewNe]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; dsimp only [matchGprList, BoxSliceRetOwn]
          refine Entails.trans ?_ (bupd_mono (P := ptsToUninit x0 24 ∗ (ptsTo newPtr .full bs ∗ m.Block newPtr bs.length ∗ m.Heap physAvail slotsAvail)) ?_)
          · exact Entails.trans (Entails.trans (by sep_cancel) (sepConj_mono_left _ (uninit_of_vecHdr24 x0 (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 bs.length)))) (bupd_frame_r _ _)
          · simp only [hbs0, ↓reduceIte]; rw [pure_eq_true ⟨hbs63, hnewNe, hnewBnd, trivial⟩]; sep_cancel)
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
#derive_abi_frames boxSliceTryCloneSpec
private def noAllocShimCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hCc : ccTable.lookup ccId = some (aapcs64CallConv 0 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 0 0 (pl.symAddr rustNoAllocShimSym) (fun _ => emp) (fun _ _ => emp) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt) hCc
private def rustAllocCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 (pl.symAddr rustAllocSym) (rustAllocPre m.Heap pa sa) (rustAllocPost m.Heap m.Block pa sa)
    (fun _ => by dsimp [aapcs64GprVals, rustAllocPre, rdlAllocSpec]; exact Entails.refl _) (fun _ _ => by dsimp [aapcs64GprVals, rustAllocPost, rdlAllocSpec]; exact Entails.refl _) (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm) hCc
theorem box_slice_try_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded boxSliceTryCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr boxSliceTryCloneAtom.id) ctx (boxSliceTryCloneSpec m.Heap m.Block slicePtr dq bs physAvail slotsAvail m.mallocStackNeed) := by
  let cShim := noAllocShimCallee (onExit := onExit) (ccTable := protoAllocGrow1_ccTable) 0 1 hpl hrt (by decide +kernel)
  let cAlloc := rustAllocCallee (ccTable := protoAllocGrow1_ccTable) 1 2 m physAvail slotsAvail hpl hrt hm (by decide +kernel)
  let cMc := memcpyCallee (onExit := onExit) (ccTable := protoAllocGrow1_ccTable) 2 3 dq bs hpl hrt (by decide +kernel)
  refine abiCallOk_of_midFn_ext 3 0 2 2 protoAllocGrow1_l2 [cShim, cAlloc, cMc] (48 + m.mallocStackNeed)
    (fun xs => match xs with | [x0, x1] => ⌜x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ (if bs.length = 0 then True else mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail)⌝ ∗ ptsTo slicePtr dq bs ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0, r1] => BoxSliceRetOwn m.Block r0 r1 bs ∗ ptsTo slicePtr dq bs ∗ m.Heap (if bs.length = 0 then physAvail else physAvail - mallocPhysCost bs.length) (if bs.length = 0 then slotsAvail else slotsAvail - mallocSlotsCost bs.length) | _ => ⌜False⌝)
    (fun _ => by dsimp [boxSliceTryCloneSpec, aapcs64GprVals]; exact Entails.refl _) (fun _ _ => by dsimp [boxSliceTryCloneSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => protoAllocGrow1_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed (fun d => Arm64ExtCallee.stackOf 3 (48 + m.mallocStackNeed) [cShim, cAlloc, cMc] d.sym) hcode (ctx_veneers hpl)
      (by intro d hd; simp only [protoAllocGrow1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf, cShim, cAlloc, cMc, noAllocShimCallee, rustAllocCallee, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp only [protoAllocGrow1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, cShim, cAlloc, cMc, noAllocShimCallee, rustAllocCallee, memcpyCallee, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustNoAllocShimSym, rustAllocSym]⟩)))
    (fun xs hLen => by
      match xs with
      | [x0, x1] =>
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnMax, hslBnd, hcost⟩ => ?_; subst hx0 hx1
      have hn63 : bs.length < 2 ^ 63 := by have := max_malloc_req_lt_pow63; omega
      have hn_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      prog_inline; intro ab _; prog_steps_block; prog_branch
      · have hn0 : bs.length = 0 := by
          have hEq : BitVec.ofNat 64 bs.length = 0#64 := by bv_solve
          have ht := congrArg BitVec.toNat hEq; rwa [hn_tn] at ht
        have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hn0; subst hbs_nil
        prog_steps_block; dsimp only [matchGprList, BoxSliceRetOwn]; rw [pure_eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩]; simp only [List.length_nil, ↓reduceIte]; sep_cancel
      · have hn_pos : 1 ≤ bs.length := by
          have hNe : BitVec.ofNat 64 bs.length ≠ 0#64 := by bv_solve
          by_contra h0; apply hNe; simp [show bs.length = 0 by omega]
        have hn_ne0 : bs.length ≠ 0 := by omega
        simp only [hn_ne0, ↓reduceIte] at hcost ⊢; prog_steps_block; prog_ext_call! => _; prog_steps_block
        prog_ext_call! => newPtr; · rw [hn_tn]; exact ⟨hn_pos, hnMax, by decide +kernel, hn_pos, hcost.1, hcost.2⟩
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
        prog_steps_block; rw [beq_eq_false_iff_ne.mpr hnewNe]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        prog_ext_call! => r0; prog_steps_block; prog_steps_block; dsimp only [matchGprList, BoxSliceRetOwn]; rw [hn_tn] at hnewBnd ⊢
        simp only [hn_ne0, ↓reduceIte]
        conv_rhs => rw [pure_eq_true ⟨hn63, hnewNe, hnewBnd, trivial⟩]
        sep_cancel)
    (by decide +kernel) (by dsimp only [boxSliceTryCloneSpec]; omega) (by simp [cShim, cAlloc, cMc, noAllocShimCallee, rustAllocCallee, memcpyCallee, Arm64ExtCallee.ofAbiCallOk]) (by simp [cShim, cAlloc, cMc, noAllocShimCallee, rustAllocCallee, memcpyCallee, Arm64ExtCallee.ofAbiCallOk])
theorem box_slice_try_clone_ratchet_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr boxSliceTryCloneAtom.id) ctx (boxSliceTryCloneSpec m.Heap m.Block slicePtr dq bs physAvail slotsAvail m.mallocStackNeed) :=
  box_slice_try_clone_atom_ok m slicePtr dq bs physAvail slotsAvail hpl
    (Entails.trans hctx (by unfold ProtocolRatchetCoreCtx; sep_cancel)) hrt hm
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
private theorem ptsToUninit_24_split (p : BitVec 64) (_hp : p.toNat + 24 ≤ 2 ^ 64) : ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide +kernel); have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide +kernel)
  rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h2; rw [h1, h2]
private def allocGrow4EmptyHints : Arm64AtomHints := pruneHints protoAllocGrow4_hints [0, 9, 10]
private def allocGrow4EmptyFn : V4Fn := pruneFn protoAllocGrow4_l1 [0, 9, 10]
private theorem allocGrow4Empty_atom_ok : ProofLib.Arm64.V4.checkArm64Atom vecVecU8CloneAtom protoAllocGrow4_ccTable allocGrow4EmptyHints allocGrow4EmptyFn = true := by decide +kernel
theorem vec_vec_u8_clone_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (outPtr srcBufPtr : BitVec 64) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) : AbiCallOk onExit (pl.atomAddr vecVecU8CloneAtom.id) ctx (vecVecU8CloneEmptySpec outPtr srcBufPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecVecU8CloneAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded vecVecU8CloneAtom allocGrow4EmptyHints pl := Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noLiveCalls (by decide +kernel))
  refine abiCallOk_of_midFn_ext (ccTable := protoAllocGrow4_ccTable) (abPred := FrameChunksAbLayout allocGrow4EmptyHints.frameSize allocGrow4EmptyHints.chunks) 0 0 3 1 allocGrow4EmptyFn [] 96
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = outPtr ∧ x1 = srcBufPtr ∧ x2 = 0#64 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 24 | _ => ⌜False⌝)
    (fun _ _ => ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full 8#64 ∗ ptsToU64 (outPtr + 16#64) .full 0#64)
    (fun _ => by dsimp [aapcs64GprVals, vecVecU8CloneEmptySpec]; exact Entails.refl _) (fun _ _ => by dsimp [aapcs64GprVals, vecVecU8CloneEmptySpec]; exact Entails.refl _)
    (fun envCtx _ _ _ _ => ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit vecVecU8CloneAtom pl ctx protoAllocGrow4_ccTable protoAllocGrow4_cc allocGrow4EmptyHints allocGrow4EmptyFn envCtx 0 (fun _ => 0) rfl (fun _ h => h) (by decide +kernel) hcode hven allocGrow4Empty_atom_ok (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout24⟩ => ?_; subst hx0 hx1 hx2
      rw [ptsToUninit_24_split x0 hout24]; prog_inline; intro ab _; prog_steps_block; prog_steps_block; prog_steps_block
      simp only [matchGprList, ProofLib.V4.Tactics.val_encodeLE_w64]; dsimp only [ptsToU64]; sep_cancel)
    (by decide +kernel) (by dsimp only [vecVecU8CloneEmptySpec]; omega) (by simp) (by simp)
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
private theorem pack_rustVecU8Own {block : BitVec 64 → Nat → SepProp} {ptr bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) : (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗
    ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))) ⊢ RustVecU8Own block ptr dq bs := by
  rw [rustVecU8Own_eq_exists_cap]; refine Entails.trans ?_ (sepExists_intro (fun c => RustVecU8CapOwn block ptr dq c bs) cap); dsimp only [RustVecU8CapOwn]; refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_true hp]; sep_frame
private theorem bv_mul24_shl (n : Nat) (hn : 24 * n < 2 ^ 64) : ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq; have hn_tn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by rw [BitVec.toNat_shiftLeft, hn_tn, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := by rw [BitVec.toNat_add, hn_tn, hl1, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_shiftLeft, h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
theorem vec_vec_u8_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr vecVecU8CloneAtom.id) ctx (vecVecU8CloneSpec m.Heap m.Block srcBlock outPtr srcBufPtr dq vecs physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecVecU8CloneAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let symAddr : SymId → BitVec 64 | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | 2 => pl.symAddr "memcpy" | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" | 4 => pl.atomAddr vecVecU8CloneAtom.id | _ => 0#64
  let stackOf : SymId → Nat | 0 => 0 | 1 => m.mallocStackNeed | 2 => 0 | 3 => 0 | 4 => 96 + m.mallocStackNeed | _ => 0
  let shimSpecFam : Unit → ProofLib.V4.V4CallSpec SepProp := fun _ => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)
  let allocSpecFam : (Nat × Nat) → ProofLib.V4.V4CallSpec SepProp := fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 2 1 (rustAllocPre m.Heap p.1 p.2) (rustAllocPost m.Heap m.Block p.1 p.2)
  let mcSpecFam : List (BitVec 8) → ProofLib.V4.V4CallSpec SepProp := fun v => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 3 1 (memcpyPre dq v) (memcpyPost dq v)
  let ext0 := Arm64EnvCtx.empty symAddr protoAllocGrow4_ccTable; let ext1 := ext0.withCallFam 0 1 shimSpecFam; let ext2 := ext1.withCallFam 1 2 allocSpecFam; let ext3 := ext2.withCallFam 2 3 mcSpecFam
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Unit) (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0) (abiSpec := fun _ => rustNoAllocShimSpec) (preFn := fun _ _ => emp) (postFn := fun _ _ _ => emp)
    (arm64ExtSound_empty symAddr protoAllocGrow4_ccTable stackOf) (by simp [ext0, Arm64EnvCtx.empty]; decide +kernel) (fun _ => by dsimp [rustNoAllocShimSpec, stackOf]; omega) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) (fun _ => rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat) (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1) (abiSpec := fun p => rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed) (preFn := fun p => rustAllocPre m.Heap p.1 p.2) (postFn := fun p => rustAllocPost m.Heap m.Block p.1 p.2)
    hExt1 (by simp [ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel) (fun _ => le_refl _) (fun _ _ => by dsimp [aapcs64GprVals, rustAllocPre, rdlAllocSpec]; exact Entails.refl _) (fun _ _ _ => by dsimp [aapcs64GprVals, rustAllocPost, rdlAllocSpec]; exact Entails.refl _) (fun p => rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv := arm64ExtSound_withCallFam_abiCallOk_gpr (α := List (BitVec 8)) (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 1) (abiSpec := fun v => memcpyUninitSpec dq v) (preFn := memcpyPre dq) (postFn := memcpyPost dq)
    hExt2 (by simp [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel) (fun _ => by dsimp [memcpyUninitSpec, stackOf]; omega) (fun _ _ => by dsimp [aapcs64GprVals, memcpyPre, memcpyUninitSpec]; exact Entails.refl _) (fun _ _ _ => by dsimp [aapcs64GprVals, memcpyPost, memcpyUninitSpec]; exact Entails.refl _) (fun v => AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq v hpl.runtime.sym_memcpy))
  let prog : MidProg := MidProg.empty.add 4 { fn := protoAllocGrow4_l2, cc := 0, abPred := FrameChunksAbLayout protoAllocGrow4_hints.frameSize protoAllocGrow4_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext3 stackOf .sysv := arm64ProgLinked_add (arm64ProgLinked_empty hExt3) (sym := 4) (mf := { fn := protoAllocGrow4_l2, cc := 0, abPred := FrameChunksAbLayout protoAllocGrow4_hints.frameSize protoAllocGrow4_hints.chunks }) (by simp [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel)
    (fun envCtx _ _ _ hEnv => protoAllocGrow4_lowerSoundWith_liveVeneers onExit pl ctx envCtx m.mallocStackNeed (fun d => stackOf d.sym) hcode (ctx_liveVeneers hpl)
      (by intro d hd; simp only [protoAllocGrow4_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [stackOf])
      (fun d cCc sig sp hd hCc hSig hCall => by
        simp only [protoAllocGrow4_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustNoAllocShimSym, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, symAddr] using hEnv 0 1 cCc sig sp hCc hSig hCall⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustAllocSym, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, symAddr] using hEnv 1 2 cCc sig sp hCc hSig hCall⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, symAddr] using hEnv 2 3 cCc sig sp hCc hSig hCall⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, symAddr] using hEnv 3 4 cCc sig sp hCc hSig hCall⟩))
  have hCallShim : ext3.calls 0 1 (shimSpecFam ()) := Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 shimSpecFam ()))
  have hCallAlloc : ∀ p, ext3.calls 1 2 (allocSpecFam p) := fun p => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 2 allocSpecFam p)
  have hCallMc : ∀ v, ext3.calls 2 3 (mcSpecFam v) := fun v => Arm64EnvCtx.withCallFam_self ext2 2 3 mcSpecFam v
  refine abiCallOk_of_wpProgCall_gpr hLinked (sym := 4) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64) (by simp [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide +kernel) (le_refl _)
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = outPtr ∧ x1 = srcBufPtr ∧ x2 = BitVec.ofNat 64 vecs.length ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ 24 * vecs.length ≤ MAX_MALLOC_REQ ∧ (∀ v ∈ vecs, v.length ≤ MAX_MALLOC_REQ) ∧ vecVecU8ClonePhysCost vecs ≤ physAvail ∧ vecVecU8CloneSlotsCost vecs ≤ slotsAvail⌝ ∗ ptsToUninit outPtr 24 ∗ RustVecU8SliceOwn srcBlock srcBufPtr dq vecs ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => RustVecVecU8Own m.Block outPtr .full vecs ∗ RustVecU8SliceOwn srcBlock srcBufPtr dq vecs ∗ m.Heap (physAvail - vecVecU8ClonePhysCost vecs) (slotsAvail - vecVecU8CloneSlotsCost vecs))
    (fun _ => by dsimp [aapcs64GprVals, vecVecU8CloneSpec]; exact Entails.refl _) (fun _ _ => by dsimp [aapcs64GprVals, vecVecU8CloneSpec]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
      clear hExt1 hExt2 hExt3 hLinked
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout24, h24Max, hallMax, hpa, hsa⟩ => ?_; subst hx0 hx1 hx2
      prog_inline; intro ab _
      cases vecs with
      | nil =>
          simp only [List.length_nil, vecVecU8ClonePhysCost, vecVecU8CloneSlotsCost, ↓reduceIte, Nat.sub_zero]; rw [ptsToUninit_24_split x0 hout24]
          prog_steps_block; prog_steps_block; prog_steps_block; simp only [matchGprList, ProofLib.V4.Tactics.val_encodeLE_w64]
          have hpack : (ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full 8#64 ∗ ptsToU64 (x0 + 16#64) .full 0#64) ⊢ RustVecVecU8Own m.Block x0 .full [] := by
            dsimp only [RustVecVecU8Own]
            refine Entails.trans ?_ (sepExists_intro (fun cap => ∃ₛ bufPtr : BitVec 64, ⌜x0.toNat + 24 ≤ 2 ^ 64 ∧ [].length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗ ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 [].length) ∗ if cap = 0 then emp else RustVecU8SliceOwn m.Block bufPtr .full [] ∗ (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * [].length)) (24 * (cap - [].length)) ∗ m.Block bufPtr (24 * cap) else emp)) 0)
            refine Entails.trans ?_ (sepExists_intro _ (8#64 : BitVec 64)); rw [pure_eq_true ⟨hout24, Nat.zero_le 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩]; simp only [↓reduceIte, sepConj_emp]; sep_cancel
          refine Entails.trans ?_ (sepConj_mono_left _ hpack); dsimp only [ptsToU64]; sep_cancel
      | cons v vs =>
          have hlt63 := max_malloc_req_lt_pow63; have hn_ne0 : (v :: vs).length ≠ 0 := by simp
          have h24_lt63 : 24 * (v :: vs).length < 2 ^ 63 := by omega
          have hn_lt63 : (v :: vs).length < 2 ^ 63 := by simp only [List.length_cons] at h24_lt63 ⊢; omega
          have hn_bv_ne0 : BitVec.ofNat 64 (v :: vs).length ≠ 0#64 := fun h => hn_ne0 (by have ht := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht)
          have h24_tn : (BitVec.ofNat 64 (24 * (v :: vs).length)).toNat = 24 * (v :: vs).length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [vecVecU8ClonePhysCost, vecVecU8CloneSlotsCost, hn_ne0, ↓reduceIte] at hpa hsa ⊢
          prog_steps_block; rw [beq_eq_false_iff_ne.mpr hn_bv_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
          prog_ext_call! hCallShim => _; prog_steps_block
          prog_ext_call! (hCallAlloc (physAvail, slotsAvail)) => outBuf
          · rw [bv_mul24_shl (v :: vs).length (by omega), h24_tn]; exact ⟨by simp [Nat.mul_add], h24Max, by decide +kernel, by simp [Nat.mul_add], by omega, by omega⟩
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨houtBufNe, houtBufAl16, _, houtBufBnd⟩ => ?_
          rw [bv_mul24_shl (v :: vs).length (by omega), h24_tn] at houtBufBnd ⊢
          prog_steps_block; rw [beq_eq_false_iff_ne.mpr houtBufNe]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
          let finalPost : List ProofLib.V4.Val → SepProp := fun rets => matchGprList 1 rets fun _ => RustVecVecU8Own m.Block x0 .full (v :: vs) ∗ RustVecU8SliceOwn srcBlock x1 dq (v :: vs) ∗ m.Heap (physAvail - (mallocPhysCost (24 * (v :: vs).length) + vecSliceClonePhysCost (v :: vs))) (slotsAvail - (mallocSlotsCost (24 * (v :: vs).length) + vecSliceCloneSlotsCost (v :: vs)))
          have hloop : ∀ (rem : List (List (BitVec 8))) (srcElemPtr outElemPtr : BitVec 64) (pa sa : Nat) (x0Val : BitVec 64) (Frame : SepProp),
              24 * rem.length ≤ MAX_MALLOC_REQ → outElemPtr.toNat + 24 * rem.length ≤ 2 ^ 64 → (∀ u ∈ rem, u.length ≤ MAX_MALLOC_REQ) → vecSliceClonePhysCost rem ≤ pa → vecSliceCloneSlotsCost rem ≤ sa →
              (∀ (x0' : BitVec 64), (ctx ∗ RustVecU8SliceOwn m.Block outElemPtr .full rem ∗ RustVecU8SliceOwn srcBlock srcElemPtr dq rem ∗ m.Heap (pa - vecSliceClonePhysCost rem) (sa - vecSliceCloneSlotsCost rem) ∗ Frame) ⊢ ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased prog ext3 {} fun o _ => onExit o) .erased ext3 {} protoAllocGrow4_l2 ab finalPost finalPost (fun o _ => onExit o) 10 [ProofLib.V4.Val.int .w64 x0', ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (v :: vs).length), ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 outBuf]) →
              (ctx ∗ ptsToUninit outElemPtr (24 * rem.length) ∗ RustVecU8SliceOwn srcBlock srcElemPtr dq rem ∗ m.Heap pa sa ∗ Frame) ⊢ ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased prog ext3 {} fun o _ => onExit o) .erased ext3 {} protoAllocGrow4_l2 ab finalPost finalPost (fun o _ => onExit o) 4 [ProofLib.V4.Val.int .w64 x0Val, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (v :: vs).length), ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 outBuf, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (24 * rem.length)), ProofLib.V4.Val.int .w64 srcElemPtr, ProofLib.V4.Val.int .w64 (outElemPtr + 16#64), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rem.length)] := by
            intro rem; induction rem with
            | nil => intro _ _ _ _ x0Val _ _ _ _ _ _ hcont; simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, Nat.sub_zero] at hcont ⊢; prog_steps_block; exact Entails.trans (by sep_cancel) (hcont x0Val)
            | cons u us ih =>
                intro srcElemPtr outElemPtr pa sa x0Val Frame h24M houtB hallM hpa' hsa' hcont
                have huMax : u.length ≤ MAX_MALLOC_REQ := hallM u (List.mem_cons_self ..); have hu63 : u.length < 2 ^ 63 := by omega
                have hu_tn : (BitVec.ofNat 64 u.length).toNat = u.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hu24_lt63 : 24 * (u :: us).length < 2 ^ 63 := by omega
                have hun_lt63 : (u :: us).length < 2 ^ 63 := by simp only [List.length_cons] at hu24_lt63 ⊢; omega
                have hun_tn : (BitVec.ofNat 64 (us.length + 1)).toNat = us.length + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hun_lt63; omega)]
                have hu24_tn : (BitVec.ofNat 64 (24 * (us.length + 1))).toNat = 24 * (us.length + 1) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hu24_lt63; omega)]
                have hu24_ne0 : BitVec.ofNat 64 (24 * (u :: us).length) ≠ 0#64 := fun h => by have ht := congrArg BitVec.toNat h; simp only [List.length_cons] at ht; rw [hu24_tn] at ht; change 24 * (us.length + 1) = 0 at ht; omega
                have hout24' : outElemPtr.toNat + 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at houtB; omega
                have hcarve : ptsToUninit outElemPtr (24 * (u :: us).length) = (ptsToUninit outElemPtr 24 ∗ ptsToUninit (outElemPtr + 24#64) (24 * us.length)) := by have := ptsToUninit_add (addr := outElemPtr) (m := 24) (n := 24 * us.length) (by simp only [List.length_cons] at houtB; omega); simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using this
                have hsub1 : BitVec.ofNat 64 (us.length + 1) - 1#64 = BitVec.ofNat 64 us.length := by
                  apply BitVec.eq_of_toNat_eq
                  have hle : 1#64 ≤ BitVec.ofNat 64 (us.length + 1) := by rw [BitVec.le_def, hun_tn]; change 1 ≤ us.length + 1; omega
                  rw [BitVec.toNat_sub_of_le hle, hun_tn]; symm; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hun_lt63; omega)]; simp
                have hsub24 : BitVec.ofNat 64 (24 * (us.length + 1)) - 24#64 = BitVec.ofNat 64 (24 * us.length) := by
                  apply BitVec.eq_of_toNat_eq
                  have hle : 24#64 ≤ BitVec.ofNat 64 (24 * (us.length + 1)) := by rw [BitVec.le_def, hu24_tn, show (24#64 : BitVec 64).toNat = 24 from rfl]; omega
                  rw [BitVec.toNat_sub_of_le hle, hu24_tn, show (24#64 : BitVec 64).toNat = 24 from rfl]; symm; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hu24_lt63; omega)]; omega
                have hx27_next : outElemPtr + 40#64 = (outElemPtr + 24#64) + 16#64 := by bv_omega
                have houtB' : (outElemPtr + 24#64).toNat + 24 * us.length ≤ 2 ^ 64 := by
                  by_cases hus0 : us = []
                  · subst hus0; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (outElemPtr + 24#64).isLt
                  · have hpos : 1 ≤ us.length := List.length_pos_iff_ne_nil.mpr hus0; rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtB; omega)]; simp only [List.length_cons] at houtB; omega
                rw [hcarve, ptsToUninit_24_split outElemPtr hout24']; conv_lhs => dsimp only [RustVecU8SliceOwn, RustVecU8Own]
                simp only [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun uCap => sepExists_elim fun uBuf => ?_
                refine Entails.trans (Q := ⌜srcElemPtr.toNat + 24 ≤ 2 ^ 64 ∧ u.length ≤ uCap ∧ uCap < 2 ^ 63 ∧ uBuf ≠ 0#64 ∧ uBuf.toNat + uCap ≤ 2 ^ 64⌝ ∗ ctx ∗ ptsToUninit outElemPtr 8 ∗ ptsToUninit (outElemPtr + 8#64) 8 ∗ ptsToUninit (outElemPtr + 16#64) 8 ∗ ptsToUninit (outElemPtr + 24#64) (24 * us.length) ∗ ptsToU64 srcElemPtr dq (BitVec.ofNat 64 uCap) ∗ ptsToU64 (srcElemPtr + 8#64) dq uBuf ∗ ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 u.length) ∗ (if uCap = 0 then emp else ptsTo uBuf dq u ∗ (if dq = .full then ptsToUninit (uBuf + BitVec.ofNat 64 u.length) (uCap - u.length) ∗ srcBlock uBuf uCap else emp)) ∗ RustVecU8SliceOwn srcBlock (srcElemPtr + 24#64) dq us ∗ m.Heap pa sa ∗ Frame) (by sep_cancel) ?_
                refine pure_sepConj_elim_left fun ⟨hsrc24, huLeCap, huCap63, huBufNe, huBufBnd⟩ => ?_
                have hpackSrc := pack_rustVecU8Own (block := srcBlock) (ptr := srcElemPtr) (bufPtr := uBuf) (dq := dq) (cap := uCap) (bs := u) ⟨hsrc24, huLeCap, huCap63, huBufNe, huBufBnd⟩
                prog_steps_block; rw [beq_eq_false_iff_ne.mpr hu24_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
                by_cases hu0 : u.length = 0
                · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0; subst hu_nil; simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                  have hpackOut := pack_rustVecU8Own (block := m.Block) (ptr := outElemPtr) (bufPtr := 1#64) (dq := .full) (cap := 0) (bs := []) ⟨hout24', Nat.zero_le 0, by decide +kernel, by decide +kernel, by decide +kernel⟩
                  simp only [↓reduceIte, List.length_nil, sepConj_emp] at hpackOut; prog_steps_block; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
                  by_cases hus0 : us.length = 0
                  · have hus_nil : us = [] := List.eq_nil_of_length_eq_zero hus0; subst hus_nil; simp only [List.length_cons, List.length_nil, Nat.zero_add, beq_self_eq_true, ↓reduceIte]
                    refine Entails.trans ?_ (hcont x0Val); simp only [RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, List.length_nil, ↓reduceIte, Nat.add_zero, Nat.sub_zero]; dsimp only [ptsToU64] at hpackOut hpackSrc ⊢; sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_cancel
                  · have husNe1 : BitVec.ofNat 64 (([] : List (BitVec 8)) :: us).length ≠ 1#64 := fun h => by have ht := congrArg BitVec.toNat h; simp only [List.length_cons] at ht; rw [hun_tn] at ht; change us.length + 1 = 1 at ht; omega
                    rw [beq_eq_false_iff_ne.mpr husNe1]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; rw [hsub1, hsub24, hx27_next]
                    refine Entails.trans ?_ (ih (srcElemPtr + 24#64) (outElemPtr + 24#64) pa sa x0Val (RustVecU8Own m.Block outElemPtr .full [] ∗ RustVecU8Own srcBlock srcElemPtr dq [] ∗ Frame) (by simp only [List.length_cons] at h24M; omega) houtB' (fun w hw => hallM w (List.mem_cons_of_mem _ hw)) (by simpa [vecSliceClonePhysCost] using hpa') (by simpa [vecSliceCloneSlotsCost] using hsa') (fun x0' => Entails.trans (by simp only [RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, List.length_nil, ↓reduceIte, Nat.zero_add]; sep_cancel) (hcont x0')))
                    dsimp only [ptsToU64] at hpackOut hpackSrc ⊢; sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_cancel
                · have hu_pos : 1 ≤ u.length := by omega
                  have huCap_ne0 : uCap ≠ 0 := by omega
                  have hu_bv_ne0 : BitVec.ofNat 64 u.length ≠ 0#64 := fun h => hu0 (by have ht := congrArg BitVec.toNat h; rwa [hu_tn] at ht)
                  simp only [huCap_ne0, ↓reduceIte] at hpackSrc ⊢; simp only [vecSliceClonePhysCost, vecSliceCloneSlotsCost, hu0, ↓reduceIte] at hpa' hsa' ⊢
                  rw [beq_eq_false_iff_ne.mpr hu_bv_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
                  let F_src_tail : SepProp := ctx ∗ ptsToUninit outElemPtr 8 ∗ ptsToUninit (outElemPtr + 8#64) 8 ∗ ptsToUninit (outElemPtr + 16#64) 8 ∗ ptsToUninit (outElemPtr + 24#64) (24 * us.length) ∗ ptsToU64 srcElemPtr dq (BitVec.ofNat 64 uCap) ∗ ptsToU64 (srcElemPtr + 8#64) dq uBuf ∗ ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 u.length) ∗ (if dq = .full then ptsToUninit (uBuf + BitVec.ofNat 64 u.length) (uCap - u.length) ∗ srcBlock uBuf uCap else emp) ∗ RustVecU8SliceOwn srcBlock (srcElemPtr + 24#64) dq us ∗ Frame
                  refine Entails.trans (Q := m.Heap pa sa ∗ ptsTo uBuf dq u ∗ F_src_tail) (by dsimp only [F_src_tail]; sep_cancel) ?_
                  prog_ext_call! hCallShim => _; prog_steps_block
                  have hpa_u : mallocPhysCost (BitVec.ofNat 64 u.length).toNat ≤ pa := by rw [hu_tn]; omega
                  have hsa_u : mallocSlotsCost (BitVec.ofNat 64 u.length).toNat ≤ sa := by rw [hu_tn]; omega
                  have hreq_lo : 1 ≤ (BitVec.ofNat 64 u.length).toNat := by rw [hu_tn]; exact hu_pos
                  have hreq_hi : (BitVec.ofNat 64 u.length).toNat ≤ MAX_MALLOC_REQ := by rw [hu_tn]; exact huMax
                  prog_ext_call! (hCallAlloc (pa, sa)) => newUBuf; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_; rw [hu_tn] at hnewBnd
                  prog_steps_block; rw [beq_eq_false_iff_ne.mpr hnewNe]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
                  prog_ext_call! (hCallMc u) => r0; rw [hu_tn]; dsimp only [F_src_tail]; prog_steps_block; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
                  have hpackOut := pack_rustVecU8Own (block := m.Block) (ptr := outElemPtr) (bufPtr := newUBuf) (dq := .full) (cap := u.length) (bs := u) ⟨hout24', Nat.le_refl _, hu63, hnewNe, hnewBnd⟩
                  simp only [hu0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hpackOut
                  by_cases hus0 : us.length = 0
                  · have hus_nil : us = [] := List.eq_nil_of_length_eq_zero hus0; subst hus_nil; simp only [List.length_cons, List.length_nil, Nat.zero_add, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
                    refine Entails.trans ?_ (hcont r0); simp only [RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, hu0, ↓reduceIte, Nat.add_zero]; dsimp only [ptsToU64] at hpackOut hpackSrc ⊢; sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_cancel
                  · have husNe1 : BitVec.ofNat 64 (u :: us).length ≠ 1#64 := fun h => by have ht := congrArg BitVec.toNat h; simp only [List.length_cons] at ht; rw [hun_tn] at ht; change us.length + 1 = 1 at ht; omega
                    rw [bne_iff_ne.mpr husNe1]; simp only [↓reduceIte, List.length_cons]; rw [hsub1, hsub24, hx27_next]
                    refine Entails.trans ?_ (ih (srcElemPtr + 24#64) (outElemPtr + 24#64) (pa - mallocPhysCost u.length) (sa - mallocSlotsCost u.length) r0 (RustVecU8Own m.Block outElemPtr .full u ∗ RustVecU8Own srcBlock srcElemPtr dq u ∗ Frame) (by simp only [List.length_cons] at h24M; omega) houtB' (fun w hw => hallM w (List.mem_cons_of_mem _ hw)) (by omega) (by omega) (fun x0' => Entails.trans (by simp only [RustVecU8SliceOwn, vecSliceClonePhysCost, vecSliceCloneSlotsCost, hu0, ↓reduceIte, Nat.sub_sub]; sep_cancel) (hcont x0')))
                    dsimp only [ptsToU64] at hpackOut hpackSrc ⊢; sep_rw [hpackOut]; sep_rw [hpackSrc]; sep_cancel
          refine Entails.trans ?_ (hloop (v :: vs) x1 outBuf (physAvail - mallocPhysCost (24 * (v :: vs).length)) (slotsAvail - mallocSlotsCost (24 * (v :: vs).length)) outBuf (ptsToUninit x0 24 ∗ m.Block outBuf (24 * (v :: vs).length)) h24Max houtBufBnd hallMax (by omega) (by omega) ?_)
          · sep_cancel
          · intro x0'; rw [Nat.sub_sub, Nat.sub_sub, ptsToUninit_24_split x0 hout24]; prog_steps_block; simp only [finalPost, matchGprList, ProofLib.V4.Tactics.val_encodeLE_w64]
            have hpack : (ptsToU64 x0 .full (BitVec.ofNat 64 (v :: vs).length) ∗ ptsToU64 (x0 + 8#64) .full outBuf ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 (v :: vs).length) ∗ RustVecU8SliceOwn m.Block outBuf .full (v :: vs) ∗ m.Block outBuf (24 * (v :: vs).length)) ⊢ RustVecVecU8Own m.Block x0 .full (v :: vs) := by
              dsimp only [RustVecVecU8Own]
              refine Entails.trans ?_ (sepExists_intro (fun cap => ∃ₛ bufPtr : BitVec 64, ⌜x0.toNat + 24 ≤ 2 ^ 64 ∧ (v :: vs).length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗ ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 (v :: vs).length) ∗ if cap = 0 then emp else RustVecU8SliceOwn m.Block bufPtr .full (v :: vs) ∗ (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (cap - (v :: vs).length)) ∗ m.Block bufPtr (24 * cap) else emp)) (v :: vs).length)
              refine Entails.trans ?_ (sepExists_intro _ outBuf); rw [pure_eq_true ⟨hout24, Nat.le_refl _, hn_lt63, h24_lt63, houtBufNe, by omega, houtBufBnd⟩]; simp only [hn_ne0, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero]; sep_cancel
            refine Entails.trans ?_ (sepConj_mono_left _ hpack); dsimp only [ptsToU64]; sep_cancel)
theorem vec_vec_u8_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (outPtr srcBufPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr vecVecU8CloneAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx
    (vecVecU8CloneSpec m.Heap m.Block srcBlock outPtr srcBufPtr dq vecs physAvail slotsAvail m.mallocStackNeed) := by rw [hsym]; exact vec_vec_u8_clone_atom_ok m srcBlock outPtr srcBufPtr dq vecs physAvail slotsAvail hpl hctx hrt hm
end LibsignalBinary.Proofs.Protocol.AllocGrow
