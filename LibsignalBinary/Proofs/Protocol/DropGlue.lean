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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5DropVecMsgKeyDecomp
import GeneratedLean.VDec.ProtoV5DropVecChainDecomp
import GeneratedLean.VDec.ProtoV5DropDecodeErrDecomp
import GeneratedLean.VDec.ProtoV5DropSessionStructDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
/-! # `libsignal-protocol` `drop_glue` Contracts (`Protocol.DropGlue`) — Reusable `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` -/
set_option autoImplicit false

public section
namespace LibsignalBinary.Proofs.Protocol.DropGlue
open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right pers_dup bupd_frame_r roDataAtomLoaded_extract_slice conditionHolds_CS_addPState)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord speTagBaseWord ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn ProstStackEntry prostStackEntryBytes prostStackBytes ProstStackBufOwn ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn isSpeStringTag isSpeCopyTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.ProtoV5DropVecMsgKeyDecomp (dropVecMsgKey_ccTable dropVecMsgKey_hints dropVecMsgKey_l2 dropVecMsgKey_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5DropVecChainDecomp (dropVecChain_ccTable dropVecChain_hints dropVecChain_l2 dropVecChain_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5DropDecodeErrDecomp (dropDecodeErr_ccTable dropDecodeErr_hints dropDecodeErr_l2 dropDecodeErr_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5DropSessionStructDecomp (dropSessionStruct_ccTable dropSessionStruct_hints dropSessionStruct_l2 dropSessionStruct_lowerSoundWith)
open LibsignalBinary.Generated.Protocol (rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyEEB1hAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainEEB1fAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId)
abbrev dropGlueVecMkAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyEEB1hAtom
abbrev dropGlueVecChainAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainEEB1fAtom
abbrev dropGlueSessionStructureAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtom
abbrev dropGlueDecodeErrorAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtom
abbrev dropGlueSpeAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom
abbrev dropGlueSpeJtAtom := libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom
/-! ## 1. Shared Deallocation, Uninit-Reclamation, & Tail-Call Helpers -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) : AbiSpec := { stackNeed := stackNeed, pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail, post := fun _ _ => heap physAvail slotsAvail }
#derive_abi_frames freeBlockNoRefundSpec
private theorem pure_eq_true {P : Prop} (h : P) : (⌜P⌝ : SepProp) = ⌜True⌝ :=
  congrArg AtomSep.pure (propext ⟨fun _ => trivial, fun _ => h⟩)
private theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]; exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa stackNeed : Nat) : AbiSpec :=
  { stackNeed := stackNeed, pre := fun rb => ∃ₛ req : Nat, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ block rb.x0 req ∗ heap pa sa, post := fun _ _ => heap pa sa }
private theorem dealloc_any_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeAnyNoRefundSpec m.Heap m.Block pa sa m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [freeAnyNoRefundSpec]; sym_open_inv
  have hcall := dealloc_no_refund_in_runtime_ctx m rb0.x0 req pa sa hpl hrt hm rb0 m.freeStackNeed hsp0 (Nat.le_refl _)
  dsimp only [freeBlockNoRefundSpec] at hcall; exact Reaches.mono_pre (by rw [pure_eq_true ⟨rfl, ‹rb0.x0 ≠ 0#64›⟩]; sep_frame) hcall
private def deallocCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (sym : SymId) (ccId : CallConvId)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 0 (pl.symAddr rustDeallocSym)
    (fun | [ptr, _, _] => ∃ₛ req : Nat, ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (dealloc_any_in_runtime_ctx m pa sa hpl hrt hm) hCc
private theorem drop_pers_move_r {A B X Y Z : SepProp} : (□ A ∗ (B ∗ ((X ∗ Y) ∗ Z))) ⊢ (X ∗ Y ∗ Z ∗ B) := by
  ipm enter as [pers _hA, [hB, [[hX, hY], hZ]]]; ipm frame!
private theorem atom_veneers_of_core {pl : LinkPlacement} {ctx : SepProp} (atom : AtomSep.ObjLink.CodeAtom) (hpl : ProtocolPlacementCore pl) : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id))
private theorem uninit_of_vec_data (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit bufPtr cap :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs))
    (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono (by rw [← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]; exact Entails.rfl)))
private theorem uninit_of_niche_tail (p w0 : BitVec 64) {tail : List (BitVec 8)} (n : Nat) (htail : tail.length + 8 = n) (hn : n ≤ 2 ^ 64 := by decide +kernel) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p n := by
  have heq : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) = ptsTo p .full (leBytes64 w0 ++ tail) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail) (by simp; omega); rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  rw [heq]; exact (show (leBytes64 w0 ++ tail).length = n by simp; omega) ▸ ptsTo_uninit_of_full p _
private theorem uninit_of_u32_pad4 (p : BitVec 64) (idx : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) ⊢ |==> ptsToUninit p 8 := by
  have heq : (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) = ptsTo p .full (leBytes32 idx ++ pad) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 idx) (bs2 := pad) (by simp [hpad]); rw [show (leBytes32 idx).length = 4 by simp] at h; exact h.symm
  have hu := ptsTo_uninit_of_full p (leBytes32 idx ++ pad); rw [show (leBytes32 idx ++ pad).length = 8 by simp [hpad]] at hu; rw [heq]; exact hu
private theorem uninit_of_u32_pad4_at (p off : BitVec 64) (idx : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    (ptsToU32 (p + off) .full idx ∗ ptsTo (p + (off + 4#64)) .full pad) ⊢ |==> ptsToUninit (p + off) 8 := by
  rw [show p + (off + 4#64) = (p + off) + 4#64 by bv_omega]; exact uninit_of_u32_pad4 (p + off) idx hpad
private theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64} {P A Q Frame : SepProp} {post : BitVec 64 → SepProp} (hperm : P ⊢ A ∗ Frame) (hstep : ReachesAt onExit pc nextPc A Q) (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)
private theorem reaches_finish_tail_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : m.freeStackNeed ≤ stackCap) (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr) (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗ ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ m.Heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq; have hdealloc := dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm; have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap; dsimp only [AbiSpec.frame, freeBlockNoRefundSpec] at hcall; rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall); intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 => pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)
private theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n) {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs)) (bupd_frame_r _ R))) hk
private theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk
private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit p 24 := by
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) = ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp); rw [show (leBytes64 w1).length = 8 by simp, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h; exact h.symm
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) = ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp); rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  rw [h16, h24]; exact (show (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 by simp) ▸ ptsTo_uninit_of_full p _
private theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2)) (bupd_frame_r _ R))) hk
private theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R) (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_); refine reaches_merge_uninit bufPtr bs.length (cap - bs.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rwa [show bs.length + (cap - bs.length) = cap by omega]
private theorem reaches_forget_niche_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {tail : List (BitVec 8)} (p w0 : BitVec 64) (n : Nat) (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) ∗ R) (htail : tail.length + 8 = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) (hn : n ≤ 2 ^ 64 := by decide) : Reaches onExit pc P post := by
  have heq : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) = ptsTo p .full (leBytes64 w0 ++ tail) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail) (by simp; omega); rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [heq]; exact Entails.rfl)) (reaches_forget_ptsTo p n Entails.rfl (by simp; omega) hk)
private theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩; have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht
private theorem ofNat64_eq_one_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 1#64) = true ↔ n = 1 := by simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h1 => h1 ▸ rfl⟩; have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, show (1#64 : BitVec 64).toNat = 1 from rfl] at ht
private theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; have htn : (BitVec.ofNat 64 n).toNat = n := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hle : 1#64 ≤ BitVec.ofNat 64 n := (by rw [BitVec.le_def, htn]; exact h1)
  rw [BitVec.toNat_sub_of_le hle, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by have htn : (BitVec.ofNat 64 cap).toNat = cap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]; omega
private theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq; have htn : (BitVec.ofNat 64 n).toNat = n := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at ht; omega
private def CsAboveX19 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb
local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX19] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | simp only [AtomSep.word64OfBytesLE_leBytes64, AtomSep.word64OfBytesLE_append_leBytes64_zero,
       AtomSep.word64OfBytesLE_append_leBytes64_eight, BitVec.sub_add_cancel]))
local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))
private theorem drop_vec_u8_wand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (G1 G2 : SepProp) [AtomSep.IPM.ElimBupd G1] [AtomSep.IPM.ElimBupd G2]
    (m : MallocngIface onExit pl) (pa sa : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hZero : ∀ F : SepProp, (ptsToU64 ptr .full 0#64 ∗ F) ⊢ G2 → (ptsToU64 ptr .full 0#64 ∗ F) ⊢ G1)
    (hPos : ∀ (cap : Nat) (bufPtr : BitVec 64) (F : SepProp), cap ≠ 0 → bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (BitVec.ofNat 64 cap == 0#64) = false → BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false →
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗ m.Heap pa sa ∗ F) ⊢ G2 →
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap pa sa ∗ F) ⊢ G1) :
    ((RustVecU8Own m.Block ptr .full bs ∗ m.Heap pa sa) ∗ (ptsToUninit ptr 24 ∗ m.Heap pa sa -∗ G2)) ⊢ G1 := by
  ipm enter as [[hV, hH], hK]; ipm ctx unfold [RustVecU8Own]
  ipm have exists cap, exists bufPtr, [pure hVP, hC, hB, hL, hBody] from hyp hV
  rcases hVP with ⟨hPtrBnd, hLenLe, hCap63, hBufNe, hBufBnd⟩
  by_cases hc0 : cap = 0
  · subst hc0; have hlen0 : bs.length = 0 := by omega
    rw [hlen0] at *; simp only [↓reduceIte] at *
    have hstep := hZero (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full 0#64 ∗ m.Heap pa sa ∗ (ptsToUninit ptr 24 ∗ m.Heap pa sa -∗ G2)) (by
      ipm enter as [hC', hB', hL', hH', hK']; ipm update hU consuming [hC', hB', hL'] by uninit_of_vecHdr24 ptr _ _ _; ipm goal apply hyp hK'; ipm frame!)
    ipm goal apply by hstep; ipm frame!
  · have hne0 : (BitVec.ofNat 64 cap == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    have hslt_f : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by rw [Bool.eq_false_iff]; intro h; exact hc0 ((slt_one_eq_true_iff hCap63).mp h)
    have hBody' : (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap else emp)) ⊢
        ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap := by simp only [hc0, ↓reduceIte]; exact Entails.rfl
    ipm have [hBytes, hTailU, hBlk] consuming hBody by hBody'
    ipm update hBufU consuming [hBytes, hTailU] by uninit_of_vec_data bufPtr cap bs hLenLe (by omega)
    have hstep := hPos cap bufPtr (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (ptsToUninit ptr 24 ∗ m.Heap pa sa -∗ G2)) hc0 hLenLe hCap63 hBufNe hBufBnd hne0 hslt_f (by
      ipm enter as [hC', hB', hH', hL', hK']; ipm update hU consuming [hC', hB', hL'] by uninit_of_vecHdr24 ptr _ _ _; ipm goal apply hyp hK'; ipm frame!)
    ipm goal apply by hstep; ipm frame!
private theorem elimBupd_matchGprList_zero (Q : SepProp) [AtomSep.IPM.ElimBupd Q] : ∀ vs : List Val, AtomSep.IPM.ElimBupd (matchGprList 0 vs fun _ => Q)
  | [] => by dsimp only [matchGprList]; infer_instance
  | _ :: _ => by dsimp only [matchGprList]; exact ⟨AtomSep.bupd_pure_elim_sep⟩
private def opsReachesBupd : List Op → Bool
  | .load _ _ :: _ | .call _ _ _ :: _ | .store _ _ _ :: _ => true
  | .pure _ _ :: rest => opsReachesBupd rest
  | _ => false
private def opsAllPure : List Op → Bool
  | [] => true
  | .pure _ _ :: rest => opsAllPure rest
  | _ => false
private theorem elimBupd_progArch_wpOps_of_reachesBupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val), opsReachesBupd ops = true → AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) ops env k)
  | .load w a :: rest, env, _ => ⟨(instElimBupdWpOpsLoad (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o) w a rest env k).elim_bupd⟩
  | .call s c a :: rest, env, _ => instElimBupdArm64WpOpsProgCall P ext cfg ab (fun o _ => onExit o) s c a rest env k
  | .store w a v :: rest, env, _ => instElimBupdArm64WpOpsStore P ext cfg ab (fun o _ => onExit o) w a v rest env k
  | .pure pop a :: rest, env, h => instElimBupdArm64WpOpsPure P ext cfg ab (fun o _ => onExit o) pop a rest env k (hRest := elimBupd_progArch_wpOps_of_reachesBupd rest _ h)
private theorem elimBupd_progArch_wpOps_of_allPure {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {k : List Val → SepProp} (hk : ∀ env, AtomSep.IPM.ElimBupd (k env)) :
    ∀ (ops : List Op) (env : List Val), opsAllPure ops = true → AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) ops env k)
  | [], env, _ => instElimBupdArm64WpOpsNil P ext cfg ab (fun o _ => onExit o) env k (hK := hk env)
  | .pure pop a :: rest, env, h => instElimBupdArm64WpOpsPure P ext cfg ab (fun o _ => onExit o) pop a rest env k (hRest := elimBupd_progArch_wpOps_of_allPure hk rest _ h)
private theorem elimBupd_progArch_wpBlock_of_reachesBupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {onExit : ProcessOutcome → Prop} {blkId : BlockId} {args : List Val}
    (h : (fn.blocks[blkId]?.map (fun b => opsReachesBupd b.ops)).getD false = true) : AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args) := by
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at h
  | some blk =>
    simp [hBlk] at h
    have hstep := wpBlockTerm_eq_step (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args
    dsimp only [wpBlockStep] at hstep; rw [hBlk] at hstep; change _ = emp ∗ _ at hstep; rw [emp_sepConj] at hstep
    exact hstep.symm ▸ elimBupd_progArch_wpOps_of_reachesBupd blk.ops args.reverse h
private theorem elimBupd_progArch_wpBlock_of_pure_condBr {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {onExit : ProcessOutcome → Prop} {blkId tb eb : BlockId} {args : List Val}
    (h : (fn.blocks[blkId]?.map (fun b => opsAllPure b.ops && match b.term with | .condBr _ t _ e _ => t == tb && e == eb | _ => false)).getD false = true)
    (hT : ∀ vs, AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o) tb vs))
    (hE : ∀ vs, AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o) eb vs)) :
    AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args) := by
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at h
  | some blk =>
    simp [hBlk, Bool.and_eq_true] at h; obtain ⟨hpure, hterm⟩ := h
    cases ht : blk.term with
    | condBr c t tArgs e eArgs =>
      simp [ht, Bool.and_eq_true, beq_iff_eq] at hterm; rcases hterm with ⟨rfl, rfl⟩
      have hk : ∀ env', AtomSep.IPM.ElimBupd (wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o)) post tailPost blk.term env') := fun env' => by
        rw [ht]; exact ⟨(instElimBupdWpTermCondBr (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ext blkId _ post tailPost c t tArgs e eArgs env' (hT := ⟨(hT _).elim_bupd⟩) (hE := ⟨(hE _).elim_bupd⟩)).elim_bupd⟩
      have hstep := wpBlockTerm_eq_step (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg fn ab post tailPost (fun o _ => onExit o) blkId args
      dsimp only [wpBlockStep] at hstep; rw [hBlk] at hstep; change _ = emp ∗ _ at hstep; rw [emp_sepConj] at hstep
      exact hstep.symm ▸ elimBupd_progArch_wpOps_of_allPure hk blk.ops args.reverse hpure
    | _ => simp [ht] at hterm
/-! ## 2. `drop_glue<Vec<chain::MessageKey>>` (`dropGlueVecMkAtom`) -/
@[expose] def dropGlueVecMkSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = hdrPtr⌝ ∗ VecProtoMessageKeyOwn block hdrPtr .full mks ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit hdrPtr 24 ∗ heap physAvail slotsAvail
#derive_abi_frames dropGlueVecMkSpec
theorem drop_glue_vec_message_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueVecMkAtom.id) ctx (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueVecMkAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cDealloc := deallocCallee (ccTable := dropVecMsgKey_ccTable) m physAvail slotsAvail hpl hrt hm 0 1
  refine AtomSep.AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_midFn_ext 99 0 1 0 dropVecMsgKey_l2 [cDealloc] (48 + m.freeStackNeed)
    (fun | [x0] => ⌜x0 = hdrPtr⌝ ∗ VecProtoMessageKeyOwn m.Block hdrPtr .full mks ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit hdrPtr 24 ∗ m.Heap physAvail slotsAvail)) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls => dropVecMsgKey_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed
      (fun d => Arm64ExtCallee.stackOf 99 (48 + m.freeStackNeed) [cDealloc] d.sym) hcode (atom_veneers_of_core dropGlueVecMkAtom hpl)
      (by intro d hd; simp only [dropVecMsgKey_hints, List.mem_singleton] at hd; subst hd; dsimp only [cDealloc, deallocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, freeAnyNoRefundSpec]; exact Nat.le_refl _)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp only [dropVecMsgKey_hints, List.mem_singleton] at hd; subst hd; refine ⟨rfl, rfl, ?_⟩; dsimp only [cDealloc, deallocCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]; simp only [beq_self_eq_true, ↓reduceIte, LinkPlacement.resolveTarget_sym_zero])))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        prog_inline; intro ab _; dsimp only []
        let post : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit hdrPtr 24 ∗ m.Heap physAvail slotsAvail)
        let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased (Arm64ExtCallee.progOf 99 0 dropVecMsgKey_l2 (FrameChunksAbLayout dropVecMsgKey_hints.frameSize dropVecMsgKey_hints.chunks)) (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueVecMkAtom.id) [cDealloc]) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueVecMkAtom.id) [cDealloc]) { tlsBase := 0#64 } dropVecMsgKey_l2 ab post post (fun o _ => onExit o)
        have hPostBupd : ∀ vs, AtomSep.IPM.ElimBupd (post vs) := elimBupd_matchGprList_zero _
        have hBupd3 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 3 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd5 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 5 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd7 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 7 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd9 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 9 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd2 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 2 vs) := fun _ => elimBupd_progArch_wpBlock_of_pure_condBr (tb := 11) (eb := 3) (by decide +kernel) (fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)) hBupd3
        ipm enter as [pers hCtx, pure hx0, hVec, hHeap]; subst hx0; ipm ctx unfold [VecProtoMessageKeyOwn]
        ipm have exists cap, exists bufPtr, [pure hVP, hCap, hBuf, hLen, hBody] from hyp hVec
        rcases hVP with ⟨hx0Bnd, hLenLe, hCap63, h104Cap63, hBufNe, hBufAl, hBufBnd⟩
        have hBlock11 : (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 mks.length) ∗ (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗ m.Heap physAvail slotsAvail) ⊢ wpBlk 11 [Val.int .w64 bufPtr, Val.int .w64 x0] := by
          ipm enter as [hC, hB, hL, hRest, hH]
          by_cases hc0 : cap = 0
          · subst hc0; simp only [↓reduceIte]; v5_ipm_do prog_steps_block
            ipm update hHdrU consuming [hC, hB, hL] by uninit_of_vecHdr24 x0 _ _ _
            v5_ipm_do prog_enter
            dsimp only [wpOps, wpTerm, envGetList, List.map, post, matchGprList]; ipm update intro; ipm frame!
          · have hne0 : (BitVec.ofNat 64 cap == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
            simp only [hc0, ↓reduceIte]; ipm have [hBufU, hBlk] from hyp hRest
            v5_ipm_do prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; v5_ipm_do prog_steps_block
            ipm update hHdrU consuming [hC, hB, hL] by uninit_of_vecHdr24 x0 _ _ _
            ipm exit; refine Entails.trans (Q := ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap) ∗ m.Heap physAvail slotsAvail ∗ ptsToUninit x0 24) (by sep_cancel) ?_
            prog_ext_call! => _; dsimp only [post, matchGprList]; exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _)
        have hElem : ∀ (mk : ProtoMessageKeyData) (rem elemPtr : BitVec 64), (ProtoMessageKeyOwn m.Block elemPtr .full mk ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit elemPtr 104 ∗ m.Heap physAvail slotsAvail -∗ wpBlk 2 [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 rem, Val.int .w64 (elemPtr + 48#64)])) ⊢ wpBlk 3 [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 rem, Val.int .w64 (elemPtr + 48#64)] := by
          intro mk rem elemPtr; let args := [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 rem, Val.int .w64 (elemPtr + 48#64)]
          ipm enter as [hMk, hH, hK]; ipm ctx unfold [ProtoMessageKeyOwn]
          ipm have exists pad, [pure hPad, hF0, hF1, hF2, hF3, hIdx, hPadPts] from hyp hMk
          ipm goal apply by (drop_vec_u8_wand (wpBlk 3 args) (wpBlk 5 args) m physAvail slotsAvail elemPtr mk.cipherKey (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hF0, hH]; ipm intro [hU0, hH]
          ipm goal apply by (drop_vec_u8_wand (wpBlk 5 args) (wpBlk 7 args) m physAvail slotsAvail (elemPtr + 24#64) mk.macKey (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hF1, hH]; ipm intro [hU1, hH]
          ipm goal apply by (drop_vec_u8_wand (wpBlk 7 args) (wpBlk 9 args) m physAvail slotsAvail (elemPtr + 48#64) mk.iv (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hF2, hH]; ipm intro [hU2, hH]
          ipm goal apply by (drop_vec_u8_wand (wpBlk 9 args) (wpBlk 2 args) m physAvail slotsAvail (elemPtr + 72#64) mk.seed (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hF3, hH]; ipm intro [hU3, hH]
          ipm update hU4 consuming [hIdx, hPadPts] by uninit_of_u32_pad4_at elemPtr 96#64 mk.index hPad.2
          ipm have hU01 := combine [hU0, hU1]; ipm have hU02 := combine [hU01, hU2]; ipm have hU03 := combine [hU02, hU3]; ipm have hUAll := combine [hU03, hU4]
          ipm goal apply hyp hK; ipm frame!
        have hLoop : ∀ (rest : List ProtoMessageKeyData) (mk : ProtoMessageKeyData) (elemPtr : BitVec 64), (mk :: rest).length < 2 ^ 63 → elemPtr.toNat + 104 * (mk :: rest).length ≤ 2 ^ 64 →
            (ProtoMessageKeySliceOwn m.Block elemPtr .full (mk :: rest) ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit elemPtr (104 * (mk :: rest).length) ∗ m.Heap physAvail slotsAvail -∗ wpBlk 11 [Val.int .w64 bufPtr, Val.int .w64 x0])) ⊢
            wpBlk 3 [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 (mk :: rest).length), Val.int .w64 (elemPtr + 48#64)] := by
          intro rest; induction rest with
          | nil =>
            intro mk elemPtr _ _; ipm enter as [hSlice, hH, hK]; ipm ctx unfold [ProtoMessageKeySliceOwn]; ipm have [hMk, hEmp] from hyp hSlice
            ipm goal apply by (hElem mk (BitVec.ofNat 64 1) elemPtr); ipm frame [hMk, hH]; ipm intro [hUOne, hH]
            v5_ipm_do prog_steps_block
            ipm goal apply hyp hK; ipm frame!
          | cons mk2 rest2 ih =>
            intro mk elemPtr hlen hbnd; ipm enter as [hSlice, hH, hK]
            have hUnfold : ProtoMessageKeySliceOwn m.Block elemPtr .full (mk :: mk2 :: rest2) ⊢ ProtoMessageKeyOwn m.Block elemPtr .full mk ∗ ProtoMessageKeySliceOwn m.Block (elemPtr + 104#64) .full (mk2 :: rest2) := Entails.rfl
            ipm have [hMk, hRestSlice] consuming hSlice by hUnfold; let lenN := (mk :: mk2 :: rest2).length
            ipm goal apply by (hElem mk (BitVec.ofNat 64 lenN) elemPtr); ipm frame [hMk, hH]; ipm intro [hUOne, hH]
            v5_ipm_do prog_steps_block
            have hsub : BitVec.ofNat 64 lenN - 1#64 = BitVec.ofNat 64 (mk2 :: rest2).length := by simpa [lenN, List.length_cons] using ofNat64_sub_one (n := lenN) (by simp [lenN]) hlen
            have hne1 : (BitVec.ofNat 64 lenN == 1#64) = false := by rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_one_iff (by omega)).mp hz; simp only [lenN, List.length_cons] at this; omega
            rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte, hsub]; rw [show elemPtr + 152#64 = (elemPtr + 104#64) + 48#64 by bv_omega]
            have hbnd' : (elemPtr + 104#64).toNat + 104 * (mk2 :: rest2).length ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]; simp only [List.length_cons] at hbnd ⊢; omega
            ipm goal apply by (ih mk2 (elemPtr + 104#64) (by simp only [List.length_cons] at hlen ⊢; omega) hbnd'); ipm frame [hRestSlice, hH]; ipm intro [hURest, hH]
            ipm have hUAll := combine [hUOne, hURest]
            have hmul : ptsToUninit elemPtr (104 + 104 * (mk2 :: rest2).length) ⊢ ptsToUninit elemPtr (104 * (mk :: mk2 :: rest2).length) :=
              Entails.of_eq (congrArg (ptsToUninit elemPtr) (by simp only [List.length_cons]; omega))
            ipm have hUAll' consuming hUAll by hmul; ipm goal apply hyp hK; ipm frame!
        cases mks with
        | nil =>
          have hBodyNil : (if cap = 0 then emp else ProtoMessageKeySliceOwn m.Block bufPtr .full [] ∗ (if Dfrac.full = Dfrac.full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ([] : List ProtoMessageKeyData).length)) (104 * (cap - ([] : List ProtoMessageKeyData).length)) ∗ m.Block bufPtr (104 * cap) else emp)) ⊢ (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) := by
            by_cases hc : cap = 0 <;> simp [hc, ProtoMessageKeySliceOwn, emp_sepConj] <;> exact Entails.rfl
          ipm have hBody' consuming hBody by hBodyNil
          v5_ipm_do prog_steps_block
          ipm goal apply by hBlock11; ipm frame!
        | cons mk rest =>
          have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hLenLe; omega
          simp only [hc_ne, ↓reduceIte] at *; ipm have [hSlice, hTailU, hBlk] from hyp hBody
          v5_ipm_do prog_steps_block
          have hlen_ne0 : (BitVec.ofNat 64 (mk :: rest).length == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; simp at this
          rw [hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          ipm goal apply by (hLoop rest mk bufPtr (by omega) (by omega)); ipm frame [hSlice, hHeap]; ipm intro [hUSlice, hHeap]
          ipm have hUAll := combine [hUSlice, hTailU]
          have hsum : ptsToUninit bufPtr (104 * (mk :: rest).length + 104 * (cap - (mk :: rest).length)) ⊢ ptsToUninit bufPtr (104 * cap) :=
            Entails.of_eq (congrArg (ptsToUninit bufPtr) (by rw [← Nat.mul_add, Nat.add_sub_of_le hLenLe]))
          ipm have hUAll' consuming hUAll by hsum; ipm goal apply by hBlock11; ipm frame!)
    (hEntryCc := by decide +kernel)
    (hNodup := by dsimp only [cDealloc, deallocCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [cDealloc, deallocCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
theorem drop_glue_vec_message_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueVecMkAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_vec_message_key_atom_ok m hdrPtr mks physAvail slotsAvail hpl hctx hrt hm
private def dropVecMkAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 48 + freeStackNeed, pre := fun rb => ∃ₛ mks : List ProtoMessageKeyData, VecProtoMessageKeyOwn block rb.x0 .full mks ∗ heap pa sa, post := fun rb _ => ptsToUninit rb.x0 24 ∗ heap pa sa }
private theorem drop_vec_mk_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropGlueVecMkAtom.id) ctx (dropVecMkAnySpec m.Heap m.Block pa sa m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropVecMkAnySpec]; sym_open_inv
  have hcall := drop_glue_vec_message_key_atom_ok m rb0.x0 mks pa sa hpl hctx hrt hm rb0 (48 + m.freeStackNeed) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueVecMkSpec] at hcall; exact Reaches.mono_pre (by rw [pure_eq_true rfl]; sep_frame) hcall
private def dropVecMkCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (sym : SymId) (ccId : CallConvId)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 1 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 1 0 (pl.atomAddr dropGlueVecMkAtom.id)
    (fun | [x0] => ∃ₛ mks : List ProtoMessageKeyData, VecProtoMessageKeyOwn m.Block x0 .full mks ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun | [x0], _ => ptsToUninit x0 24 ∗ m.Heap pa sa | _, _ => ⌜False⌝) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (drop_vec_mk_any_ok m pa sa hpl hctx hrt hm) hCc
/-! ## 3. `drop_glue<Vec<Chain>>` (`dropGlueVecChainAtom`) -/
@[expose] def dropGlueVecChainSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = hdrPtr⌝ ∗ VecProtoChainOwn block hdrPtr .full chs ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit hdrPtr 24 ∗ heap physAvail slotsAvail
#derive_abi_frames dropGlueVecChainSpec
theorem drop_glue_vec_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueVecChainAtom.id) ctx (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueVecChainAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cDropMk := dropVecMkCallee (ccTable := dropVecChain_ccTable) m physAvail slotsAvail hpl hctx hrt hm 0 1
  let cDealloc := deallocCallee (ccTable := dropVecChain_ccTable) m physAvail slotsAvail hpl hrt hm 1 2
  refine AtomSep.AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_midFn_ext 99 0 1 0 dropVecChain_l2 [cDropMk, cDealloc] (48 + (48 + m.freeStackNeed))
    (fun | [x0] => ⌜x0 = hdrPtr⌝ ∗ VecProtoChainOwn m.Block hdrPtr .full chs ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit hdrPtr 24 ∗ m.Heap physAvail slotsAvail)) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls => dropVecChain_lowerSoundWith onExit pl ctx envCtx (48 + m.freeStackNeed)
      (fun d => Arm64ExtCallee.stackOf 99 (48 + (48 + m.freeStackNeed)) [cDropMk, cDealloc] d.sym) hcode (atom_veneers_of_core dropGlueVecChainAtom hpl)
      (by intro d hd; simp only [dropVecChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> dsimp only [cDropMk, cDealloc, dropVecMkCallee, deallocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, dropVecMkAnySpec, freeAnyNoRefundSpec, List.foldr] <;> simp)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd; simp only [dropVecChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl
        · refine ⟨rfl, rfl, ?_⟩; dsimp only [cDropMk, cDealloc, dropVecMkCallee, deallocCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, dropGlueVecMkAtom]; simp; rfl
        · refine ⟨rfl, rfl, ?_⟩; dsimp only [cDropMk, cDealloc, dropVecMkCallee, deallocCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]; simp)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        prog_inline; intro ab _; dsimp only []
        let post : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit hdrPtr 24 ∗ m.Heap physAvail slotsAvail)
        let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased (Arm64ExtCallee.progOf 99 0 dropVecChain_l2 (FrameChunksAbLayout dropVecChain_hints.frameSize dropVecChain_hints.chunks)) (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueVecChainAtom.id) [cDropMk, cDealloc]) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueVecChainAtom.id) [cDropMk, cDealloc]) { tlsBase := 0#64 } dropVecChain_l2 ab post post (fun o _ => onExit o)
        have hPostBupd : ∀ vs, AtomSep.IPM.ElimBupd (post vs) := elimBupd_matchGprList_zero _
        have hBupd3 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 3 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd5 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 5 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd7 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 7 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd2 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 2 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        ipm enter as [pers hCtx, pure hx0, hVec, hHeap]; subst hx0; ipm ctx unfold [VecProtoChainOwn]
        ipm have exists cap, exists bufPtr, [pure hVP, hCap, hBuf, hLen, hBody] from hyp hVec
        rcases hVP with ⟨hx0Bnd, hLenLe, hCap63, h104Cap63, hBufNe, hBufAl, hBufBnd⟩
        have hBlock9 : (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗ m.Heap physAvail slotsAvail) ⊢ wpBlk 9 [Val.int .w64 bufPtr, Val.int .w64 x0] := by
          ipm enter as [hC, hB, hL, hRest, hH]
          by_cases hc0 : cap = 0
          · subst hc0; simp only [↓reduceIte]; v5_ipm_do prog_steps_block
            ipm update hHdrU consuming [hC, hB, hL] by uninit_of_vecHdr24 x0 _ _ _
            v5_ipm_do prog_enter
            dsimp only [wpOps, wpTerm, envGetList, List.map, post, matchGprList]; ipm update intro; ipm frame!
          · have hne0 : (BitVec.ofNat 64 cap == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
            simp only [hc0, ↓reduceIte]; ipm have [hBufU, hBlk] from hyp hRest
            v5_ipm_do prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; v5_ipm_do prog_steps_block
            ipm update hHdrU consuming [hC, hB, hL] by uninit_of_vecHdr24 x0 _ _ _
            ipm exit; refine Entails.trans (Q := ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap) ∗ m.Heap physAvail slotsAvail ∗ ptsToUninit x0 24) (by sep_cancel) ?_
            prog_ext_call! => _; dsimp only [post, matchGprList]; exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _)
        have hElem : ∀ (ch : ProtoChainData) (rem elemPtr : BitVec 64), (ProtoChainOwn m.Block elemPtr .full ch ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit elemPtr 48 ∗ VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full ch.messageKeys ∗ ptsToUninit (elemPtr + 72#64) 32 ∗ m.Heap physAvail slotsAvail -∗ wpBlk 2 [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 rem, Val.int .w64 (elemPtr + 48#64)])) ⊢ wpBlk 3 [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 rem, Val.int .w64 (elemPtr + 48#64)] := by
          intro ch rem elemPtr; let args := [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 rem, Val.int .w64 (elemPtr + 48#64)]
          ipm enter as [hCh, hH, hK]; ipm ctx unfold [ProtoChainOwn]; ipm have [pure hChBnd, hF0, hF1, hMkVec, hCk] from hyp hCh
          ipm goal apply by (drop_vec_u8_wand (wpBlk 3 args) (wpBlk 5 args) m physAvail slotsAvail elemPtr ch.senderRatchetKey (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hF0, hH]; ipm intro [hU0, hH]
          ipm goal apply by (drop_vec_u8_wand (wpBlk 5 args) (wpBlk 7 args) m physAvail slotsAvail (elemPtr + 24#64) ch.senderRatchetKeyPrivate (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hF1, hH]; ipm intro [hU1, hH]; ipm have hU01 := combine [hU0, hU1]
          cases hck : ch.chainKey with
          | none =>
            rw [hck] at *; ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists tail, [pure hTailP, hNiche, hTail] from hyp hCk
            v5_ipm_do prog_steps_block; simp only [show vecNoneNicheWord.slt 1#64 = true by decide +kernel, ↓reduceIte]
            ipm update hU3 consuming [hNiche, hTail] by uninit_of_niche_tail (tail := tail) (elemPtr + 72#64) vecNoneNicheWord 32 (by have := hTailP.2; omega)
            ipm goal apply hyp hK; ipm frame!
          | some ck =>
            rw [hck] at *; ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists pad, [pure hPadP, hKeyVec, hIdx, hPadPts] from hyp hCk
            ipm goal apply by (drop_vec_u8_wand (wpBlk 7 args) (wpBlk 2 args) m physAvail slotsAvail (elemPtr + 72#64) ck.key (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ _ hslt_f hk => by prog_steps_block; rw [hslt_f]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
            ipm frame [hKeyVec, hH]; ipm intro [hUKey, hH]
            ipm update hUIdx consuming [hIdx, hPadPts] by uninit_of_u32_pad4_at (elemPtr + 72#64) 24#64 ck.index hPadP.2
            ipm have hU3 := combine [hUKey, hUIdx]; ipm goal apply hyp hK; ipm frame!
        have hLoop : ∀ (rest : List ProtoChainData) (ch : ProtoChainData) (elemPtr : BitVec 64), (ch :: rest).length < 2 ^ 63 → elemPtr.toNat + 104 * (ch :: rest).length ≤ 2 ^ 64 →
            (ProtoChainSliceOwn m.Block elemPtr .full (ch :: rest) ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit elemPtr (104 * (ch :: rest).length) ∗ m.Heap physAvail slotsAvail -∗ wpBlk 9 [Val.int .w64 bufPtr, Val.int .w64 x0])) ⊢
            wpBlk 3 [Val.int .w64 bufPtr, Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 (ch :: rest).length), Val.int .w64 (elemPtr + 48#64)] := by
          intro rest; induction rest with
          | nil =>
            intro ch elemPtr _ _; ipm enter as [hSlice, hH, hK]; ipm ctx unfold [ProtoChainSliceOwn]; ipm have [hCh, hEmp] from hyp hSlice
            ipm goal apply by (hElem ch (BitVec.ofNat 64 1) elemPtr); ipm frame [hCh, hH]; ipm intro [hU01, hMkVec, hU3, hH]
            v5_ipm_do prog_steps_block
            v5_ipm_do (prog_ext_call! => _)
            ipm have hU02 := combine [hU01, H]; ipm have hUOne := combine [hU02, hU3]
            v5_ipm_do prog_steps_block
            ipm goal apply hyp hK; ipm frame!
          | cons ch2 rest2 ih =>
            intro ch elemPtr hlen hbnd; ipm enter as [hSlice, hH, hK]
            have hUnfold : ProtoChainSliceOwn m.Block elemPtr .full (ch :: ch2 :: rest2) ⊢ ProtoChainOwn m.Block elemPtr .full ch ∗ ProtoChainSliceOwn m.Block (elemPtr + 104#64) .full (ch2 :: rest2) := Entails.rfl
            ipm have [hCh, hRestSlice] consuming hSlice by hUnfold; let lenN := (ch :: ch2 :: rest2).length
            ipm goal apply by (hElem ch (BitVec.ofNat 64 lenN) elemPtr); ipm frame [hCh, hH]; ipm intro [hU01, hMkVec, hU3, hH]
            v5_ipm_do prog_steps_block
            v5_ipm_do (prog_ext_call! => _)
            ipm have hU02 := combine [hU01, H]; ipm have hUOne := combine [hU02, hU3]
            v5_ipm_do prog_steps_block
            have hsub : BitVec.ofNat 64 lenN - 1#64 = BitVec.ofNat 64 (ch2 :: rest2).length := by simpa [lenN, List.length_cons] using ofNat64_sub_one (n := lenN) (by simp [lenN]) hlen
            have hne1 : (BitVec.ofNat 64 lenN == 1#64) = false := by rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_one_iff (by omega)).mp hz; simp only [lenN, List.length_cons] at this; omega
            rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte, hsub]; rw [show elemPtr + 152#64 = (elemPtr + 104#64) + 48#64 by bv_omega]
            have hbnd' : (elemPtr + 104#64).toNat + 104 * (ch2 :: rest2).length ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]; simp only [List.length_cons] at hbnd ⊢; omega
            ipm goal apply by (ih ch2 (elemPtr + 104#64) (by simp only [List.length_cons] at hlen ⊢; omega) hbnd'); ipm frame [hRestSlice, hH]; ipm intro [hURest, hH]
            ipm have hUAll := combine [hUOne, hURest]
            have hmul : ptsToUninit elemPtr (104 + 104 * (ch2 :: rest2).length) ⊢ ptsToUninit elemPtr (104 * (ch :: ch2 :: rest2).length) :=
              Entails.of_eq (congrArg (ptsToUninit elemPtr) (by simp only [List.length_cons]; omega))
            ipm have hUAll' consuming hUAll by hmul; ipm goal apply hyp hK; ipm frame!
        cases chs with
        | nil =>
          have hBodyNil : (if cap = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full [] ∗ (if Dfrac.full = Dfrac.full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ([] : List ProtoChainData).length)) (104 * (cap - ([] : List ProtoChainData).length)) ∗ m.Block bufPtr (104 * cap) else emp)) ⊢ (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) := by
            by_cases hc : cap = 0 <;> simp [hc, ProtoChainSliceOwn, emp_sepConj] <;> exact Entails.rfl
          ipm have hBody' consuming hBody by hBodyNil
          v5_ipm_do prog_steps_block
          ipm goal apply by hBlock9; ipm frame!
        | cons ch rest =>
          have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hLenLe; omega
          simp only [hc_ne, ↓reduceIte] at *; ipm have [hSlice, hTailU, hBlk] from hyp hBody
          v5_ipm_do prog_steps_block
          have hlen_ne0 : (BitVec.ofNat 64 (ch :: rest).length == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; simp at this
          rw [hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          ipm goal apply by (hLoop rest ch bufPtr (by omega) (by omega)); ipm frame [hSlice, hHeap]; ipm intro [hUSlice, hHeap]
          ipm have hUAll := combine [hUSlice, hTailU]
          have hsum : ptsToUninit bufPtr (104 * (ch :: rest).length + 104 * (cap - (ch :: rest).length)) ⊢ ptsToUninit bufPtr (104 * cap) :=
            Entails.of_eq (congrArg (ptsToUninit bufPtr) (by rw [← Nat.mul_add, Nat.add_sub_of_le hLenLe]))
          ipm have hUAll' consuming hUAll by hsum; ipm goal apply by hBlock9; ipm frame!)
    (hEntryCc := by decide +kernel) (hStack := by dsimp only [dropGlueVecChainSpec]; omega)
    (hNodup := by dsimp only [cDropMk, cDealloc, dropVecMkCallee, deallocCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [cDropMk, cDealloc, dropVecMkCallee, deallocCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
theorem drop_glue_vec_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueVecChainAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_vec_chain_atom_ok m hdrPtr chs physAvail slotsAvail hpl hctx hrt hm
private def dropVecChainAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 96 + freeStackNeed, pre := fun rb => ∃ₛ chs : List ProtoChainData, VecProtoChainOwn block rb.x0 .full chs ∗ heap pa sa, post := fun rb _ => ptsToUninit rb.x0 24 ∗ heap pa sa }
private theorem drop_vec_chain_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropGlueVecChainAtom.id) ctx (dropVecChainAnySpec m.Heap m.Block pa sa m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropVecChainAnySpec]; sym_open_inv
  have hcall := drop_glue_vec_chain_atom_ok m rb0.x0 chs pa sa hpl hctx hrt hm rb0 (96 + m.freeStackNeed) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueVecChainSpec] at hcall; exact Reaches.mono_pre (by rw [pure_eq_true rfl]; sep_frame) hcall
private def dropVecChainCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (sym : SymId) (ccId : CallConvId)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 1 0 0 0 false) := by decide +kernel) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 1 0 (pl.atomAddr dropGlueVecChainAtom.id)
    (fun | [x0] => ∃ₛ chs : List ProtoChainData, VecProtoChainOwn m.Block x0 .full chs ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun | [x0], _ => ptsToUninit x0 24 ∗ m.Heap pa sa | _, _ => ⌜False⌝) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (drop_vec_chain_any_ok m pa sa hpl hctx hrt hm) hCc
/-! ## 4. `drop_glue<SessionStructure>` (`dropGlueSessionStructureAtom`, 344B) -/
@[expose] def dropGlueSessionStructureSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 128 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 344 ∗ heap physAvail slotsAvail
#derive_abi_frames dropGlueSessionStructureSpec
private theorem uninit_of_ppk_tail_none (p : BitVec 64) {padId padEnd : List (BitVec 8)} (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) (hpad4 : padId.length = 4) :
    (ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId ∗ ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢ |==> ptsToUninit (p + 24#64) 24 := by
  have h1 : (ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) = ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd) := by
    have h := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 spkId) (bs2 := padEnd) (by simp [hpadEnd]); rw [show (leBytes32 spkId).length = 4 by simp, show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToU64 (p + 32#64) .full ts ∗ ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd)) = ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) := by
    have h := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 ts) (bs2 := leBytes32 spkId ++ padEnd) (by simp [hpadEnd]); rw [show (leBytes64 ts).length = 8 by simp, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsTo (p + 28#64) .full padId ∗ ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) = ptsTo (p + 28#64) .full (padId ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) := by
    have h := ptsTo_append (addr := p + 28#64) (dq := .full) (bs1 := padId) (bs2 := leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) (by simp [hpad4, hpadEnd]); rw [show padId.length = 4 by exact hpad4, show (p + 28#64) + 4#64 = p + 32#64 by bv_omega] at h; exact h.symm
  have h4 : (ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full (padId ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)))) = ptsTo (p + 24#64) .full (leBytes32 0#32 ++ (padId ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)))) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := padId ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) (by simp [hpad4, hpadEnd]); rw [show (leBytes32 0#32).length = 4 by simp, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega] at h; exact h.symm
  rw [h1, h2, h3, h4]; exact (show (leBytes32 0#32 ++ (padId ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)))).length = 24 by simp [hpad4, hpadEnd]) ▸ ptsTo_uninit_of_full (p + 24#64) _
private theorem uninit_of_ppk_tail_some (p : BitVec 64) (id : BitVec 32) {padEnd : List (BitVec 8)} (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) :
    (ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id ∗ ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢ |==> ptsToUninit (p + 24#64) 24 := by
  have h1 : (ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) = ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd) := by
    have h := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 spkId) (bs2 := padEnd) (by simp [hpadEnd]); rw [show (leBytes32 spkId).length = 4 by simp, show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToU64 (p + 32#64) .full ts ∗ ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd)) = ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) := by
    have h := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 ts) (bs2 := leBytes32 spkId ++ padEnd) (by simp [hpadEnd]); rw [show (leBytes64 ts).length = 8 by simp, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsToU32 (p + 28#64) .full id ∗ ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) = ptsTo (p + 28#64) .full (leBytes32 id ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) := by
    have h := ptsTo_append (addr := p + 28#64) (dq := .full) (bs1 := leBytes32 id) (bs2 := leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) (by simp [hpadEnd]); rw [show (leBytes32 id).length = 4 by simp, show (p + 28#64) + 4#64 = p + 32#64 by bv_omega] at h; exact h.symm
  have h4 : (ptsToU32 (p + 24#64) .full 1#32 ∗ ptsTo (p + 28#64) .full (leBytes32 id ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)))) = ptsTo (p + 24#64) .full (leBytes32 1#32 ++ (leBytes32 id ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)))) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) (by simp [hpadEnd]); rw [show (leBytes32 1#32).length = 4 by simp, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega] at h; exact h.symm
  rw [h1, h2, h3, h4]; exact (show (leBytes32 1#32 ++ (leBytes32 id ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)))).length = 24 by simp [hpadEnd]) ▸ ptsTo_uninit_of_full (p + 24#64) _
private theorem uninit_of_four_u32_at (p off : BitVec 64) (v0 v1 v2 v3 : BitVec 32) :
    (ptsToU32 (p + off) .full v0 ∗ ptsToU32 (p + (off + 4#64)) .full v1 ∗ ptsToU32 (p + (off + 8#64)) .full v2 ∗ ptsToU32 (p + (off + 12#64)) .full v3) ⊢ |==> ptsToUninit (p + off) 16 := by
  rw [show p + (off + 4#64) = (p + off) + 4#64 by bv_omega, show p + (off + 8#64) = (p + off) + 8#64 by bv_omega, show p + (off + 12#64) = (p + off) + 12#64 by bv_omega]
  have ha : (ptsToU32 ((p + off) + 8#64) .full v2 ∗ ptsToU32 ((p + off) + 12#64) .full v3) = ptsTo ((p + off) + 8#64) .full (leBytes32 v2 ++ leBytes32 v3) := by
    have h := ptsTo_append (addr := (p + off) + 8#64) (dq := .full) (bs1 := leBytes32 v2) (bs2 := leBytes32 v3) (by simp); rw [show (leBytes32 v2).length = 4 by simp, show ((p + off) + 8#64) + 4#64 = (p + off) + 12#64 by bv_omega] at h; exact h.symm
  have hb : (ptsToU32 ((p + off) + 4#64) .full v1 ∗ ptsTo ((p + off) + 8#64) .full (leBytes32 v2 ++ leBytes32 v3)) = ptsTo ((p + off) + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) := by
    have h := ptsTo_append (addr := (p + off) + 4#64) (dq := .full) (bs1 := leBytes32 v1) (bs2 := leBytes32 v2 ++ leBytes32 v3) (by simp); rw [show (leBytes32 v1).length = 4 by simp, show ((p + off) + 4#64) + 4#64 = (p + off) + 8#64 by bv_omega] at h; exact h.symm
  have hc : (ptsToU32 (p + off) .full v0 ∗ ptsTo ((p + off) + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) = ptsTo (p + off) .full (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) := by
    have h := ptsTo_append (addr := p + off) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) (by simp); rw [show (leBytes32 v0).length = 4 by simp] at h; exact h.symm
  rw [ha, hb, hc]; exact (show (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))).length = 16 by simp) ▸ ptsTo_uninit_of_full (p + off) _
theorem drop_glue_session_structure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueSessionStructureAtom.id) ctx (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSessionStructureAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cDealloc := deallocCallee (ccTable := dropSessionStruct_ccTable) m physAvail slotsAvail hpl hrt hm 0 1
  let cDropMk := dropVecMkCallee (ccTable := dropSessionStruct_ccTable) m physAvail slotsAvail hpl hctx hrt hm 1 2
  let cDropCh := dropVecChainCallee (ccTable := dropSessionStruct_ccTable) m physAvail slotsAvail hpl hctx hrt hm 2 2
  refine AtomSep.AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_midFn_ext 99 0 1 0 dropSessionStruct_l2 [cDealloc, cDropMk, cDropCh] (32 + (96 + m.freeStackNeed))
    (fun | [x0] => ⌜x0 = selfPtr⌝ ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 344 ∗ m.Heap physAvail slotsAvail)) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls => dropSessionStruct_lowerSoundWith onExit pl ctx envCtx (96 + m.freeStackNeed)
      (fun d => Arm64ExtCallee.stackOf 99 (32 + (96 + m.freeStackNeed)) [cDealloc, cDropMk, cDropCh] d.sym) hcode (atom_veneers_of_core dropGlueSessionStructureAtom hpl)
      (by intro d hd; simp only [dropSessionStruct_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> dsimp only [cDealloc, cDropMk, cDropCh, deallocCallee, dropVecMkCallee, dropVecChainCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, freeAnyNoRefundSpec, dropVecMkAnySpec, dropVecChainAnySpec, List.foldr] <;> simp)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
        intro d hd; simp only [dropSessionStruct_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl
        · refine ⟨rfl, rfl, ?_⟩; dsimp only [cDealloc, cDropMk, cDropCh, deallocCallee, dropVecMkCallee, dropVecChainCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]; simp
        · refine ⟨rfl, rfl, ?_⟩; dsimp only [cDealloc, cDropMk, cDropCh, deallocCallee, dropVecMkCallee, dropVecChainCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, dropGlueVecMkAtom]; simp; rfl
        · refine ⟨rfl, rfl, ?_⟩; dsimp only [cDealloc, cDropMk, cDropCh, deallocCallee, dropVecMkCallee, dropVecChainCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, dropGlueVecChainAtom]; simp; rfl)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        prog_inline; intro ab _; dsimp only []
        let post : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit selfPtr 344 ∗ m.Heap physAvail slotsAvail)
        let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased (Arm64ExtCallee.progOf 99 0 dropSessionStruct_l2 (FrameChunksAbLayout dropSessionStruct_hints.frameSize dropSessionStruct_hints.chunks)) (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueSessionStructureAtom.id) [cDealloc, cDropMk, cDropCh]) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueSessionStructureAtom.id) [cDealloc, cDropMk, cDropCh]) { tlsBase := 0#64 } dropSessionStruct_l2 ab post post (fun o _ => onExit o)
        have hPostBupd : ∀ vs, AtomSep.IPM.ElimBupd (post vs) := elimBupd_matchGprList_zero _
        have hBupd0 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 0 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd2 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 2 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd4 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 4 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd6 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 6 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd9 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 9 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd11 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 11 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd13 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 13 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd14 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 14 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd15 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 15 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd16 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 16 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd18 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 18 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        have hBupd20 : ∀ vs, AtomSep.IPM.ElimBupd (wpBlk 20 vs) := fun _ => elimBupd_progArch_wpBlock_of_reachesBupd (by decide +kernel)
        ipm enter as [pers hCtx, pure hx0, hSS, hHeap]; subst hx0; ipm ctx unfold [SessionStructureOwn]
        ipm have [pure hSSBnd, hLocId, hRemId, hRoot, hRecvCh, hAlice, hPq, hSender, hPpk, hPkyb, hV0, hV1, hV2, hV3] from hyp hSS
        let args := [Val.int .w64 x0]
        ipm goal apply by (drop_vec_u8_wand (wpBlk 0 args) (wpBlk 2 args) m physAvail slotsAvail x0 sd.localIdentityPublic (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
        ipm frame [hLocId, hHeap]; ipm intro [hU0, hHeap]
        ipm goal apply by (drop_vec_u8_wand (wpBlk 2 args) (wpBlk 4 args) m physAvail slotsAvail (x0 + 0x18#64) sd.remoteIdentityPublic (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
        ipm frame [hRemId, hHeap]; ipm intro [hU1, hHeap]
        ipm goal apply by (drop_vec_u8_wand (wpBlk 4 args) (wpBlk 6 args) m physAvail slotsAvail (x0 + 0x30#64) sd.rootKey (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
        ipm frame [hRoot, hHeap]; ipm intro [hU2, hHeap]
        have hSenderStep : (OptProtoChainOwn m.Block (x0 + 0x90#64) .full sd.senderChain ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit (x0 + 0x90#64) 104 ∗ m.Heap physAvail slotsAvail -∗ wpBlk 14 args)) ⊢ wpBlk 6 args := by
          ipm enter as [hS, hH, hK]
          cases hsc : sd.senderChain with
          | none =>
            rw [hsc] at *; ipm ctx unfold [OptProtoChainOwn]; ipm have exists tail, [pure hTailP, hNiche, hTail] from hyp hS
            v5_ipm_do prog_steps_block; simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide +kernel, ↓reduceIte]
            ipm update hUS consuming [hNiche, hTail] by uninit_of_niche_tail (tail := tail) (x0 + 0x90#64) vecNoneNicheWord 104 (by have := hTailP.2; omega)
            ipm goal apply hyp hK; ipm frame!
          | some ch =>
            rw [hsc] at *; ipm ctx unfold [OptProtoChainOwn, ProtoChainOwn]; ipm have [pure hChBnd, hS0, hS1, hSMk, hSCk] from hyp hS
            ipm goal apply by (drop_vec_u8_wand (wpBlk 6 args) (wpBlk 9 args) m physAvail slotsAvail (x0 + 0x90#64) ch.senderRatchetKey (fun _ hk => by prog_steps_block; prog_steps_block; exact hk) (fun _ _ _ _ _ h63 _ _ hne0 _ hk => by prog_steps_block; rw [ofNat64_add_one_ne_zero h63]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
            ipm frame [hS0, hH]; ipm intro [hUS0, hH]
            ipm goal apply by (drop_vec_u8_wand (wpBlk 9 args) (wpBlk 11 args) m physAvail slotsAvail ((x0 + 0x90#64) + 24#64) ch.senderRatchetKeyPrivate (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
            ipm frame [hS1, hH]; ipm intro [hUS1, hH]
            have hSCkStep : (OptProtoChainKeyOwn m.Block ((x0 + 0x90#64) + 72#64) .full ch.chainKey ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit ((x0 + 0x90#64) + 72#64) 32 ∗ m.Heap physAvail slotsAvail -∗ wpBlk 13 args)) ⊢ wpBlk 11 args := by
              ipm enter as [hCk, hH, hK]
              cases hck : ch.chainKey with
              | none =>
                rw [hck] at *; ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists tail, [pure hTailP, hNiche, hTail] from hyp hCk
                v5_ipm_do prog_steps_block; simp only [show vecNoneNicheWord.slt 1#64 = true by decide +kernel, ↓reduceIte]
                ipm update hUCk consuming [hNiche, hTail] by uninit_of_niche_tail (tail := tail) ((x0 + 0x90#64) + 72#64) vecNoneNicheWord 32 (by have := hTailP.2; omega)
                ipm goal apply hyp hK; ipm frame!
              | some ck =>
                rw [hck] at *; ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists pad, [pure hPadP, hKeyVec, hIdx, hPadPts] from hyp hCk
                ipm goal apply by (drop_vec_u8_wand (wpBlk 11 args) (wpBlk 13 args) m physAvail slotsAvail ((x0 + 0x90#64) + 72#64) ck.key (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ _ hslt_f hk => by prog_steps_block; rw [hslt_f]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
                ipm frame [hKeyVec, hH]; ipm intro [hUKey, hH]
                ipm update hUIdx consuming [hIdx, hPadPts] by uninit_of_u32_pad4_at ((x0 + 0x90#64) + 72#64) 24#64 ck.index hPadP.2
                ipm have hUCk := combine [hUKey, hUIdx]; ipm goal apply hyp hK; ipm frame!
            ipm goal apply by hSCkStep; ipm frame [hSCk, hH]; ipm intro [hUS3, hH]
            ipm have hSMk' consuming hSMk by (Entails.of_eq (by rw [show (x0 + 0x90#64) + 48#64 = x0 + 0xc0#64 by bv_omega]) : VecProtoMessageKeyOwn m.Block ((x0 + 0x90#64) + 48#64) .full ch.messageKeys ⊢ _)
            v5_ipm_do prog_steps_block
            v5_ipm_do (prog_ext_call! => _)
            v5_ipm_do (prog_term; prog_term)
            ipm have hUS2 consuming H by (Entails.of_eq (by rw [show x0 + 0xc0#64 = (x0 + 0x90#64) + 48#64 by bv_omega]) : ptsToUninit (x0 + 0xc0#64) 24 ⊢ _)
            ipm have hUS01 := combine [hUS0, hUS1]; ipm have hUS02 := combine [hUS01, hUS2]; ipm have hUSAll := combine [hUS02, hUS3]
            ipm goal apply hyp hK; ipm frame!
        ipm goal apply by hSenderStep; ipm frame [hSender, hHeap]; ipm intro [hUSender, hHeap]
        v5_ipm_do prog_steps_block
        v5_ipm_do (prog_ext_call! => _)
        ipm ctx rename H to hU3
        have hAfter16 :
            (ptsToUninit x0 24 ∗ ptsToUninit (x0 + 0x18#64) 24 ∗ ptsToUninit (x0 + 0x30#64) 24 ∗ ptsToUninit (x0 + 0x48#64) 24 ∗ RustVecU8Own m.Block (x0 + 0x60#64) .full sd.aliceBaseKey ∗ RustVecU8Own m.Block (x0 + 0x78#64) .full sd.pqRatchetState ∗ ptsToUninit (x0 + 0x90#64) 104 ∗ ptsToUninit (x0 + 0xf8#64) 48 ∗ OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗ ptsToU32 (x0 + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (x0 + 0x14c#64) .full sd.previousCounter ∗ ptsToU32 (x0 + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (x0 + 0x154#64) .full sd.localRegistrationId ∗ m.Heap physAvail slotsAvail) ⊢ wpBlk 16 args := by
          ipm enter as [hU0, hU1, hU2, hU3, hAlice, hPq, hUSender, hUPpk, hPkyb, hV0, hV1, hV2, hV3, hHeap]
          have hPkybStep : (OptPendingKyberOwn m.Block (x0 + 0x128#64) .full sd.pendingKyberPreKey ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit (x0 + 0x128#64) 32 ∗ m.Heap physAvail slotsAvail -∗ wpBlk 18 args)) ⊢ wpBlk 16 args := by
            ipm enter as [hPk, hH, hK]
            cases hpk : sd.pendingKyberPreKey with
            | none =>
              rw [hpk] at *; ipm ctx unfold [OptPendingKyberOwn]; ipm have exists tail, [pure hTailP, hNiche, hTail] from hyp hPk
              v5_ipm_do prog_steps_block; simp only [show vecNoneNicheWord.slt 1#64 = true by decide +kernel, ↓reduceIte]
              ipm update hUPk consuming [hNiche, hTail] by uninit_of_niche_tail (tail := tail) (x0 + 0x128#64) vecNoneNicheWord 32 (by have := hTailP.2; omega)
              ipm goal apply hyp hK; ipm frame!
            | some p =>
              rw [hpk] at *; ipm ctx unfold [OptPendingKyberOwn]; ipm have exists pad, [pure hPadP, hCt, hIdx, hPadPts] from hyp hPk
              ipm goal apply by (drop_vec_u8_wand (wpBlk 16 args) (wpBlk 18 args) m physAvail slotsAvail (x0 + 0x128#64) p.ciphertext (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ _ hslt_f hk => by prog_steps_block; rw [hslt_f]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
              ipm frame [hCt, hH]; ipm intro [hUCt, hH]
              ipm update hUIdx consuming [hIdx, hPadPts] by uninit_of_u32_pad4_at (x0 + 0x128#64) 24#64 p.preKeyId hPadP.2
              ipm have hUPk := combine [hUCt, hUIdx]; ipm goal apply hyp hK; ipm frame!
          ipm goal apply by hPkybStep; ipm frame [hPkyb, hHeap]; ipm intro [hUPkyb, hHeap]
          ipm goal apply by (drop_vec_u8_wand (wpBlk 18 args) (wpBlk 20 args) m physAvail slotsAvail (x0 + 0x60#64) sd.aliceBaseKey (fun _ hk => by prog_steps_block; exact hk) (fun _ _ _ _ _ _ _ _ hne0 _ hk => by prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block; prog_ext_call! => _; prog_term; prog_term; exact Entails.trans (by sep_perm) hk))
          ipm frame [hAlice, hHeap]; ipm intro [hUAlice, hHeap]
          ipm update hU32s consuming [hV0, hV1, hV2, hV3] by uninit_of_four_u32_at x0 0x148#64 sd.sessionVersion sd.previousCounter sd.remoteRegistrationId sd.localRegistrationId
          ipm have hU01 := combine [hU0, hU1]; ipm have hU02 := combine [hU01, hU2]; ipm have hU03 := combine [hU02, hU3]; ipm have hUPre := combine [hU03, hUAlice]
          ipm ctx unfold [RustVecU8Own]; ipm have exists cap, exists bufPtr, [pure hPqP, hC, hB, hL, hBody] from hyp hPq
          rcases hPqP with ⟨_, hLenLe, hCap63, hBufNe, hBufBnd⟩
          by_cases hc0 : cap = 0
          · subst hc0; have hlen0 : sd.pqRatchetState.length = 0 := by omega
            rw [hlen0] at *; simp only [↓reduceIte] at *
            v5_ipm_do prog_steps_block
            v5_ipm_do prog_enter
            dsimp only [wpOps, wpTerm, envGetList, List.map, post, matchGprList]
            ipm update hUPq consuming [hC, hB, hL] by uninit_of_vecHdr24 (x0 + 0x78#64) _ _ _
            ipm have hU05 := combine [hUPre, hUPq]; ipm have hU06 := combine [hU05, hUSender]; ipm have hU07 := combine [hU06, hUPpk]; ipm have hU08 := combine [hU07, hUPkyb]; ipm have hUAll := combine [hU08, hU32s]
            ipm update intro; ipm frame!
          · have hne0 : (BitVec.ofNat 64 cap == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
            simp only [hc0, ↓reduceIte] at *; ipm have [hBytes, hTailU, hBlk] from hyp hBody
            ipm update hBufU consuming [hBytes, hTailU] by uninit_of_vec_data bufPtr cap sd.pqRatchetState hLenLe (by omega)
            v5_ipm_do prog_steps_block; rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; v5_ipm_do prog_steps_block
            have hFin : (ptsToUninit x0 120 ∗ ptsToU64 (x0 + 0x78#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((x0 + 0x78#64) + 8#64) .full bufPtr ∗ ptsToU64 ((x0 + 0x78#64) + 16#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ ptsToUninit (x0 + 0x90#64) 104 ∗ ptsToUninit (x0 + 0xf8#64) 48 ∗ ptsToUninit (x0 + 0x128#64) 32 ∗ ptsToUninit (x0 + 0x148#64) 16 ∗ m.Heap physAvail slotsAvail) ⊢ |==> (ptsToUninit x0 344 ∗ m.Heap physAvail slotsAvail) := by
              ipm enter as [hPre, hC', hB', hL', hS1, hS2, hS3, hS4, hH']
              ipm update hUPq consuming [hC', hB', hL'] by uninit_of_vecHdr24 (x0 + 0x78#64) _ _ _
              ipm have hU05 := combine [hPre, hUPq]; ipm have hU06 := combine [hU05, hS1]; ipm have hU07 := combine [hU06, hS2]; ipm have hU08 := combine [hU07, hS3]; ipm have hUAll := combine [hU08, hS4]
              ipm update intro; ipm frame!
            ipm exit; refine Entails.trans (Q := ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail ∗ (ptsToUninit x0 120 ∗ ptsToU64 (x0 + 0x78#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((x0 + 0x78#64) + 8#64) .full bufPtr ∗ ptsToU64 ((x0 + 0x78#64) + 16#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ ptsToUninit (x0 + 0x90#64) 104 ∗ ptsToUninit (x0 + 0xf8#64) 48 ∗ ptsToUninit (x0 + 0x128#64) 32 ∗ ptsToUninit (x0 + 0x148#64) 16)) (by sep_cancel) ?_
            prog_ext_call! => _; dsimp only [post, matchGprList]; exact Entails.trans (by sep_cancel) hFin
        cases hppk : sd.pendingPreKey with
        | none =>
          rw [hppk] at *; ipm ctx unfold [OptPendingPreKeyOwn]; ipm have exists tail, [pure hTailP, hNiche, hTail] from hyp hPpk
          v5_ipm_do prog_steps_block; simp only [show vecNoneNicheWord.slt 1#64 = true by decide +kernel, ↓reduceIte]
          ipm update hUPpk consuming [hNiche, hTail] by uninit_of_niche_tail (tail := tail) (x0 + 0xf8#64) vecNoneNicheWord 48 (by have := hTailP.2; omega)
          ipm goal apply by hAfter16; ipm frame!
        | some p =>
          rw [hppk] at *; ipm ctx unfold [OptPendingPreKeyOwn]; ipm have exists padEnd, [pure hPadP, hBase, hOptId, hTs, hSpkId, hPadEnd] from hyp hPpk
          have hPpkTail : ((match p.preKeyId with | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 ((x0 + 0xf8#64) + 24#64) .full 0#32 ∗ ptsTo ((x0 + 0xf8#64) + 28#64) .full padId | some id => ptsToU32 ((x0 + 0xf8#64) + 24#64) .full 1#32 ∗ ptsToU32 ((x0 + 0xf8#64) + 28#64) .full id) ∗ ptsToU64 ((x0 + 0xf8#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((x0 + 0xf8#64) + 40#64) .full p.signedPreKeyId ∗ ptsTo ((x0 + 0xf8#64) + 44#64) .full padEnd) ⊢ |==> ptsToUninit ((x0 + 0xf8#64) + 24#64) 24 := by
            cases hpid : p.preKeyId with
            | none =>
              ipm enter as [hO, hT, hS, hP]; ipm have exists padId, [pure hpid4, hU0', hPadId] from hyp hO
              ipm update hU consuming [hU0', hPadId, hT, hS, hP] by uninit_of_ppk_tail_none (x0 + 0xf8#64) p.timestamp p.signedPreKeyId hPadP.2 hpid4
              ipm update intro; ipm frame!
            | some id =>
              ipm enter as [hO, hT, hS, hP]; ipm have [hU1', hId] from hyp hO
              ipm update hU consuming [hU1', hId, hT, hS, hP] by uninit_of_ppk_tail_some (x0 + 0xf8#64) id p.timestamp p.signedPreKeyId hPadP.2
              ipm update intro; ipm frame!
          have hBaseU : RustVecU8Own m.Block (x0 + 0xf8#64) .full p.baseKey ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜(x0 + 0xf8#64).toNat + 24 ≤ 2 ^ 64 ∧ p.baseKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (x0 + 0xf8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((x0 + 0xf8#64) + 8#64) .full bufPtr ∗ ptsToU64 ((x0 + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full p.baseKey ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 p.baseKey.length) (cap - p.baseKey.length) ∗ m.Block bufPtr cap) := by
            unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl
          ipm have exists c, exists bp, [pure hBP, hC, hB, hL, hBody] consuming hBase by hBaseU
          rcases hBP with ⟨_, hLenLe, hCap63, hBufNe, hBufBnd⟩
          by_cases hc0 : c = 0
          · subst hc0; have hlen0 : p.baseKey.length = 0 := by omega
            rw [hlen0] at *; simp only [↓reduceIte] at *; v5_ipm_do prog_steps_block
            ipm update hUBase consuming [hC, hB, hL] by uninit_of_vecHdr24 (x0 + 0xf8#64) _ _ _
            ipm update hUTail consuming [hOptId, hTs, hSpkId, hPadEnd] by hPpkTail
            ipm have hUPpk := combine [hUBase, hUTail]; ipm goal apply by hAfter16; ipm frame!
          · have hslt_f : BitVec.slt (BitVec.ofNat 64 c) 1#64 = false := by rw [Bool.eq_false_iff]; intro h; exact hc0 ((slt_one_eq_true_iff hCap63).mp h)
            simp only [hc0, ↓reduceIte] at *; ipm have [hBytes, hTailU, hBlk] from hyp hBody
            v5_ipm_do prog_steps_block; rw [hslt_f]; simp only [Bool.false_eq_true, ↓reduceIte]
            ipm update hBufU consuming [hBytes, hTailU] by uninit_of_vec_data bp c p.baseKey hLenLe (by omega)
            v5_ipm_do prog_steps_block
            ipm have hD1 := combine [hBufU, hBlk]; ipm have hD2 := combine [hD1, hHeap]
            v5_ipm_do (refine Entails.trans drop_pers_move_r ?_; prog_ext_call! => _; prog_term; prog_term)
            ipm update hUBase consuming [hC, hB, hL] by uninit_of_vecHdr24 (x0 + 0xf8#64) _ _ _
            ipm update hUTail consuming [hOptId, hTs, hSpkId, hPadEnd] by hPpkTail
            ipm have hUPpk := combine [hUBase, hUTail]; ipm goal apply by hAfter16; ipm frame!)
    (hEntryCc := by decide +kernel) (hStack := by dsimp only [dropGlueSessionStructureSpec]; omega)
    (hNodup := by dsimp only [cDealloc, cDropMk, cDropCh, deallocCallee, dropVecMkCallee, dropVecChainCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [cDealloc, cDropMk, cDropCh, deallocCallee, dropVecMkCallee, dropVecChainCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
theorem drop_glue_session_structure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueSessionStructureAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_session_structure_atom_ok m selfPtr sd physAvail slotsAvail hpl hctx hrt hm
/-! ## 5. `drop_glue<prost::error::DecodeError>` (`dropGlueDecodeErrorAtom`, 72B `Box<Inner>`) -/
private theorem prostStackBytes_len : ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl
  | e :: es => by simp only [prostStackBytes, prostStackEntryBytes, List.length_append, List.length_cons, AtomSep.length_leBytes64, prostStackBytes_len es]; omega
private theorem speTag_ule11_false {k : Nat} (hk : k < 11) :
    (11#64).ule (if (speTagBaseWord + BitVec.ofNat 64 k).slt 0#64 = true then
      speTagBaseWord + BitVec.ofNat 64 k ^^^ 9223372036854775808#64 else 11#64) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide +kernel
  | n + 11 => omega
@[expose] def dropGlueDecodeErrorInnerSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = boxPtr ∧ ProstKindNonOwning kindBytes⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail
theorem drop_glue_decode_error_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueDecodeErrorAtom.id) ctx
    (dropGlueDecodeErrorInnerSpec m.Heap m.Block boxPtr kindBytes cap es physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueDecodeErrorAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  let cDealloc := deallocCallee (ccTable := dropDecodeErr_ccTable) m physAvail slotsAvail hpl hrt hm 0 1
  refine abiCallOk_of_midFn_ext 99 0 1 0 dropDecodeErr_l2 [cDealloc] (32 + m.freeStackNeed)
    (fun | [x0] => ⌜x0 = boxPtr ∧ ProstKindNonOwning kindBytes⌝ ∗ ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes cap es ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => m.Heap physAvail slotsAvail) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls => dropDecodeErr_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed
      (fun d => Arm64ExtCallee.stackOf 99 (32 + m.freeStackNeed) [cDealloc] d.sym) hcode (atom_veneers_of_core dropGlueDecodeErrorAtom hpl)
      (by intro d hd; simp only [dropDecodeErr_hints, List.mem_singleton] at hd; subst hd; dsimp only [cDealloc, deallocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, freeAnyNoRefundSpec]; exact Nat.le_refl _)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp only [dropDecodeErr_hints, List.mem_singleton] at hd; subst hd; refine ⟨rfl, rfl, ?_⟩; dsimp only [cDealloc, deallocCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]; simp only [beq_self_eq_true, ↓reduceIte, LinkPlacement.resolveTarget_sym_zero])))
    (fun xs hLen => by
      match xs with
      | [x0] =>
        prog_inline; intro ab _; dsimp only []
        let post : List Val → SepProp := fun rets => matchGprList 0 rets fun _ => m.Heap physAvail slotsAvail
        let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased (Arm64ExtCallee.progOf 99 0 dropDecodeErr_l2 (FrameChunksAbLayout dropDecodeErr_hints.frameSize dropDecodeErr_hints.chunks)) (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueDecodeErrorAtom.id) [cDealloc]) { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (Arm64ExtCallee.envCtxOf 99 (pl.atomAddr dropGlueDecodeErrorAtom.id) [cDealloc]) { tlsBase := 0#64 } dropDecodeErr_l2 ab post post (fun o _ => onExit o)
        ipm enter as [pers hCtx, pure hPure, hInner, hHeap]; rcases hPure with ⟨hx0, hkind48, k, hk11, htake8⟩; subst hx0
        ipm ctx unfold [ProstDecodeErrorInnerOwn]
        ipm have exists stackPtr, [pure hBoxProps, hCap, hStack, hLen, hKindPts, hBoxBlk, hStackBuf] from hyp hInner
        have hsplit_kind : ptsTo (x0 + 24#64) .full kindBytes ⊢ (ptsToU64 (x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗ ptsTo (x0 + 32#64) .full (kindBytes.drop 8)) := by
          conv_lhs => rw [← List.take_append_drop 8 kindBytes, htake8]
          have h := ptsTo_append (addr := x0 + 24#64) (dq := .full) (bs1 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)) (bs2 := kindBytes.drop 8) (by simp [hkind48])
          rw [show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)).length = 8 by simp, show (x0 + 24#64) + 8#64 = x0 + 32#64 by bv_omega] at h; exact Entails.of_eq h
        ipm have [hTag, hKindTail] consuming hKindPts by hsplit_kind
        v5_ipm_do prog_steps_block; rw [speTag_ule11_false hk11]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hBlock3 : (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full stackPtr ∗ ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 es.length) ∗ ptsToU64 (x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗ ptsTo (x0 + 32#64) .full (kindBytes.drop 8) ∗ m.Block x0 72 ∗ m.Heap physAvail slotsAvail) ⊢ wpBlk 3 [Val.int .w64 x0] := by
          prog_steps_block; ipm enter as [hC, hS, hL, hT, hKT, hBB, hH]
          ipm update hHdrU consuming [hC, hS, hL] by uninit_of_vecHdr24 x0 _ _ _
          have hkt_len : (kindBytes.drop 8).length + 8 = 48 := by simp [hkind48]
          have haddr32 : x0 + 32#64 = (x0 + 24#64) + 8#64 := by bv_omega
          rw [haddr32] at *; ipm update hKindU consuming [hT, hKT] by uninit_of_niche_tail (x0 + 24#64) _ 48 hkt_len
          ipm have hBoxU := combine [hHdrU, hKindU]; ipm exit
          prog_ext_call! => _
          · exact hBoxProps.1
          · dsimp only [post, matchGprList]; sep_cancel
        ipm ctx unfold [ProstStackBufOwn]
        by_cases hcap_pos : 0 < cap
        · simp only [hcap_pos, ↓reduceIte]; ipm have [pure hStackProps, hStBytes, hStUninit, hStBlk] from hyp hStackBuf
          rcases hStackProps with ⟨hesCap, h32Max, hstNe, _, _, hstBnd⟩; have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide +kernel
          v5_ipm_do prog_steps_block
          have hcap_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := by rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
          rw [hcap_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          have hst_len : (prostStackBytes es).length = 32 * es.length := prostStackBytes_len es
          have hst_u : (ptsTo stackPtr .full (prostStackBytes es) ∗ ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length)) ⊢ |==> ptsToUninit stackPtr (32 * cap) := by
            rw [← hst_len]; exact uninit_of_vec_data stackPtr (32 * cap) (prostStackBytes es) (by omega) (by omega)
          ipm update hStAll consuming [hStBytes, hStUninit] by hst_u
          v5_ipm_do (prog_ext_call! => _)
          v5_ipm_do prog_term
          ipm goal apply by hBlock3; ipm frame!
        · have hc0 : cap = 0 := by omega
          subst hc0; simp only [Nat.lt_irrefl, ↓reduceIte]; ipm have [pure hZeroProps] from hyp hStackBuf
          v5_ipm_do prog_steps_block
          ipm goal apply by hBlock3; ipm frame!)
    (hEntryCc := by decide +kernel)
    (hNodup := by dsimp only [cDealloc, deallocCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [cDealloc, deallocCallee, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
theorem drop_glue_decode_error_inner_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueDecodeErrorAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueDecodeErrorInnerSpec m.Heap m.Block boxPtr kindBytes cap es physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_decode_error_inner_atom_ok m boxPtr kindBytes cap es physAvail slotsAvail hpl hctx hrt hm
@[expose] def dropGlueDecodeErrorBoxSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec := { stackNeed := 32 + freeStackNeed, pre := fun rb => ⌜rb.x0 = boxPtr⌝ ∗ ProstDecodeErrorBoxOwn block maxStackCap boxPtr ∗ heap physAvail slotsAvail, post := fun _ _ => heap physAvail slotsAvail }
#derive_abi_frames dropGlueDecodeErrorBoxSpec
theorem drop_glue_decode_error_box_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueDecodeErrorAtom.id) ctx (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueDecodeErrorBoxSpec]; sym_open_inv [ProstDecodeErrorBoxOwn]; have hcall := drop_glue_decode_error_inner_atom_ok m boxPtr kindBytes cap es physAvail slotsAvail hpl hctx hrt hm rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueDecodeErrorInnerSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_true ⟨‹rb0.x0 = boxPtr›, ‹ProstKindNonOwning kindBytes›⟩]; sep_frame) hcall
theorem drop_glue_decode_error_box_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueDecodeErrorAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_decode_error_box_atom_ok m boxPtr maxStackCap physAvail slotsAvail hpl hctx hrt hm
/-! ## 6. `drop_glue<SignalProtocolError>` (`dropGlueSpeAtom`, 48B + `.rodata` Jump Table) -/
private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) : (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧ decide (BitVec.ofNat 64 tag < 35#64) = true ∧ decide (27#64 < BitVec.ofNat 64 tag) = decide (27 < tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega
private theorem spe_jt_copy_byte {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) : dropGlueSpeJtAtom.bytes.getD tag 0#8 = 27#8 := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega
private theorem spe_jt_string_byte {tag : Nat} (hstr : isSpeStringTag tag = true) : tag ≤ 27 ∧ dropGlueSpeJtAtom.bytes.getD tag 0#8 = 0#8 := by
  have hle : tag ≤ 27 := (by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hstr; omega)
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide
private theorem spe_jt_19_byte : dropGlueSpeJtAtom.bytes.getD 19 0#8 = 19#8 := by decide
private theorem spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) : idx + 1 ≤ dropGlueSpeJtAtom.size ∧ (dropGlueSpeJtAtom.bytes.drop idx).take 1 = [dropGlueSpeJtAtom.bytes.getD idx 0#8] := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => decide
  | n + 28 => omega
private theorem spe_snf_some_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) ∧ ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := (by rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl)
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := (by rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb); have hlt35 : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) := (by rw [BitVec.lt_def, show (35#64 : BitVec 64).toNat = 35 from rfl]; omega)
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := (by rw [ofNat64_sub_one h1 h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hcs : (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false; rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]; exact decide_eq_false (by omega)
  exact ⟨hlt35, by simp [ConditionHolds, hcs]⟩
private theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D : SepProp} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (A ∗ B ∗ D) post) : Reaches onExit pc (A ∗ B ∗ C ∗ D) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B (sepConj_elim_right C D))) hk
private theorem reaches_with_jt_byte {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {pc1 pc2 : BitVec 64} {ctx P Q : SepProp} [SepPersistent ctx] (hro : ctx ⊢ RODataAtomLoaded dropGlueSpeJtAtom pl) (idx : Nat) (hle : idx ≤ 27) (hk : ReachesAt onExit pc1 pc2
    (ctx ∗ ptsTo (pl.atomAddr libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId + BitVec.ofNat 64 idx) .discarded [dropGlueSpeJtAtom.bytes.getD idx 0#8] ∗ P) Q) : ReachesAt onExit pc1 pc2 (ctx ∗ P) Q := by
  unfold ReachesAt at hk ⊢; obtain ⟨hsub, htake⟩ := spe_jt_slice_eq hle
  have hslice : RODataAtomLoaded dropGlueSpeJtAtom pl ⊢ ptsTo (pl.atomAddr libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId + BitVec.ofNat 64 idx) .discarded [dropGlueSpeJtAtom.bytes.getD idx 0#8] := by
    change RODataAtomLoaded dropGlueSpeJtAtom pl ⊢ ptsTo (pl.atomAddr dropGlueSpeJtAtom.id + BitVec.ofNat 64 idx) .discarded [dropGlueSpeJtAtom.bytes.getD idx 0#8]; rw [← htake]; exact roDataAtomLoaded_extract_slice hsub
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId + BitVec.ofNat 64 idx) .discarded [dropGlueSpeJtAtom.bytes.getD idx 0#8] := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hslice))
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left P hdup) (by rw [sepConj_assoc]; exact Entails.rfl)) hk
private theorem jt_pc_0 (base : BitVec 64) : base + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) <<< 2 = base + 0x40#64 := by bv_omega
private theorem jt_pc_19 (base : BitVec 64) : base + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) <<< 2 = base + 0x8c#64 := by bv_omega
private theorem jt_pc_27 (base : BitVec 64) : base + 64#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 27#64) <<< 2 = base + 0xac#64 := by bv_omega
@[expose] def dropGlueSpeValSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorValOwn block selfPtr .full rv ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail
#derive_abi_frames dropGlueSpeValSpec
private theorem spe_jt_19_const {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded dropGlueSpeAtom pl) (hro : ctx ⊢ RODataAtomLoaded dropGlueSpeJtAtom pl) (rb0 rbInit : MachineRegs) (w : BitVec 64)
    (hsp : rbInit.sp = rb0.sp - 32#64) (hcs0 : CsAboveX19 rb0 rbInit) (hlt_f : ¬ ((w ^^^ 0x8000000000000000#64) < 35#64)) (hhi_t : ConditionHolds .HI (AtomSep.addPState (w - 1#64) 3#64) = true) : ReachesAt onExit (pl.atomAddr dropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr dropGlueSpeAtom.id + 0xac#64)
    (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rbInit.x0 .full w)) (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ ptsToU64 rbInit.x0 .full w) := by
  refine reaches_with_jt_byte hro 19 (by decide) ?_; unfold ReachesAt; rw [spe_jt_19_byte]; sym_steps to 0x20; simp only [hlt_f, decide_false, Bool.false_eq_true, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_19]; sym_steps to 0x94; sym_branch _hbhi
  sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
theorem drop_glue_spe_val_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSpeAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hro : ctx ⊢ RODataAtomLoaded dropGlueSpeJtAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven58 := hpl.no_veneers dropGlueSpeAtom.id 0x58
  have hvenA8 := hpl.no_veneers dropGlueSpeAtom.id 0xa8; apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeValSpec]
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, hcopy, hpl40⟩; subst hx0; have htag34 : tag ≤ 34 := (by simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1); obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts htag34
    sym_stack_alloc 32; by_cases hle27 : tag ≤ 27
    · have hbyte := spe_jt_copy_byte hle27 hcopy; have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega); sym_steps to 0x0c; sym_bind_regs rbInit
      have hs_jt : ReachesAt onExit (pl.atomAddr dropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr dropGlueSpeAtom.id + 0xac#64) (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag))) (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
        refine reaches_with_jt_byte hro tag hle27 ?_; unfold ReachesAt; rw [hbyte]; sym_steps to 0x24; sym_branch hbhi
        · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
        · simp only [hxor, hlt35, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_27]; sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_; sym_open_inv as ⟨rb1, hsp1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := (by cases rb1; subst hsp1; rfl); rw [hr1]; sym_steps; sym_stack_free; refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      unpack_cs hcs1; sym_ret
    · have hgt_t : decide (27 < tag) = true := decide_eq_true (by omega); sym_steps to 0x24; sym_branch hbhi
      · sym_steps; sym_stack_free; refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_ret
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_t] at hbhi; cases hbhi
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, hstr, htail16⟩; subst hx0; obtain ⟨hle27, hbyte⟩ := spe_jt_string_byte hstr; obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts (tag := tag) (by omega); have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
    sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
    have hs_jt : ReachesAt onExit (pl.atomAddr dropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr dropGlueSpeAtom.id + 0x40#64) (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag))) (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x0 = rb0.x0 ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
      refine reaches_with_jt_byte hro tag hle27 ?_; unfold ReachesAt; rw [hbyte]; sym_steps to 0x24; sym_branch hbhi
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
      · simp only [hxor, hlt35, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_0]; sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_; sym_open_inv as ⟨rb1, hsp1, hx0_1, hcs1⟩; sym_open_inv [RustVecU8Own]; have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x0 := rb0.x0 } := (by cases rb1; subst hsp1 hx0_1; rfl); rw [hr1]; sym_steps to 0x44; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free; refine reaches_forget_vecHdr24 (rb0.x0 + 8#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo rb0.x0 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_; refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; unpack_cs hcs1; sym_ret
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]; refine reaches_forget_vec_data bufPtr cap strBytes (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x58; sym_stack_free; refine reaches_forget_vecHdr24 (rb0.x0 + 8#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo rb0.x0 8 (by sep_frame; exact Entails.rfl) (by simp) ?_; refine reaches_forget_ptsTo (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_; refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
      exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr cap physAvail slotsAvail (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
  | sessionNotFound addrName tail =>
    cases addrName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, htail40⟩; subst hx0; sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit; have hs_jt := spe_jt_19_const (onExit := onExit) hcode hro rb0 rbInit vecNoneNicheWord rfl (by prove_cs) (by decide) (by decide)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_; sym_open_inv as ⟨rb1, hsp1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := (by cases rb1; subst hsp1; rfl); rw [hr1]; sym_steps; sym_stack_free; refine reaches_forget_niche_tail rb0.x0 _ 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      unpack_cs hcs1; sym_ret
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨hx0, _, htail24⟩; subst hx0; sym_open_inv [RustVecU8Own]; sym_stack_alloc 32; sym_steps to 0x0c; sym_bind_regs rbInit
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte]; have hs_jt := spe_jt_19_const (onExit := onExit) hcode hro rb0 rbInit 0#64 rfl (by prove_cs) (by decide) (by decide); refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_; sym_open_inv as ⟨rb1, hsp1, hcs1⟩
        have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64 } := (by cases rb1; subst hsp1; rfl); rw [hr1]; sym_steps; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (rb0.x0 + 24#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; unpack_cs hcs1; sym_ret
      · simp only [hc0, ↓reduceIte]; obtain ⟨hlt35_f, hhi_f⟩ := spe_snf_some_flags (by omega) ‹cap < 2 ^ 63›
        have hs_jt : ReachesAt onExit (pl.atomAddr dropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr dropGlueSpeAtom.id + 0x98#64) (ctx ∗ (regsOwn rbInit ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap))) (∃ₛ rb1, ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x0 = rb0.x0 ∧ rb1.x1 = BitVec.ofNat 64 cap ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap)) := by
          refine reaches_with_jt_byte hro 19 (by decide) ?_; unfold ReachesAt; rw [spe_jt_19_byte]; sym_steps to 0x20; simp only [hlt35_f, decide_false, Bool.false_eq_true, ↓reduceIte]; sym_steps to 0x3c; sym_step; rw [jt_pc_19]; sym_steps to 0x94; sym_branch _hbhi
          sym_bind_regs rb1; refine reaches_drop_3rd ?_; sym_pack_post [rb1]; prove_cs
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_jt ?_; sym_open_inv as ⟨rb1, hsp1, hx0_1, hx1_1, hcs1⟩; refine reaches_forget_vec_data bufPtr cap nameBytes (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
        have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x0 := rb0.x0, x1 := BitVec.ofNat 64 cap } := (by cases rb1; subst hsp1 hx0_1 hx1_1; rfl); rw [hr1]; sym_steps to 0xa8; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (rb0.x0 + 24#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_; refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
        exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr cap physAvail slotsAvail (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
theorem drop_glue_spe_val_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueSpeAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm
@[expose] def dropGlueSpeAnySpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec := { stackNeed := 32 + freeStackNeed, pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorAnyOwn block selfPtr .full ∗ heap physAvail slotsAvail, post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail }
#derive_abi_frames dropGlueSpeAnySpec
theorem drop_glue_spe_any_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeAnySpec]; sym_open_inv [SignalProtocolErrorAnyOwn]; have hcall := drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _); dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_true ‹rb0.x0 = selfPtr›]; sep_frame) hcall
theorem drop_glue_spe_any_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueSpeAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueSpeAnySpec m.Heap m.Block selfPtr physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_spe_any_atom_ok m selfPtr physAvail slotsAvail hpl hctx hrt hm
@[expose] def dropGlueSpeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SignalProtocolErrorOwn block selfPtr .full err ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 48 ∗ heap physAvail slotsAvail
theorem drop_glue_spe_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeSpec]; sym_open_inv [SignalProtocolErrorOwn]; have hcall := drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _); dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_true ‹rb0.x0 = selfPtr›]; sep_frame) hcall
theorem drop_glue_spe_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueSpeAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_spe_atom_ok m selfPtr err physAvail slotsAvail hpl hctx hrt hm
end LibsignalBinary.Proofs.Protocol.DropGlue
