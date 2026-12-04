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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
/-! # `libsignal-protocol` `drop_glue` Contracts (`Protocol.DropGlue`) — Reusable `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` -/
set_option autoImplicit false

public section
namespace LibsignalBinary.Proofs.Protocol.DropGlue
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right pers_dup bupd_frame_r roDataAtomLoaded_extract_slice conditionHolds_CS_addPState)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord speTagBaseWord ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn ProstStackEntry prostStackEntryBytes prostStackBytes ProstStackBufOwn ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn isSpeStringTag isSpeCopyTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn)
open LibsignalBinary.Generated.Protocol (rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyEEB1hAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainEEB1fAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId)
abbrev dropGlueVecMkAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyEEB1hAtom
abbrev dropGlueVecChainAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainEEB1fAtom
abbrev dropGlueSessionStructureAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtom
abbrev dropGlueDecodeErrorAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECsaH01afIOROt_18libsignal_protocolAtom
abbrev dropGlueSpeAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom
abbrev dropGlueSpeJtAtom := libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom
/-! ## 1. Shared Deallocation, Uninit-Reclamation, & Tail-Call Helpers -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) : AbiSpec := { stackNeed := stackNeed, pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail, post := fun _ _ => heap physAvail slotsAvail }
theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) : (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) : (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]; exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
private theorem pure_eq_true {P : Prop} (h : P) : (⌜P⌝ : SepProp) = ⌜True⌝ :=
  congrArg Carbon.pure (propext ⟨fun _ => trivial, fun _ => h⟩)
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
private theorem reaches_forget_u32_pad4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (idx : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post := by
  have heq : (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) = ptsTo p .full (leBytes32 idx ++ pad) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 idx) (bs2 := pad) (by simp [hpad]); rw [show (leBytes32 idx).length = 4 by simp] at h; exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [heq]; exact Entails.rfl)) (reaches_forget_ptsTo p 8 Entails.rfl (by simp [hpad]) hk)
private theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩; have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht
private theorem ofNat64_eq_one_iff {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 1#64) = true ↔ n = 1 := by simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h1 => h1 ▸ rfl⟩; have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, show (1#64 : BitVec 64).toNat = 1 from rfl] at ht
private theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; have htn : (BitVec.ofNat 64 n).toNat = n := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hle : 1#64 ≤ BitVec.ofNat 64 n := (by rw [BitVec.le_def, htn]; exact h1)
  rw [BitVec.toNat_sub_of_le hle, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by have htn : (BitVec.ofNat 64 cap).toNat = cap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]; omega
private theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq; have htn : (BitVec.ofNat 64 n).toNat = n := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at ht; omega
private def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } rb
private def CsAboveX19 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x29 := rb.x29, sp := rb.sp } rb
local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX22, CsAboveX19] at *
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
   | simp only [Carbon.word64OfBytesLE_leBytes64, Carbon.word64OfBytesLE_append_leBytes64_zero,
       Carbon.word64OfBytesLE_append_leBytes64_eight, BitVec.sub_add_cancel]))
local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX22, CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))
set_option hygiene false in
local macro "drop_vec_cbz_step" atom:ident callOff:num nextOff:num vecPtr:term : tactic => `(tactic| {
  try sym_steps
  sym_branch hcbz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    have hven := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })
set_option hygiene false in
local macro "drop_vec_slt_step" atom:ident callOff:num nextOff:num vecPtr:term : tactic => `(tactic| {
  try sym_steps
  sym_branch hlt
  · have hc0 : cap = 0 := (slt_one_eq_true_iff (by omega)).mp hlt
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    have hven := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })
set_option hygiene false in
local macro "seq_vec_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_cbz_step $atom $callOff $off2 $vecPtr)
    ?_)
set_option hygiene false in
local macro "seq_vec_slt" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_slt_step $atom $callOff $off2 $vecPtr)
    ?_)
/-! ## 2. `drop_glue<Vec<chain::MessageKey>>` (`dropGlueVecMkAtom`) -/
@[expose] def dropGlueVecMkSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = hdrPtr⌝ ∗ VecProtoMessageKeyOwn block hdrPtr .full mks ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit hdrPtr 24 ∗ heap physAvail slotsAvail
theorem dropGlueVecMkSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (pa sa fn : Nat) : (dropGlueVecMkSpec heap block hdrPtr mks pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueVecMkSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (pa sa fn : Nat) : (dropGlueVecMkSpec heap block hdrPtr mks pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem drop_mk_elem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded dropGlueVecMkAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (x19v x20v x21v elemPtr : BitVec 64) (mk : ProtoMessageKeyData) (rb : MachineRegs) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = x19v) (hx20 : rb.x20 = x20v) (hx21 : rb.x21 = x21v) (hx22 : rb.x22 = elemPtr + 0x30#64) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropGlueVecMkAtom.id + 0x30#64) (pl.atomAddr dropGlueVecMkAtom.id + 0x24#64) (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗ ProtoMessageKeyOwn m.Block elemPtr .full mk ∗ m.Heap pa sa)
    (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ rb'.x21 = x21v ∧ rb'.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame m.freeStackNeed ∗ ptsToUninit elemPtr 104 ∗ m.Heap pa sa) := by
  unfold ReachesAt; sym_open_inv [ProtoMessageKeyOwn]; have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := (by cases rb; subst hsp hx19 hx20 hx21 hx22; rfl); rw [hr0]
  seq_vec_cbz (dropGlueVecMkAtom, 0x40, 0x44, spFrame, m.freeStackNeed, elemPtr, mk.cipherKey, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r); sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := (by cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl); rw [hr1]
  seq_vec_cbz (dropGlueVecMkAtom, 0x54, 0x58, spFrame, m.freeStackNeed, elemPtr + 24#64, mk.macKey, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r); sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hx21_2, hx22_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := (by cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2; rfl); rw [hr2]
  seq_vec_cbz (dropGlueVecMkAtom, 0x68, 0x6c, spFrame, m.freeStackNeed, elemPtr + 48#64, mk.iv, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r); sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hx21_3, hx22_3, hcs3⟩
  have hr3 : rb3 = { rb3 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := (by cases rb3; subst hsp3 hx19_3 hx20_3 hx21_3 hx22_3; rfl); rw [hr3]
  seq_vec_cbz (dropGlueVecMkAtom, 0x7c, 0x24, spFrame, m.freeStackNeed, elemPtr + 72#64, mk.seed, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r); sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hx21_4, hx22_4, hcs4⟩
  rw [show elemPtr + 100#64 = (elemPtr + 96#64) + 4#64 by bv_omega]; refine reaches_forget_u32_pad4 (elemPtr + 96#64) mk.index ‹pad.length = 4› (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit elemPtr 72 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit elemPtr 96 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb4]
private theorem drop_mk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded dropGlueVecMkAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (x19v x20v : BitVec 64) : ∀ (mk : ProtoMessageKeyData) (rest : List ProtoMessageKeyData) (elemPtr : BitVec 64) (rb : MachineRegs), (mk :: rest).length < 2 ^ 63 → elemPtr.toNat + 104 * (mk :: rest).length ≤ 2 ^ 64 →
    rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v → rb.x21 = BitVec.ofNat 64 (mk :: rest).length → rb.x22 = elemPtr + 0x30#64 → CsAboveX22 rb0 rb → ReachesAt onExit (pl.atomAddr dropGlueVecMkAtom.id + 0x30#64) (pl.atomAddr dropGlueVecMkAtom.id + 0x84#64)
    (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗ ProtoMessageKeySliceOwn m.Block elemPtr .full (mk :: rest) ∗ m.Heap pa sa) (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow spFrame m.freeStackNeed ∗ ptsToUninit elemPtr (104 * (mk :: rest).length) ∗ m.Heap pa sa)
  | mk, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
    unfold ReachesAt; dsimp only [ProtoMessageKeySliceOwn]; have hone := drop_mk_elem m pa sa hpl hcode hrt hm spFrame rb0 hsp_al x19v x20v (BitVec.ofNat 64 (mk :: rest).length) elemPtr mk rb hsp hx19 hx20 hx21 hx22 hcs0; refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := BitVec.ofNat 64 (mk :: rest).length, x22 := elemPtr + 0x30#64 } := (by cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl)
    rw [hr1]; cases rest with
    | nil =>
      simp only [List.length_singleton, ProtoMessageKeySliceOwn, Nat.mul_one]; sym_steps to 0x84; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons mk2 rest2 =>
      sym_steps to 0x2c; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq; have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · have hsub := ofNat64_sub_one (n := (mk :: mk2 :: rest2).length) (by simp) hlen
        have hbnd' : (elemPtr + 104#64).toNat + 104 * (mk2 :: rest2).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]; simp only [List.length_cons] at hbnd ⊢; omega
        sym_bind_regs rbNext; have hih := drop_mk_loop m pa sa hpl hcode hrt hm spFrame rb0 hsp_al x19v x20v mk2 rest2 (elemPtr + 104#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega) hbnd' rfl rfl rfl (by simpa [List.length_cons] using hsub) (by dsimp [rbNext]; bv_omega) (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_; sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; refine reaches_merge_uninit elemPtr 104 (104 * (mk2 :: rest2).length) (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 + 104 * (mk2 :: rest2).length = 104 * (mk :: mk2 :: rest2).length by simp only [List.length_cons]; omega]; sym_pack_post [rb']
theorem drop_glue_vec_message_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueVecMkAtom.id) ctx (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueVecMkAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_tail := hpl.no_veneers dropGlueVecMkAtom.id 0xa8; apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueVecMkSpec]
  sym_open_inv [VecProtoMessageKeyOwn]; subst ‹rb0.x0 = hdrPtr›; sym_stack_alloc 48; have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]; change (rb0.sp.toNat - 48) % 16 = 0; omega); sym_steps to 0x0c; sym_bind_regs rbInit
  have hs_body : ReachesAt onExit (pl.atomAddr dropGlueVecMkAtom.id + 0x0c#64) (pl.atomAddr dropGlueVecMkAtom.id + 0x84#64) (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 mks.length) ∗
        (if cap = 0 then emp else ProtoMessageKeySliceOwn m.Block bufPtr .full mks ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗ m.Block bufPtr (104 * cap)) ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = rb0.sp - 48#64 ∧ rb'.x19 = bufPtr ∧ rb'.x20 = rb0.x0 ∧ CsAboveX22 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 mks.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt; cases mks with
    | nil =>
      simp only [List.length_nil, ProtoMessageKeySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]; sym_steps to 0x84; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons mk rest =>
      have hc_ne : cap ≠ 0 := (by simp only [List.length_cons] at ‹(mk :: rest).length ≤ cap›; omega); simp only [hc_ne, ↓reduceIte]; sym_steps to 0x18; sym_branch hcbz
      · exfalso; simp only [List.length_cons] at *; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
      · sym_steps to 0x30; sym_bind_regs rbEntry; have hloop := drop_mk_loop m physAvail slotsAvail hpl hcode hrt hm (rb0.sp - 48#64) rb0 hsp_al bufPtr rb0.x0 mk rest bufPtr rbEntry (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs); refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; refine reaches_merge_uninit bufPtr (104 * (mk :: rest).length) (104 * (cap - (mk :: rest).length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 * (mk :: rest).length + 104 * (cap - (mk :: rest).length) = 104 * cap by rw [← Nat.mul_add, Nat.add_sub_of_le ‹(mk :: rest).length ≤ cap›]]; sym_pack_post [rb']
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_body ?_; sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; have hr' : rb' = { rb' with sp := rb0.sp - 48#64, x19 := bufPtr, x20 := rb0.x0 } := (by cases rb'; subst hsp' hx19' hx20'; rfl); rw [hr']; sym_steps to 0x88; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_; unpack_cs hcs'; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0xa8; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr (104 * cap) physAvail slotsAvail (48 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
theorem drop_glue_vec_message_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueVecMkAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_vec_message_key_atom_ok m hdrPtr mks physAvail slotsAvail hpl hctx hrt hm
/-! ## 3. `drop_glue<Vec<Chain>>` (`dropGlueVecChainAtom`) -/
@[expose] def dropGlueVecChainSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = hdrPtr⌝ ∗ VecProtoChainOwn block hdrPtr .full chs ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit hdrPtr 24 ∗ heap physAvail slotsAvail
theorem dropGlueVecChainSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (pa sa fn : Nat) : (dropGlueVecChainSpec heap block hdrPtr chs pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueVecChainSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (pa sa fn : Nat) : (dropGlueVecChainSpec heap block hdrPtr chs pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem drop_chain_elem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (x19v x20v x22v elemPtr : BitVec 64) (ch : ProtoChainData) (rb : MachineRegs) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = x19v) (hx20 : rb.x20 = x20v) (hx21 : rb.x21 = elemPtr + 0x30#64) (hx22 : rb.x22 = x22v) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropGlueVecChainAtom.id + 0x38#64) (pl.atomAddr dropGlueVecChainAtom.id + 0x2c#64) (ctx ∗ regsOwn rb ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗ ProtoChainOwn m.Block elemPtr .full ch ∗ m.Heap pa sa)
    (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ rb'.x21 = elemPtr + 0x30#64 ∧ rb'.x22 = x22v ∧ CsAboveX22 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗ ptsToUninit elemPtr 104 ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueVecChainAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_mk := hpl.no_veneers dropGlueVecChainAtom.id 0x28; unfold ReachesAt; sym_open_inv [ProtoChainOwn]
  have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr + 0x30#64, x22 := x22v } := (by cases rb; subst hsp hx19 hx20 hx21 hx22; rfl); rw [hr0]
  seq_vec_cbz (dropGlueVecChainAtom, 0x48, 0x4c, spFrame, 48 + m.freeStackNeed, elemPtr, ch.senderRatchetKey, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = elemPtr + 0x30#64 ∧ r.x22 = x22v ∧ CsAboveX22 rb0 r); sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr + 0x30#64, x22 := x22v } := (by cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl); rw [hr1]
  seq_vec_cbz (dropGlueVecChainAtom, 0x5c, 0x60, spFrame, 48 + m.freeStackNeed, elemPtr + 24#64, ch.senderRatchetKeyPrivate, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = elemPtr + 0x30#64 ∧ r.x22 = x22v ∧ CsAboveX22 rb0 r); sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hx21_2, hx22_2, hcs2⟩
  have hs3 : ReachesAt onExit (pl.atomAddr dropGlueVecChainAtom.id + 0x60#64) (pl.atomAddr dropGlueVecChainAtom.id + 0x24#64) (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗ OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full ch.chainKey ∗ m.Heap pa sa) (∃ₛ rb3, ⌜rb3.sp = spFrame ∧ rb3.x19 = x19v ∧ rb3.x20 = x20v ∧ rb3.x21 = elemPtr + 0x30#64 ∧ rb3.x22 = x22v ∧ CsAboveX22 rb0 rb3⌝ ∗
        regsOwn rb3 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗ ptsToUninit (elemPtr + 72#64) 32 ∗ m.Heap pa sa) := by
    unfold ReachesAt; have hr2 : rb2 = { rb2 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr + 0x30#64, x22 := x22v } := (by cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2; rfl)
    rw [hr2]; cases ch.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x24; refine reaches_forget_niche_tail (elemPtr + 72#64) vecNoneNicheWord 32 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, _, hpad⟩; seq_vec_slt (dropGlueVecChainAtom, 0x74, 0x24, spFrame, 48 + m.freeStackNeed, elemPtr + 72#64, ck.key, fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = elemPtr + 0x30#64 ∧ r.x22 = x22v ∧ CsAboveX22 rb0 r)
      sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hx21_3, hx22_3, hcs3⟩; rw [show (elemPtr + 72#64) + 28#64 = ((elemPtr + 72#64) + 24#64) + 4#64 by bv_omega]; refine reaches_forget_u32_pad4 ((elemPtr + 72#64) + 24#64) ck.index hpad (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (elemPtr + 72#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb3]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_; sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hx21_3, hx22_3, hcs3⟩; have hr3 : rb3 = { rb3 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr + 48#64, x22 := x22v } := (by cases rb3; subst hsp3 hx19_3 hx20_3 hx21_3 hx22_3; rfl); rw [hr3]; sym_steps
  sym_call (drop_glue_vec_message_key_atom_ok m (elemPtr + 48#64) ch.messageKeys pa sa hpl hctx hrt hm); refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit elemPtr 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 72 32 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb4; sym_pack_post [rb4]; prove_cs
private theorem drop_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (x19v x20v : BitVec 64) : ∀ (ch : ProtoChainData) (rest : List ProtoChainData) (elemPtr : BitVec 64) (rb : MachineRegs), (ch :: rest).length < 2 ^ 63 → elemPtr.toNat + 104 * (ch :: rest).length ≤ 2 ^ 64 →
    rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v → rb.x21 = elemPtr + 0x30#64 → rb.x22 = BitVec.ofNat 64 (ch :: rest).length → CsAboveX22 rb0 rb → ReachesAt onExit (pl.atomAddr dropGlueVecChainAtom.id + 0x38#64) (pl.atomAddr dropGlueVecChainAtom.id + 0x7c#64)
    (ctx ∗ regsOwn rb ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗ ProtoChainSliceOwn m.Block elemPtr .full (ch :: rest) ∗ m.Heap pa sa) (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗ ptsToUninit elemPtr (104 * (ch :: rest).length) ∗ m.Heap pa sa)
  | ch, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
    have hcode : ctx ⊢ CodeAtomLoaded dropGlueVecChainAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); unfold ReachesAt; dsimp only [ProtoChainSliceOwn]
    have hone := drop_chain_elem m pa sa hpl hctx hrt hm spFrame rb0 hsp_al x19v x20v (BitVec.ofNat 64 (ch :: rest).length) elemPtr ch rb hsp hx19 hx20 hx21 hx22 hcs0; refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_; sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
    have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr + 0x30#64, x22 := BitVec.ofNat 64 (ch :: rest).length } := (by cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl)
    rw [hr1]; cases rest with
    | nil =>
      simp only [List.length_singleton, ProtoChainSliceOwn, Nat.mul_one]; sym_steps to 0x7c; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons ch2 rest2 =>
      sym_steps to 0x34; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq; have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · have hsub := ofNat64_sub_one (n := (ch :: ch2 :: rest2).length) (by simp) hlen
        have hbnd' : (elemPtr + 104#64).toNat + 104 * (ch2 :: rest2).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]; simp only [List.length_cons] at hbnd ⊢; omega
        sym_bind_regs rbNext; have hih := drop_chain_loop m pa sa hpl hctx hrt hm spFrame rb0 hsp_al x19v x20v ch2 rest2 (elemPtr + 104#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega) hbnd' rfl rfl rfl (by dsimp [rbNext]; bv_omega) (by simpa [List.length_cons] using hsub) (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_; sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; refine reaches_merge_uninit elemPtr 104 (104 * (ch2 :: rest2).length) (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 + 104 * (ch2 :: rest2).length = 104 * (ch :: ch2 :: rest2).length by simp only [List.length_cons]; omega]; sym_pack_post [rb']
theorem drop_glue_vec_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueVecChainAtom.id) ctx (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueVecChainAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_tail := hpl.no_veneers dropGlueVecChainAtom.id 0xa0; apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueVecChainSpec]
  sym_open_inv [VecProtoChainOwn]; subst ‹rb0.x0 = hdrPtr›; sym_stack_alloc 48; rw [show 96 + m.freeStackNeed - 48 = 48 + m.freeStackNeed by omega]
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]; change (rb0.sp.toNat - 48) % 16 = 0; omega); sym_steps to 0x0c; sym_bind_regs rbInit
  have hs_body : ReachesAt onExit (pl.atomAddr dropGlueVecChainAtom.id + 0x0c#64) (pl.atomAddr dropGlueVecChainAtom.id + 0x7c#64) (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed) ∗ ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ m.Block bufPtr (104 * cap)) ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = rb0.sp - 48#64 ∧ rb'.x19 = bufPtr ∧ rb'.x20 = rb0.x0 ∧ CsAboveX22 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed) ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt; cases chs with
    | nil =>
      simp only [List.length_nil, ProtoChainSliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]; sym_steps to 0x7c; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons ch rest =>
      have hc_ne : cap ≠ 0 := (by simp only [List.length_cons] at ‹(ch :: rest).length ≤ cap›; omega); simp only [hc_ne, ↓reduceIte]; sym_steps to 0x18; sym_branch hcbz
      · exfalso; simp only [List.length_cons] at *; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
      · sym_steps to 0x38; sym_bind_regs rbEntry; have hloop := drop_chain_loop m physAvail slotsAvail hpl hctx hrt hm (rb0.sp - 48#64) rb0 hsp_al bufPtr rb0.x0 ch rest bufPtr rbEntry (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs); refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; refine reaches_merge_uninit bufPtr (104 * (ch :: rest).length) (104 * (cap - (ch :: rest).length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 * (ch :: rest).length + 104 * (cap - (ch :: rest).length) = 104 * cap by rw [← Nat.mul_add, Nat.add_sub_of_le ‹(ch :: rest).length ≤ cap›]]; sym_pack_post [rb']
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_body ?_; sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; have hr' : rb' = { rb' with sp := rb0.sp - 48#64, x19 := bufPtr, x20 := rb0.x0 } := (by cases rb'; subst hsp' hx19' hx20'; rfl); rw [hr']; sym_steps to 0x80; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_; unpack_cs hcs'; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0xa0; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr (104 * cap) physAvail slotsAvail (96 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
theorem drop_glue_vec_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueVecChainAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_vec_chain_atom_ok m hdrPtr chs physAvail slotsAvail hpl hctx hrt hm
/-! ## 4. `drop_glue<SessionStructure>` (`dropGlueSessionStructureAtom`, 344B) -/
@[expose] def dropGlueSessionStructureSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 128 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 344 ∗ heap physAvail slotsAvail
theorem dropGlueSessionStructureSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa fn : Nat) : (dropGlueSessionStructureSpec heap block selfPtr sd pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueSessionStructureSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa fn : Nat) : (dropGlueSessionStructureSpec heap block selfPtr sd pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem uninit_of_ppk_tail_none (p : BitVec 64) {padId padEnd : List (BitVec 8)} (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) (hpad4 : padId.length = 4) :
    ((ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId) ∗ ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢ |==> ptsToUninit (p + 24#64) 24 := by
  have h1 : (ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) = ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd) := by
    have h := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 spkId) (bs2 := padEnd) (by simp [hpadEnd]); rw [show (leBytes32 spkId).length = 4 by simp, show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToU64 (p + 32#64) .full ts ∗ ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd)) = ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) := by
    have h := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 ts) (bs2 := leBytes32 spkId ++ padEnd) (by simp [hpadEnd]); rw [show (leBytes64 ts).length = 8 by simp, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega] at h; exact h.symm
  have h0 : (ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId) = ptsTo (p + 24#64) .full (leBytes32 0#32 ++ padId) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := padId) (by simp [hpad4]); rw [show (leBytes32 0#32).length = 4 by simp, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsTo (p + 24#64) .full (leBytes32 0#32 ++ padId) ∗ ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) = ptsTo (p + 24#64) .full ((leBytes32 0#32 ++ padId) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 0#32 ++ padId) (bs2 := leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) (by simp [hpad4, hpadEnd]); rw [show (leBytes32 0#32 ++ padId).length = 8 by simp [hpad4], show (p + 24#64) + 8#64 = p + 32#64 by bv_omega] at h; exact h.symm
  rw [h1, h2, h0, h3]; exact (show ((leBytes32 0#32 ++ padId) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))).length = 24 by simp [hpad4, hpadEnd]) ▸ ptsTo_uninit_of_full (p + 24#64) _
private theorem uninit_of_ppk_tail_some (p : BitVec 64) (id : BitVec 32) {padEnd : List (BitVec 8)} (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) :
    ((ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id) ∗ ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢ |==> ptsToUninit (p + 24#64) 24 := by
  have h1 : (ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) = ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd) := by
    have h := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 spkId) (bs2 := padEnd) (by simp [hpadEnd]); rw [show (leBytes32 spkId).length = 4 by simp, show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToU64 (p + 32#64) .full ts ∗ ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd)) = ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) := by
    have h := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 ts) (bs2 := leBytes32 spkId ++ padEnd) (by simp [hpadEnd]); rw [show (leBytes64 ts).length = 8 by simp, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega] at h; exact h.symm
  have h0 : (ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id) = ptsTo (p + 24#64) .full (leBytes32 1#32 ++ leBytes32 id) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp); rw [show (leBytes32 1#32).length = 4 by simp, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsTo (p + 24#64) .full (leBytes32 1#32 ++ leBytes32 id) ∗ ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) = ptsTo (p + 24#64) .full ((leBytes32 1#32 ++ leBytes32 id) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 1#32 ++ leBytes32 id) (bs2 := leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) (by simp [hpadEnd])
    rw [show (leBytes32 1#32 ++ leBytes32 id).length = 8 by simp, show (p + 24#64) + 8#64 = p + 32#64 by bv_omega] at h; exact h.symm
  rw [h0, h1, h2, h3]
  exact (show ((leBytes32 1#32 ++ leBytes32 id) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))).length = 24 by simp [hpadEnd]) ▸ ptsTo_uninit_of_full (p + 24#64) _
private theorem uninit_of_four_u32 (p : BitVec 64) (v0 v1 v2 v3 : BitVec 32) : (ptsToU32 p .full v0 ∗ ptsToU32 (p + 4#64) .full v1 ∗ ptsToU32 (p + 8#64) .full v2 ∗ ptsToU32 (p + 12#64) .full v3) ⊢ |==> ptsToUninit p 16 := by
  have ha : (ptsToU32 (p + 8#64) .full v2 ∗ ptsToU32 (p + 12#64) .full v3) = ptsTo (p + 8#64) .full (leBytes32 v2 ++ leBytes32 v3) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes32 v2) (bs2 := leBytes32 v3) (by simp); rw [show (leBytes32 v2).length = 4 by simp, show (p + 8#64) + 4#64 = p + 12#64 by bv_omega] at h; exact h.symm
  have hb : (ptsToU32 (p + 4#64) .full v1 ∗ ptsTo (p + 8#64) .full (leBytes32 v2 ++ leBytes32 v3)) = ptsTo (p + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) := by
    have h := ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := leBytes32 v1) (bs2 := leBytes32 v2 ++ leBytes32 v3) (by simp); rw [show (leBytes32 v1).length = 4 by simp, show (p + 4#64) + 4#64 = p + 8#64 by bv_omega] at h; exact h.symm
  have hc : (ptsToU32 p .full v0 ∗ ptsTo (p + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) = ptsTo p .full (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) (by simp); rw [show (leBytes32 v0).length = 4 by simp] at h; exact h.symm
  rw [ha, hb, hc]; exact (show (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))).length = 16 by simp) ▸ ptsTo_uninit_of_full p _
private theorem drop_ss_sender_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (opt : Option ProtoChainData) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX19 rb0 rb) : ReachesAt onExit (pl.atomAddr dropGlueSessionStructureAtom.id + 0x4c#64) (pl.atomAddr dropGlueSessionStructureAtom.id + 0x9c#64)
    (ctx ∗ regsOwn rb ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full opt ∗ m.Heap pa sa) (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = selfPtr ∧ CsAboveX19 rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSessionStructureAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_mk := hpl.no_veneers dropGlueSessionStructureAtom.id 0x98
  unfold ReachesAt; have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]; cases opt with
  | none =>
    dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x9c; refine reaches_forget_niche_tail (selfPtr + 0x90#64) vecNoneNicheWord 104 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  | some ch =>
    dsimp only [OptProtoChainOwn]; sym_open_inv [ProtoChainOwn]
    have hs1 : ReachesAt onExit (pl.atomAddr dropGlueSessionStructureAtom.id + 0x4c#64) (pl.atomAddr dropGlueSessionStructureAtom.id + 0x68#64) (ctx ∗ regsOwn { rb with sp := spFrame, x19 := selfPtr } ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ RustVecU8Own m.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey ∗ m.Heap pa sa)
        (∃ₛ rb1, ⌜rb1.sp = spFrame ∧ rb1.x19 = selfPtr ∧ CsAboveX19 rb0 rb1⌝ ∗ regsOwn rb1 ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ ptsToUninit (selfPtr + 0x90#64) 24 ∗ m.Heap pa sa) := by
      unfold ReachesAt; sym_open_inv [RustVecU8Own]; sym_steps to 0x54; sym_branch hcmn
      · exfalso; rw [ofNat64_add_one_ne_zero ‹cap < 2 ^ 63›] at hcmn; cases hcmn
      · drop_vec_cbz_step dropGlueSessionStructureAtom 0x64 0x68 (selfPtr + 0x90#64)
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_; sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩; have hr1 : rb1 = { rb1 with sp := spFrame, x19 := selfPtr } := (by cases rb1; subst hsp1 hx19_1; rfl); rw [hr1]
    seq_vec_cbz (dropGlueSessionStructureAtom, 0x78, 0x7c, spFrame, 96 + m.freeStackNeed, (selfPtr + 0x90#64) + 24#64, ch.senderRatchetKeyPrivate, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r); sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
    have hs3 : ReachesAt onExit (pl.atomAddr dropGlueSessionStructureAtom.id + 0x7c#64) (pl.atomAddr dropGlueSessionStructureAtom.id + 0x94#64) (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ OptProtoChainKeyOwn m.Block ((selfPtr + 0x90#64) + 72#64) .full ch.chainKey ∗ m.Heap pa sa)
        (∃ₛ rb3, ⌜rb3.sp = spFrame ∧ rb3.x19 = selfPtr ∧ CsAboveX19 rb0 rb3⌝ ∗ regsOwn rb3 ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ ptsToUninit ((selfPtr + 0x90#64) + 72#64) 32 ∗ m.Heap pa sa) := by
      unfold ReachesAt; have hr2 : rb2 = { rb2 with sp := spFrame, x19 := selfPtr } := by cases rb2; subst hsp2 hx19_2; rfl
      rw [hr2]; cases ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x94; refine reaches_forget_niche_tail ((selfPtr + 0x90#64) + 72#64) vecNoneNicheWord 32 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
      | some ck =>
        dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, _, hpad⟩; seq_vec_slt (dropGlueSessionStructureAtom, 0x90, 0x94, spFrame, 96 + m.freeStackNeed, (selfPtr + 0x90#64) + 72#64, ck.key, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r); sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
        rw [show ((selfPtr + 0x90#64) + 72#64) + 28#64 = (((selfPtr + 0x90#64) + 72#64) + 24#64) + 4#64 by bv_omega]; refine reaches_forget_u32_pad4 (((selfPtr + 0x90#64) + 72#64) + 24#64) ck.index hpad (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit ((selfPtr + 0x90#64) + 72#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb3]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_; sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩; have hr3 : rb3 = { rb3 with sp := spFrame, x19 := selfPtr } := (by cases rb3; subst hsp3 hx19_3; rfl); rw [hr3]; sym_steps; rw [show (selfPtr + 0x90#64) + 48#64 = selfPtr + 0xc0#64 by bv_omega]
    sym_call (drop_glue_vec_message_key_atom_ok m (selfPtr + 0xc0#64) ch.messageKeys pa sa hpl hctx hrt hm); rw [show selfPtr + 0xc0#64 = (selfPtr + 0x90#64) + 48#64 by bv_omega]; refine reaches_merge_uninit (selfPtr + 0x90#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (selfPtr + 0x90#64) 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (selfPtr + 0x90#64) 72 32 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb4; sym_pack_post [rb4]; prove_cs
private theorem drop_ss_pending_pre_key {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded dropGlueSessionStructureAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (opt : Option ProtoPendingPreKeyData) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX19 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropGlueSessionStructureAtom.id + 0xa4#64) (pl.atomAddr dropGlueSessionStructureAtom.id + 0xbc#64) (ctx ∗ regsOwn rb ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full opt ∗ m.Heap pa sa)
    (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = selfPtr ∧ CsAboveX19 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ ptsToUninit (selfPtr + 0xf8#64) 48 ∗ m.Heap pa sa) := by
  unfold ReachesAt; have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]; cases opt with
  | none =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0xbc; refine reaches_forget_niche_tail (selfPtr + 0xf8#64) vecNoneNicheWord 48 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  | some p =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨padEnd, _, hpadEnd⟩; seq_vec_slt (dropGlueSessionStructureAtom, 0xb8, 0xbc, spFrame, 96 + m.freeStackNeed, selfPtr + 0xf8#64, p.baseKey, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r); sym_open_inv as ⟨rb6, hsp6, hx19_6, hcs6⟩
    cases p.preKeyId with
    | none =>
      dsimp only; sym_open_inv as ⟨padId, hpad4⟩
      refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ (uninit_of_ppk_tail_none (selfPtr + 0xf8#64) p.timestamp p.signedPreKeyId hpadEnd hpad4)) (bupd_frame_r _ _))) ?_
      refine reaches_merge_uninit (selfPtr + 0xf8#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb6]
    | some id =>
      dsimp only
      refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ (uninit_of_ppk_tail_some (selfPtr + 0xf8#64) id p.timestamp p.signedPreKeyId hpadEnd)) (bupd_frame_r _ _))) ?_
      refine reaches_merge_uninit (selfPtr + 0xf8#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb6]
private theorem drop_ss_pending_kyber {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded dropGlueSessionStructureAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (opt : Option ProtoPendingKyberData) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX19 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropGlueSessionStructureAtom.id + 0xbc#64) (pl.atomAddr dropGlueSessionStructureAtom.id + 0xd4#64) (ctx ∗ regsOwn rb ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full opt ∗ m.Heap pa sa)
    (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = selfPtr ∧ CsAboveX19 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ ptsToUninit (selfPtr + 0x128#64) 32 ∗ m.Heap pa sa) := by
  unfold ReachesAt; have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]; cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0xd4; refine reaches_forget_niche_tail (selfPtr + 0x128#64) vecNoneNicheWord 32 (by sep_frame; exact Entails.rfl) (by omega) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  | some p =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨pad, _, hpad⟩; seq_vec_slt (dropGlueSessionStructureAtom, 0xd0, 0xd4, spFrame, 96 + m.freeStackNeed, selfPtr + 0x128#64, p.ciphertext, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r); sym_open_inv as ⟨rb7, hsp7, hx19_7, hcs7⟩
    rw [show (selfPtr + 0x128#64) + 28#64 = ((selfPtr + 0x128#64) + 24#64) + 4#64 by bv_omega]; refine reaches_forget_u32_pad4 ((selfPtr + 0x128#64) + 24#64) p.preKeyId hpad (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (selfPtr + 0x128#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb7]
private theorem drop_ss_prefix {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hcode : ctx ⊢ CodeAtomLoaded dropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (sd : ProtoSessionData) (hsp : rb.sp = spFrame) (hx0 : rb.x0 = selfPtr) (hcs0 : CsAboveX19 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropGlueSessionStructureAtom.id + 0x0c#64) (pl.atomAddr dropGlueSessionStructureAtom.id + 0xa4#64) (ctx ∗ regsOwn rb ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ RustVecU8Own m.Block selfPtr .full sd.localIdentityPublic ∗ RustVecU8Own m.Block (selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
    RustVecU8Own m.Block (selfPtr + 0x30#64) .full sd.rootKey ∗ VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full sd.receiverChains ∗ OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗ m.Heap pa sa) (∃ₛ rb5 : MachineRegs, ⌜rb5.sp = spFrame ∧ rb5.x19 = selfPtr ∧ CsAboveX19 rb0 rb5⌝ ∗
    regsOwn rb5 ∗ StackBelow spFrame (96 + m.freeStackNeed) ∗ ptsToUninit selfPtr 96 ∗ ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap pa sa) := by
  have hven_vc := hpl.no_veneers dropGlueSessionStructureAtom.id 0xa0
  unfold ReachesAt; have hr0 : rb = { rb with sp := spFrame, x0 := selfPtr } := by cases rb; subst hsp hx0; rfl
  rw [hr0]; seq_vec_cbz (dropGlueSessionStructureAtom, 0x20, 0x24, spFrame, 96 + m.freeStackNeed, selfPtr, sd.localIdentityPublic, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r); sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spFrame, x19 := selfPtr } := (by cases rb1; subst hsp1 hx19_1; rfl); rw [hr1]; seq_vec_cbz (dropGlueSessionStructureAtom, 0x34, 0x38, spFrame, 96 + m.freeStackNeed, selfPtr + 0x18#64, sd.remoteIdentityPublic, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩; have hr2 : rb2 = { rb2 with sp := spFrame, x19 := selfPtr } := (by cases rb2; subst hsp2 hx19_2; rfl); rw [hr2]
  seq_vec_cbz (dropGlueSessionStructureAtom, 0x48, 0x4c, spFrame, 96 + m.freeStackNeed, selfPtr + 0x30#64, sd.rootKey, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX19 rb0 r); sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  have hs4 := drop_ss_sender_chain m pa sa hpl hctx hrt hm spFrame selfPtr rb0 rb3 hsp_al sd.senderChain hsp3 hx19_3 hcs3; refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs4 ?_; sym_open_inv as ⟨rb4, hsp4, hx19_4, hcs4⟩
  have hr4 : rb4 = { rb4 with sp := spFrame, x19 := selfPtr } := (by cases rb4; subst hsp4 hx19_4; rfl); rw [hr4]; sym_steps; sym_call (drop_glue_vec_chain_atom_ok m (selfPtr + 0x48#64) sd.receiverChains pa sa hpl hctx hrt hm); refine reaches_merge_uninit selfPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit selfPtr 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit selfPtr 72 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb5; sym_pack_post [rb5]; prove_cs
theorem drop_glue_session_structure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueSessionStructureAtom.id) ctx (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSessionStructureAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_tail := hpl.no_veneers dropGlueSessionStructureAtom.id 0x100; apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSessionStructureSpec]
  sym_open_inv [SessionStructureOwn]; subst ‹rb0.x0 = selfPtr›; sym_stack_alloc 32; rw [show 128 + m.freeStackNeed - 32 = 96 + m.freeStackNeed by omega]
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]; change (rb0.sp.toNat - 32) % 16 = 0; omega); let pa := physAvail; let sa := slotsAvail; sym_steps to 0x0c; sym_bind_regs rbInit
  have hs0 := drop_ss_prefix m pa sa hpl hctx hcode hrt hm (rb0.sp - 32#64) rb0.x0 rb0 rbInit hsp_al sd rfl rfl (by prove_cs); refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs0 ?_; sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
  have hs6 := drop_ss_pending_pre_key m pa sa hpl hcode hrt hm (rb0.sp - 32#64) rb0.x0 rb0 rb5 hsp_al sd.pendingPreKey hsp5 hx19_5 hcs5; refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs6 ?_; sym_open_inv as ⟨rb6, hsp6, hx19_6, hcs6⟩
  have hs7 := drop_ss_pending_kyber m pa sa hpl hcode hrt hm (rb0.sp - 32#64) rb0.x0 rb0 rb6 hsp_al sd.pendingKyberPreKey hsp6 hx19_6 hcs6; refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs7 ?_; sym_open_inv as ⟨rb7, hsp7, hx19_7, hcs7⟩
  have hr7 : rb7 = { rb7 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := (by cases rb7; subst hsp7 hx19_7; rfl); rw [hr7]; seq_vec_cbz (dropGlueSessionStructureAtom, 0xe4, 0xe8, rb0.sp - 32#64, 96 + m.freeStackNeed, rb0.x0 + 0x60#64, sd.aliceBaseKey, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb8, hsp8, hx19_8, hcs8⟩; rw [show rb0.x0 + 0x14c#64 = (rb0.x0 + 0x148#64) + 4#64 by bv_omega, show rb0.x0 + 0x150#64 = (rb0.x0 + 0x148#64) + 8#64 by bv_omega, show rb0.x0 + 0x154#64 = (rb0.x0 + 0x148#64) + 12#64 by bv_omega]
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ (uninit_of_four_u32 (rb0.x0 + 0x148#64) sd.sessionVersion sd.previousCounter sd.remoteRegistrationId sd.localRegistrationId)) (bupd_frame_r _ _))) ?_
  refine reaches_merge_uninit rb0.x0 96 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (rb0.x0 + 0x90#64) 104 48 (by decide) (by rw [show (rb0.x0 + 0x90#64) + 104#64 = rb0.x0 + 0xf8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 152 32 (by decide) (by rw [show (rb0.x0 + 0x90#64) + 152#64 = rb0.x0 + 0x128#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 184 16 (by decide) (by rw [show (rb0.x0 + 0x90#64) + 184#64 = rb0.x0 + 0x148#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_; sym_open_inv [RustVecU8Own]; have hr8 : rb8 = { rb8 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := (by cases rb8; subst hsp8 hx19_8; rfl)
  rw [hr8]; sym_steps to 0xec; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free; refine reaches_forget_vecHdr24 (rb0.x0 + 0x78#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit rb0.x0 120 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 200 (by decide) (by sep_frame; exact Entails.rfl) ?_; unpack_cs hcs8; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]; refine reaches_forget_vec_data bufPtr cap sd.pqRatchetState (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x100; sym_stack_free; refine reaches_forget_vecHdr24 (rb0.x0 + 0x78#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 120 24 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit rb0.x0 144 200 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr cap physAvail slotsAvail (128 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)
theorem drop_glue_session_structure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueSessionStructureAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_session_structure_atom_ok m selfPtr sd physAvail slotsAvail hpl hctx hrt hm
/-! ## 5. `drop_glue<prost::error::DecodeError>` (`dropGlueDecodeErrorAtom`, 72B `Box<Inner>`) -/
private theorem prostStackBytes_len : ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl
  | e :: es => by simp only [prostStackBytes, prostStackEntryBytes, List.length_append, List.length_cons, Carbon.length_leBytes64, prostStackBytes_len es]; omega
private theorem speTag_decode_facts {k : Nat} (hk : k < 11) : (speTagBaseWord + BitVec.ofNat 64 k).msb = true ∧ (speTagBaseWord + BitVec.ofNat 64 k) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 k ∧ decide (11#64 ≤ BitVec.ofNat 64 k) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | n + 11 => omega
private theorem lsl5_mul32 {cap : Nat} (h : 32 * cap ≤ MAX_MALLOC_REQ) : BitVec.ofNat 64 cap <<< 5 = BitVec.ofNat 64 (32 * cap) := by have h63 : MAX_MALLOC_REQ < 2 ^ 63 := (by decide); apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
@[expose] def dropGlueDecodeErrorInnerSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = boxPtr ∧ ProstKindNonOwning kindBytes⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail
theorem dropGlueDecodeErrorInnerSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) (pa sa fn : Nat) :
    (dropGlueDecodeErrorInnerSpec heap block boxPtr kindBytes cap es pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueDecodeErrorInnerSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) (pa sa fn : Nat) :
    (dropGlueDecodeErrorInnerSpec heap block boxPtr kindBytes cap es pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem drop_glue_decode_error_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueDecodeErrorAtom.id) ctx
    (dropGlueDecodeErrorInnerSpec m.Heap m.Block boxPtr kindBytes cap es physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueDecodeErrorAtom pl := Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel); have hven_stack := hpl.no_veneers dropGlueDecodeErrorAtom.id 0x44; have hven_box := hpl.no_veneers dropGlueDecodeErrorAtom.id 0x5c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueDecodeErrorInnerSpec]; sym_open_inv [ProstDecodeErrorInnerOwn]
  rcases ‹ProstKindNonOwning kindBytes› with ⟨hkind48, k, hk11, htake8⟩; subst ‹rb0.x0 = boxPtr›
  have hsplit_kind : ptsTo (rb0.x0 + 24#64) .full kindBytes = (ptsToU64 (rb0.x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗ ptsTo (rb0.x0 + 32#64) .full (kindBytes.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 kindBytes, htake8]
    have h := ptsTo_append (addr := rb0.x0 + 24#64) (dq := .full) (bs1 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)) (bs2 := kindBytes.drop 8) (by simp [hkind48])
    rwa [show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)).length = 8 by simp, show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega] at h
  sep_rw [Entails.of_eq hsplit_kind]; obtain ⟨hmsb, hxor, hcs_false⟩ := speTag_decode_facts hk11; sym_stack_alloc 32; sym_steps to 0x2c; sym_branch hbhs
  · exfalso; rw [hxor, hcs_false] at hbhs; cases hbhs
  · dsimp only [ProstStackBufOwn]; by_cases hcap_pos : 0 < cap
    · simp only [hcap_pos, ↓reduceIte]; sym_open_inv as ⟨hesCap, h32Max, hstNe, _, _, hstBnd⟩; have h63 : MAX_MALLOC_REQ < 2 ^ 63 := (by decide); have hc_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := (by rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega); sym_steps to 0x34; sym_branch hcbz
      refine reaches_forget_ptsTo stackPtr (32 * es.length) (by sep_frame; exact Entails.rfl) (prostStackBytes_len es) ?_; refine reaches_merge_uninit stackPtr (32 * es.length) (32 * cap - 32 * es.length) (by omega) (by sep_frame; exact Entails.rfl) ?_; rw [show 32 * es.length + (32 * cap - 32 * es.length) = 32 * cap by omega]
      sym_steps; rw [lsl5_mul32 h32Max]; sym_call (dealloc_no_refund_in_runtime_ctx m stackPtr (32 * cap) physAvail slotsAvail hpl hrt hm); sym_steps to 0x5c; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_niche_tail (rb0.x0 + 24#64) _ 48 (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) (by simp [hkind48]) ?_; refine reaches_merge_uninit rb0.x0 24 48 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
      exact Reaches.mono_post (fun _ => by simp only [emp_sepConj]; exact Entails.rfl) (reaches_finish_tail_dealloc (R := emp) m rb0 rbTail rb0.x0 72 physAvail slotsAvail (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹rb0.x0 ≠ 0#64›, rfl⟩ (by sep_frame))
    · have hc0 : cap = 0 := (by omega); subst hc0; simp only [Nat.lt_irrefl, ↓reduceIte]; sym_open_inv as ⟨_, _⟩; sym_steps to 0x5c; sym_stack_free; refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_niche_tail (rb0.x0 + 24#64) _ 48 (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) (by simp [hkind48]) ?_; refine reaches_merge_uninit rb0.x0 24 48 (by decide) (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbTail
      exact Reaches.mono_post (fun _ => by simp only [emp_sepConj]; exact Entails.rfl) (reaches_finish_tail_dealloc (R := emp) m rb0 rbTail rb0.x0 72 physAvail slotsAvail (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹rb0.x0 ≠ 0#64›, rfl⟩ (by sep_frame))
theorem drop_glue_decode_error_inner_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueDecodeErrorAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueDecodeErrorInnerSpec m.Heap m.Block boxPtr kindBytes cap es physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_decode_error_inner_atom_ok m boxPtr kindBytes cap es physAvail slotsAvail hpl hctx hrt hm
@[expose] def dropGlueDecodeErrorBoxSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec := { stackNeed := 32 + freeStackNeed, pre := fun rb => ⌜rb.x0 = boxPtr⌝ ∗ ProstDecodeErrorBoxOwn block maxStackCap boxPtr ∗ heap physAvail slotsAvail, post := fun _ _ => heap physAvail slotsAvail }
theorem dropGlueDecodeErrorBoxSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (maxStackCap pa sa fn : Nat) : (dropGlueDecodeErrorBoxSpec heap block boxPtr maxStackCap pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueDecodeErrorBoxSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (maxStackCap pa sa fn : Nat) : (dropGlueDecodeErrorBoxSpec heap block boxPtr maxStackCap pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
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
private theorem spe_snf_some_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) ∧ ConditionHolds .HI (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := (by rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl)
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := (by rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb); have hlt35 : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) := (by rw [BitVec.lt_def, show (35#64 : BitVec 64).toNat = 35 from rfl]; omega)
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := (by rw [ofNat64_sub_one h1 h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hcs : (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false; rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]; exact decide_eq_false (by omega)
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
theorem dropGlueSpeValSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (pa sa fn : Nat) : (dropGlueSpeValSpec heap block selfPtr rv pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueSpeValSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (pa sa fn : Nat) : (dropGlueSpeValSpec heap block selfPtr rv pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem spe_jt_19_const {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded dropGlueSpeAtom pl) (hro : ctx ⊢ RODataAtomLoaded dropGlueSpeJtAtom pl) (rb0 rbInit : MachineRegs) (w : BitVec 64)
    (hsp : rbInit.sp = rb0.sp - 32#64) (hcs0 : CsAboveX19 rb0 rbInit) (hlt_f : ¬ ((w ^^^ 0x8000000000000000#64) < 35#64)) (hhi_t : ConditionHolds .HI (Carbon.addPState (w - 1#64) 3#64) = true) : ReachesAt onExit (pl.atomAddr dropGlueSpeAtom.id + 0x0c#64) (pl.atomAddr dropGlueSpeAtom.id + 0xac#64)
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
theorem dropGlueSpeAnySpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (pa sa fn : Nat) : (dropGlueSpeAnySpec heap block selfPtr pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueSpeAnySpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (pa sa fn : Nat) : (dropGlueSpeAnySpec heap block selfPtr pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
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
theorem dropGlueSpeSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (err : SignalProtocolError) (pa sa fn : Nat) : (dropGlueSpeSpec heap block selfPtr err pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem dropGlueSpeSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (err : SignalProtocolError) (pa sa fn : Nat) : (dropGlueSpeSpec heap block selfPtr err pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem drop_glue_spe_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeSpec]; sym_open_inv [SignalProtocolErrorOwn]; have hcall := drop_glue_spe_val_atom_ok m selfPtr rv physAvail slotsAvail hpl hctx hrt hm rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _); dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_true ‹rb0.x0 = selfPtr›]; sep_frame) hcall
theorem drop_glue_spe_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (err : SignalProtocolError) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr dropGlueSpeAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr sym) ctx (dropGlueSpeSpec m.Heap m.Block selfPtr err physAvail slotsAvail m.freeStackNeed) := by rw [hsym]; exact drop_glue_spe_atom_ok m selfPtr err physAvail slotsAvail hpl hctx hrt hm
end LibsignalBinary.Proofs.Protocol.DropGlue
