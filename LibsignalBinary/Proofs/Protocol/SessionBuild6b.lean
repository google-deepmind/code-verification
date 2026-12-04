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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild6a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionBuild5a

/-!
# `SessionState::with_receiver_chain` Pop-Front Continuation (`Protocol.SessionBuild6b`, `P059`)

Continuation lemmas for the `len ≥ 5` (`MAX_RECEIVER_CHAINS = 5`) branch (`+0x110 .. +0x390`) of
`P059` `SessionState::with_receiver_chain` under `MaxLogOffCtx pl` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild6b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches ReachesAt
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists sepExists_intro
  emp_sepConj
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memmoveAtom memmoveInBufSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own ProtoChainData
  OptProtoChainKeyOwn ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn rawVecGrowOneCap grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (drop_glue_vec_message_key_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_forget_ptsTo reaches_merge_uninit
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  dealloc_no_refund_in_rt reaches_bind_framed reaches_push_past_ctx_regs
  reaches_forget_vecHdr24 reaches_forget_vec_data reaches_forget_niche_tail
  reaches_forget_u32_pad4 slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (
  sessionWithReceiverChainAtom chainGrowPhysNeed chainGrowSlotsNeed
  ProtoChainCap0Own unpack_protoChain_with_headCap unpack_protoChainSlice
  split_104_8_6x16 ptsTo_104_split_7 writeSlice_erase_104 memmove_in_buf_in_ctx
)

/-! ## 1. Pure 128-Bit Chunk & Address Helpers -/

private theorem le128_w128_exact {c : List (BitVec 8)} (hc : c.length = 16) :
    leBytes128 (word128OfBytesLE c 0) = c := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, ← hc, List.take_length]

private theorem le128_w128_pair_0 {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb]), List.drop_zero,
      List.take_append_of_le_length (by omega), ← ha, List.take_length]

private theorem le128_w128_pair_16 {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb]),
      ← ha, List.drop_left, ha, ← hb, List.take_length]

private theorem madd_len_104 (len : Nat) :
    let w8 := BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)
    (18446744073709551512#64 : BitVec 64) + BitVec.ofNat 64 (len + 1) * w8 =
      BitVec.ofNat 64 (104 * len) ∧
    BitVec.ofNat 64 (len + 1) * w8 + (18446744073709551512#64 : BitVec 64) =
      BitVec.ofNat 64 (104 * len) := by
  intro w8
  have hw8 : w8 = BitVec.ofNat 64 104 := rfl
  have hmul : BitVec.ofNat 64 (len + 1) * w8 = BitVec.ofNat 64 (104 * len) + 104#64 := by
    rw [hw8, ← BitVec.ofNat_mul, show (len + 1) * 104 = 104 * len + 104 by omega,
        BitVec.ofNat_add]
  rw [hmul]
  exact ⟨by bv_omega, by bv_omega⟩

private theorem add_sp_off_bnd {sp : BitVec 64} {off k : Nat}
    (hsp : sp.toNat + 368 ≤ 2 ^ 64) (ho : off < 2 ^ 64 := by decide)
    (hk : off + k ≤ 368 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + k ≤ 2 ^ 64 := by
  by_cases hk0 : k = 0
  · subst hk0; have := (sp + BitVec.ofNat 64 off).isLt; omega
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
    have hlt : sp.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by rw [hoff]; omega
    rw [BitVec.toNat_add_of_lt hlt, hoff]; omega

private theorem rem_merge_104 {len cap : Nat} (hcap : len + 1 ≤ cap) (h63 : 104 * cap < 2 ^ 63) :
    104 * (len + 1) = 104 * len + 104 ∧
    104 + 104 * (cap - (len + 1)) = 104 * (cap - len) ∧
    104 + 104 * (cap - (len + 1)) ≤ 2 ^ 64 :=
  ⟨by omega, by omega, by omega⟩

/-! ## 2. Stack Drop of Popped `ch0` (`+0x344 .. +0x390`) -/

theorem with_receiver_drop_stack_ch0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (_hsp_al : spFrame.toNat % 16 = 0)
    (cap0 : Nat) (ch0 : ProtoChainData)
    (hsp0 : rb0.sp = spFrame) (hx23_0 : rb0.x23 = BitVec.ofNat 64 cap0) :
    ReachesAt onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0x344#64)
      (pl.atomAddr sessionWithReceiverChainAtom.id + 0x390#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ProtoChainCap0Own m.Block (spFrame + 0x38#64) cap0 ch0 ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (spFrame + 0x38#64) 104 ∗ m.Heap pa sa) := by
  have hv354 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x354
  have hv368 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x368
  have hv380 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x380
  have hv38c := hpl.no_veneers sessionWithReceiverChainAtom.id 0x38c
  unfold ReachesAt
  have hr0 : rb0 = { rb0 with sp := spFrame, x23 := BitVec.ofNat 64 cap0 } := by
    cases rb0; subst hsp0 hx23_0; rfl
  dsimp only [ProtoChainCap0Own]
  sym_open_inv as ⟨_hbnd104⟩
  -- 1. Drop `ch0.senderRatchetKey` at `spFrame + 0x38` (`+0x344 .. +0x358`)
  have hs1 : ReachesAt onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0x344#64)
      (pl.atomAddr sessionWithReceiverChainAtom.id + 0x358#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        RustVecU8CapOwn m.Block (spFrame + 0x38#64) .full cap0 ch0.senderRatchetKey ∗ m.Heap pa sa)
      (∃ₛ rb1, ⌜CalleeSavedPreserved rb0 rb1⌝ ∗ regsOwn rb1 ∗
        StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (spFrame + 0x38#64) 24 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    rw [hr0]
    dsimp only [RustVecU8CapOwn]
    sym_open_inv as ⟨bufPtr, _, hle, hc63, _hne, _⟩
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    sym_branch hcbz
    · have hc0 : cap0 = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_vecHdr24 (spFrame + 0x38#64) _ _ _
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_pack_post
    · have hc_ne : cap0 ≠ 0 := fun h0 => by subst h0; simp at hcbz
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap0 _ hle (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_push_past_ctx_regs ?_
      sym_steps to 0x354
      sym_call (dealloc_no_refund_in_rt m bufPtr cap0 pa sa hpl hrt hm)
      refine reaches_forget_vecHdr24 (spFrame + 0x38#64) _ _ _
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_pack_post
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
  sym_open_inv as ⟨rb1, hcs1⟩
  -- 2. Drop `ch0.senderRatchetKeyPrivate` at `spFrame + 0x50` (`+0x358 .. +0x36c`)
  have hs2 : ReachesAt onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0x358#64)
      (pl.atomAddr sessionWithReceiverChainAtom.id + 0x36c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        RustVecU8Own m.Block ((spFrame + 0x38#64) + 24#64) .full ch0.senderRatchetKeyPrivate ∗
        m.Heap pa sa)
      (∃ₛ rb2, ⌜CalleeSavedPreserved rb0 rb2⌝ ∗ regsOwn rb2 ∗
        StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit ((spFrame + 0x38#64) + 24#64) 24 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hsp1 : rb1.sp = spFrame := hcs1.sp_eq.trans hsp0
    have hr1 : rb1 = { rb1 with sp := spFrame } := by cases rb1; subst hsp1; rfl
    rw [hr1]
    dsimp only [RustVecU8Own]
    sym_open_inv as ⟨cap, bufPtr, _, hle, hc63, _hne, _⟩
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x35c
    sym_branch hcbz
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_vecHdr24 (spFrame + 0x50#64) _ _ _
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_pack_post
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap _ hle (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_push_past_ctx_regs ?_
      sym_steps to 0x368
      sym_call (dealloc_no_refund_in_rt m bufPtr cap pa sa hpl hrt hm)
      refine reaches_forget_vecHdr24 (spFrame + 0x50#64) _ _ _
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_pack_post
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs2 ?_
  sym_open_inv as ⟨rb2, hcs2⟩
  -- 3. Drop `ch0.chainKey` at `spFrame + 0x80` (`+0x36c .. +0x384`)
  have hs3 : ReachesAt onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0x36c#64)
      (pl.atomAddr sessionWithReceiverChainAtom.id + 0x384#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        OptProtoChainKeyOwn m.Block ((spFrame + 0x38#64) + 72#64) .full ch0.chainKey ∗
        m.Heap pa sa)
      (∃ₛ rb3, ⌜CalleeSavedPreserved rb0 rb3⌝ ∗ regsOwn rb3 ∗
        StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit ((spFrame + 0x38#64) + 72#64) 32 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hsp2 : rb2.sp = spFrame := hcs2.sp_eq.trans hsp0
    have hr2 : rb2 = { rb2 with sp := spFrame } := by cases rb2; subst hsp2; rfl
    rw [hr2]
    cases ch0.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]
      sym_open_inv as ⟨tail, _, htail⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x384
      refine reaches_forget_niche_tail (spFrame + 0x80#64) vecNoneNicheWord 32
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (by omega) ?_
      sym_pack_post
    | some ck0 =>
      dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
      sym_open_inv as ⟨pad, cap, bufPtr, _, hpad, _, hle, hc63, _hne, _⟩
      simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x374
      sym_branch hlt
      · have hc0 : cap = 0 := (slt_one_eq_true_iff hc63).mp hlt
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (spFrame + 0x80#64) _ _ _
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u32_pad4 (spFrame + 0x98#64) ck0.index hpad
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spFrame + 0x80#64) 24 8 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_pack_post
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap _ hle (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_push_past_ctx_regs ?_
        sym_steps to 0x380
        sym_call (dealloc_no_refund_in_rt m bufPtr cap pa sa hpl hrt hm)
        refine reaches_forget_vecHdr24 (spFrame + 0x80#64) _ _ _
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u32_pad4 (spFrame + 0x98#64) ck0.index hpad
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spFrame + 0x80#64) 24 8 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_pack_post
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
  sym_open_inv as ⟨rb3, hcs3⟩
  -- 4. Drop `ch0.messageKeys` at `spFrame + 0x68` (`+0x384 .. +0x390`)
  have hsp3 : rb3.sp = spFrame := hcs3.sp_eq.trans hsp0
  have hr3 : rb3 = { rb3 with sp := spFrame } := by cases rb3; subst hsp3; rfl
  rw [hr3]
  sym_steps to 0x38c
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (drop_glue_vec_message_key_atom_ok m (spFrame + 0x68#64) ch0.messageKeys pa sa
    hpl hdrop hrt hm)
  refine reaches_merge_uninit (spFrame + 0x38#64) 24 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spFrame + 0x38#64) 48 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spFrame + 0x38#64) 72 32 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_pack_post

/-! ## 3. Full Pop-Front Shift & Drop (`+0x110 .. +0x390`) -/

set_option maxHeartbeats 400000 in
theorem with_receiver_pop_front {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (spFrame selfPtr bufPtr : BitVec 64) (rb0 : MachineRegs)
    (len cap : Nat) (ch0 : ProtoChainData) (tailChs : List ProtoChainData)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hsp_bnd : spFrame.toNat + 368 ≤ 2 ^ 64)
    (hcap_ge : len + 1 ≤ cap)
    (hcap_63 : 104 * cap < 2 ^ 63)
    (hbuf_bnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64)
    (htail_len : tailChs.length = len)
    (hsp0 : rb0.sp = spFrame)
    (hx29_0 : rb0.x29 = spFrame + 0x110#64)
    (hx19_0 : rb0.x19 = selfPtr)
    (hx21_0 : rb0.x21 = BitVec.ofNat 64 len)
    (hx22_0 : rb0.x22 = bufPtr)
    (hx25_0 : rb0.x25 = BitVec.ofNat 64 (len + 1))
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide)
    (hndef_memcpy : pl.undefWeak "memcpy" = false := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    ReachesAt onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0x110#64)
      (pl.atomAddr sessionWithReceiverChainAtom.id + 0x390#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (spFrame + 0x38#64) 104 ∗
        ptsToUninit (spFrame + 0xa0#64) 96 ∗
        ptsToU64 (selfPtr + 0x58#64) .full (BitVec.ofNat 64 (len + 1)) ∗
        ProtoChainOwn m.Block bufPtr .full ch0 ∗
        ProtoChainSliceOwn m.Block (bufPtr + 104#64) .full tailChs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap - (len + 1))) ∗
        m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spFrame ∧ rb'.x19 = selfPtr ∧ rb'.x20 = rb0.x20 ∧
          rb'.x27 = rb0.x27 ∧ SimdCsEq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (spFrame + 0x38#64) 104 ∗
        ptsToUninit (spFrame + 0xa0#64) 96 ∗
        ptsToU64 (selfPtr + 0x58#64) .full (BitVec.ofNat 64 len) ∗
        ProtoChainSliceOwn m.Block bufPtr .full tailChs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * len)) (104 * (cap - len)) ∗
        m.Heap pa sa) := by
  have hv314 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x314
  have _ := hlog_align; have _ := hlog_bnd
  unfold ReachesAt
  have hr0 : rb0 =
      { rb0 with
        sp := spFrame
        x29 := spFrame + 0x110#64
        x19 := selfPtr
        x21 := BitVec.ofNat 64 len
        x22 := bufPtr
        x25 := BitVec.ofNat 64 (len + 1) } := by
    cases rb0
    dsimp only at hsp0 hx29_0 hx19_0 hx21_0 hx22_0 hx25_0
    subst hx29_0 hx19_0 hx21_0 hx22_0 hx25_0
    cases hsp0
    rfl
  rw [hr0]
  -- 1. Check `MAX_LOG_LEVEL_FILTER == 0 < 3` (`+0x110 .. +0x120 -> +0x2cc`)
  have hlog_pts : ctx ⊢ ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) :=
    hlog
  sym_steps to 0x118
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x120
  sym_branch hblo
  · -- `+0x2cc`: unpack `ch0` and `tailChs` into contiguous bytes
    have hu_ch0 := unpack_protoChain_with_headCap m.Block bufPtr ch0
    have htail_bnd : 104 * tailChs.length ≤ 2 ^ 64 := by rw [htail_len]; omega
    have hu_tail := unpack_protoChainSlice m.Block tailChs (bufPtr + 104#64) htail_bnd
    sep_rw [hu_ch0]; sep_rw [hu_tail]
    refine reaches_push_past_ctx_regs ?_
    refine reaches_push_past_ctx_regs ?_
    sym_open_inv as ⟨tailBs, H_tail, cap0, ch0Bs, H_ch0,
      htail_bs_len, hpack_tail, hch0_104, hcap0_63, hch0_take, hpack_ch0⟩
    rw [htail_len] at htail_bs_len hpack_tail
    rcases split_104_8_6x16 hch0_104 hch0_take with
      ⟨c1, c2, c3, c4, c5, c6, hc1, hc2, hc3, hc4, hc5, hc6, hch0_eq⟩
    have hsplit_buf := ptsTo_104_split_7 bufPtr (BitVec.ofNat 64 cap0)
      c1 c2 c3 c4 c5 c6 hc1 hc2 hc3 hc4 hc5 hc6
    rw [hch0_eq, hsplit_buf]
    have hsplit_tmp96 : ptsToUninit (spFrame + 0xa0#64) 96 =
        (ptsToUninit (spFrame + 0xa0#64) 16 ∗
         ptsToUninit (spFrame + 0xb0#64) 16 ∗
         ptsToUninit (spFrame + 0xc0#64) 16 ∗
         ptsToUninit (spFrame + 0xd0#64) 16 ∗
         ptsToUninit (spFrame + 0xe0#64) 16 ∗
         ptsToUninit (spFrame + 0xf0#64) 16) := by
      rw [ptsToUninit_add (addr := spFrame + 0xa0#64) (m := 16) (n := 80) (by decide),
          ptsToUninit_add (addr := spFrame + 0xa0#64 + 16#64) (m := 16) (n := 64) (by decide),
          ptsToUninit_add (addr := spFrame + 0xa0#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
          ptsToUninit_add (addr := spFrame + 0xa0#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
          ptsToUninit_add (addr := spFrame + 0xa0#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hsplit_tmp96]
    refine reaches_push_past_ctx_regs ?_
    -- 2. Load 7 chunks of `ch0` into `x23` & `[x29, #-0x70 .. #-0x20]` (`+0x2cc .. +0x314`)
    sym_steps to 0x314
    simp only [
      le128_w128_exact hc1, le128_w128_exact hc2, le128_w128_exact hc3,
      le128_w128_exact hc4, le128_w128_exact hc5, le128_w128_exact hc6]
    -- Rejoin `ptsTo bufPtr .full (ch0Bs ++ tailBs)` for `bl memmove`
    have hjoin_all :
        (ptsToU64 bufPtr .full (BitVec.ofNat 64 cap0) ∗
         ptsTo (bufPtr + 0x08#64) .full c1 ∗
         ptsTo (bufPtr + 0x18#64) .full c2 ∗
         ptsTo (bufPtr + 0x28#64) .full c3 ∗
         ptsTo (bufPtr + 0x38#64) .full c4 ∗
         ptsTo (bufPtr + 0x48#64) .full c5 ∗
         ptsTo (bufPtr + 0x58#64) .full c6 ∗
         ptsTo (bufPtr + 104#64) .full tailBs) ⊢
        ptsTo bufPtr .full (ch0Bs ++ tailBs) := by
      have h104_join := hsplit_buf.symm
      rw [← hch0_eq] at h104_join
      have happ := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := ch0Bs) (bs2 := tailBs)
        (by omega)
      rw [hch0_104] at happ
      rw [happ, ← h104_join]; sep_perm
    sep_rw [hjoin_all]
    refine reaches_push_past_ctx_regs ?_
    have ⟨hm1, hm2⟩ := madd_len_104 len
    have hx2_toNat : (BitVec.ofNat 64 (104 * len)).toNat = 104 * len :=
      ofNat64_toNat (by omega)
    have hbuf_len : (ch0Bs ++ tailBs).length = 104 + 104 * len := by
      rw [List.length_append, hch0_104, htail_bs_len]
    have hmem_pre :
        bufPtr = bufPtr + 0#64 ∧
        bufPtr + 104#64 = bufPtr + 104#64 ∧
        0 + 104 * len ≤ (ch0Bs ++ tailBs).length ∧
        104 + 104 * len ≤ (ch0Bs ++ tailBs).length ∧
        104 * len < 2 ^ 63 ∧
        bufPtr.toNat + (ch0Bs ++ tailBs).length ≤ 2 ^ 64 := by
      refine ⟨(BitVec.add_zero bufPtr).symm, rfl, by omega, by omega, by omega, by omega⟩
    rw [hm1]
    sym_bind_regs rbPreMem
    have hsimd1 : SimdCsEq rb0 rbPreMem := simdCsEq_v8_15 (simdCsEq_refl rb0)
    sym_call (memmove_in_buf_in_ctx bufPtr (ch0Bs ++ tailBs) 0 104 hpl hrt hmemmove
      hsym_memmove hndef_memcpy)
    have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
    -- 3. Reconstitute `tailChs` at `bufPtr` + `ptsToUninit` tail (`+0x318`)
    rcases writeSlice_erase_104 (tailBs := tailBs) hch0_104 with ⟨rem104, hrem104, herase⟩
    have herase' :
        Carbon.Pure.writeSlice (ch0Bs ++ tailBs) 0
          (Carbon.Pure.readSlice (ch0Bs ++ tailBs) 104 (BitVec.ofNat 64 (104 * len)).toNat) =
        tailBs ++ rem104 := by
      rw [hx2_toNat, ← htail_bs_len]; exact herase
    rw [herase']
    have hsplit_after : ptsTo bufPtr .full (tailBs ++ rem104) =
        (ptsTo bufPtr .full tailBs ∗
         ptsTo (bufPtr + BitVec.ofNat 64 (104 * len)) .full rem104) := by
      have h := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := tailBs) (bs2 := rem104)
        (by omega)
      rwa [htail_bs_len] at h
    rw [hsplit_after]
    have hp_tail := hpack_tail bufPtr (by omega)
    sep_rw [hp_tail]
    refine reaches_push_past_ctx_regs ?_
    refine reaches_forget_ptsTo (bufPtr + BitVec.ofNat 64 (104 * len)) 104
      (by sep_frame; exact Entails.rfl) hrem104 ?_
    have hrem_merge :
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * len)) 104 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap - (len + 1)))) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * len)) (104 * (cap - len)) := by
      rcases rem_merge_104 hcap_ge hcap_63 with ⟨hm_succ, hm_sz, hm_bnd⟩
      have hoff_eq : bufPtr + BitVec.ofNat 64 (104 * (len + 1)) =
          (bufPtr + BitVec.ofNat 64 (104 * len)) + 104#64 := by
        rw [BitVec.add_assoc]; apply congrArg (bufPtr + ·)
        have h104 : (104#64 : BitVec 64) = BitVec.ofNat 64 104 := rfl
        rw [h104, ← BitVec.ofNat_add, hm_succ]
      rw [hoff_eq, ← ptsToUninit_add hm_bnd, hm_sz]
    sep_rw [Entails.of_eq hrem_merge]
    refine reaches_push_past_ctx_regs ?_
    -- 4. Join 32-byte scratch pairs & split `spFrame + 0x38` into `[8, 32, 32, 16, 16]` (`+0x318 .. +0x344`)
    have hj_a0 : (ptsTo (spFrame + 0xa0#64) .full c1 ∗ ptsTo (spFrame + 0xb0#64) .full c2) =
        ptsTo (spFrame + 0xa0#64) .full (c1 ++ c2) := by
      have h := ptsTo_append (addr := spFrame + 0xa0#64) (dq := .full) (bs1 := c1) (bs2 := c2)
        (by simp [hc1, hc2])
      rw [hc1, show (spFrame + 0xa0#64) + 16#64 = spFrame + 0xb0#64 by simp [BitVec.add_assoc]] at h
      exact h.symm
    have hj_c0 : (ptsTo (spFrame + 0xc0#64) .full c3 ∗ ptsTo (spFrame + 0xd0#64) .full c4) =
        ptsTo (spFrame + 0xc0#64) .full (c3 ++ c4) := by
      have h := ptsTo_append (addr := spFrame + 0xc0#64) (dq := .full) (bs1 := c3) (bs2 := c4)
        (by simp [hc3, hc4])
      rw [hc3, show (spFrame + 0xc0#64) + 16#64 = spFrame + 0xd0#64 by simp [BitVec.add_assoc]] at h
      exact h.symm
    have hj_e0 : (ptsTo (spFrame + 0xe0#64) .full c5 ∗ ptsTo (spFrame + 0xf0#64) .full c6) =
        ptsTo (spFrame + 0xe0#64) .full (c5 ++ c6) := by
      have h := ptsTo_append (addr := spFrame + 0xe0#64) (dq := .full) (bs1 := c5) (bs2 := c6)
        (by simp [hc5, hc6])
      rw [hc5, show (spFrame + 0xe0#64) + 16#64 = spFrame + 0xf0#64 by simp [BitVec.add_assoc]] at h
      exact h.symm
    sep_rw [Entails.of_eq hj_a0]; sep_rw [Entails.of_eq hj_c0]; sep_rw [Entails.of_eq hj_e0]
    refine reaches_push_past_ctx_regs ?_
    refine reaches_push_past_ctx_regs ?_
    refine reaches_push_past_ctx_regs ?_
    have hsplit_sp38 : ptsToUninit (spFrame + 0x38#64) 104 =
        (ptsToUninit (spFrame + 0x38#64) 8 ∗
         ptsToUninit (spFrame + 0x40#64) 32 ∗
         ptsToUninit (spFrame + 0x60#64) 32 ∗
         ptsToUninit (spFrame + 0x80#64) 16 ∗
         ptsToUninit (spFrame + 0x90#64) 16) := by
      rw [ptsToUninit_add (addr := spFrame + 0x38#64) (m := 8) (n := 96) (by decide),
          ptsToUninit_add (addr := spFrame + 0x38#64 + 8#64) (m := 32) (n := 64) (by decide),
          ptsToUninit_add (addr := spFrame + 0x38#64 + 8#64 + 32#64) (m := 32) (n := 32) (by decide),
          ptsToUninit_add (addr := spFrame + 0x38#64 + 8#64 + 32#64 + 32#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hsplit_sp38]
    refine reaches_push_past_ctx_regs ?_
    sym_steps to 0x320
    sym_branch hcmn
    · exfalso; rw [ofNat64_add_one_ne_zero hcap0_63] at hcmn; cases hcmn
    · sym_steps to 0x344
      simp only [
        le128_w128_pair_0 hc1 hc2, le128_w128_pair_16 hc1 hc2,
        le128_w128_pair_0 hc3 hc4, le128_w128_pair_16 hc3 hc4,
        le128_w128_pair_0 hc5 hc6, le128_w128_pair_16 hc5 hc6]
      -- Reconstitute `ProtoChainCap0Own` at `spFrame + 0x38`
      have hjoin_sp38 :
          (ptsTo (spFrame + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
           ptsTo (spFrame + 0x40#64) .full (c1 ++ c2) ∗
           ptsTo (spFrame + 0x60#64) .full (c3 ++ c4) ∗
           ptsTo (spFrame + 0x80#64) .full c5 ∗
           ptsTo (spFrame + 0x90#64) .full c6 ∗
           H_ch0) ⊢
          ProtoChainCap0Own m.Block (spFrame + 0x38#64) cap0 ch0 := by
        have hs12 := ptsTo_append (addr := spFrame + 0x40#64) (dq := .full) (bs1 := c1) (bs2 := c2)
          (by simp [hc1, hc2])
        rw [hc1, show (spFrame + 0x40#64) + 16#64 = spFrame + 0x50#64 by simp [BitVec.add_assoc]] at hs12
        have hs34 := ptsTo_append (addr := spFrame + 0x60#64) (dq := .full) (bs1 := c3) (bs2 := c4)
          (by simp [hc3, hc4])
        rw [hc3, show (spFrame + 0x60#64) + 16#64 = spFrame + 0x70#64 by simp [BitVec.add_assoc]] at hs34
        have hsp_7 := ptsTo_104_split_7 (spFrame + 0x38#64) (BitVec.ofNat 64 cap0)
          c1 c2 c3 c4 c5 c6 hc1 hc2 hc3 hc4 hc5 hc6
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_7
        rw [← hch0_eq] at hsp_7
        have hcap_bnd := add_sp_off_bnd hsp_bnd (off := 0x38) (k := 104)
        refine Entails.trans ?_ (hpack_ch0 (spFrame + 0x38#64) hcap_bnd)
        rw [hsp_7, hs12, hs34]
        dsimp only [ptsToU64]; sep_perm
      sep_rw [hjoin_sp38]
      -- Forget `spFrame + 0xa0 .. +0x100` (`96` B)
      refine reaches_forget_ptsTo (spFrame + 0xa0#64) 32
        (by sep_frame; exact Entails.rfl) (by simp [hc1, hc2]) ?_
      refine reaches_forget_ptsTo (spFrame + 0xc0#64) 32
        (by sep_frame; exact Entails.rfl) (by simp [hc3, hc4]) ?_
      refine reaches_forget_ptsTo (spFrame + 0xe0#64) 32
        (by sep_frame; exact Entails.rfl) (by simp [hc5, hc6]) ?_
      refine reaches_merge_uninit (spFrame + 0xa0#64) 32 32 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spFrame + 0xa0#64) 64 32 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_push_past_ctx_regs ?_
      refine reaches_push_past_ctx_regs ?_
      -- 5. Bind `with_receiver_drop_stack_ch0` (`+0x344 .. +0x390`)
      sym_bind_regs rbPreDrop
      have hsimd3 : SimdCsEq rb0 rbPreDrop := simdCsEq_v8_15 hsimd2
      have hdrop_ch0 := with_receiver_drop_stack_ch0 m pa sa hpl hcode hdrop hrt hm
        spFrame rbPreDrop hsp_al cap0 ch0 rfl rfl
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hdrop_ch0 ?_
      sym_open_inv as ⟨rbEnd, hcsEnd⟩
      have hsimd4 : SimdCsEq rb0 rbEnd := simdCsEq_step hsimd3 hcsEnd
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rbEnd)
      rw [pure_eq_emp ⟨hcsEnd.sp_eq, hcsEnd.x19_eq, hcsEnd.x20_eq, hcsEnd.x27_eq, hsimd4⟩,
          emp_sepConj]
      sep_cancel

/-! ## 4. Reserve One Slot in `sd.receiverChains` (`+0x0b4 .. +0x0c4` via `+0x16c .. +0x174`) -/

set_option maxHeartbeats 400000 in
theorem with_receiver_reserve_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa3 sa3 : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 : MachineRegs) (chs : List ProtoChainData)
    (_hsp_al : spFrame.toNat % 16 = 0)
    (hgrow_cap : ∀ cap, chs.length = cap → 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ)
    (hp_grow : chainGrowPhysNeed chs.length ≤ pa3)
    (hs_grow : chainGrowSlotsNeed chs.length ≤ sa3)
    (hsp0 : rb0.sp = spFrame) (hx19_0 : rb0.x19 = selfPtr) :
    let growStack := 112 + Nat.max (Nat.max 64 m.reallocStackNeed) m.mallocStackNeed
    ReachesAt onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0xb4#64)
      (pl.atomAddr sessionWithReceiverChainAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame growStack ∗
        VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full chs ∗ m.Heap pa3 sa3)
      (∃ₛ rb1 : MachineRegs, ∃ₛ cap' : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ pa4 sa4 : Nat,
        ⌜CalleeSavedPreserved
            { rb0 with sp := spFrame, x19 := selfPtr, x21 := BitVec.ofNat 64 chs.length } rb1 ∧
          rb1.x21 = BitVec.ofNat 64 chs.length ∧
          chs.length + 1 ≤ cap' ∧ cap' < 2 ^ 63 ∧ 104 * cap' < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 104 * cap' ≤ 2 ^ 64 ∧
          pa3 - chainGrowPhysNeed chs.length ≤ pa4 ∧
          sa3 - chainGrowSlotsNeed chs.length ≤ sa4⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame growStack ∗
        ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (selfPtr + 0x50#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x58#64) .full (BitVec.ofNat 64 chs.length) ∗
        ProtoChainSliceOwn m.Block bufPtr .full chs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) ∗
        m.Block bufPtr (104 * cap') ∗ m.Heap pa4 sa4) := by
  intro growStack
  have hv170 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x170
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  unfold ReachesAt
  have hr0 : rb0 = { rb0 with sp := spFrame, x19 := selfPtr } := by
    cases rb0; dsimp only at hsp0 hx19_0; subst hx19_0; cases hsp0; rfl
  rw [hr0]
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨cap, oldBuf, hhdr24, hlen_le, hcap63, h104_63, holdNe, holdAl, holdBnd⟩
  simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xc0
  sym_branch heq
  · have hlen_eq : chs.length = cap := by
      rw [beq_iff_eq] at heq
      have ht := congrArg BitVec.toNat heq
      rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
    have hmax_req : 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ := hgrow_cap cap hlen_eq
    by_cases hcap0 : cap = 0
    · subst hcap0
      have hnil : chs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.length_nil, ↓reduceIte] at hp_grow hs_grow ⊢
      have hp416 : mallocPhysCost 416 ≤ pa3 := Nat.le_trans (Nat.le_max_left _ _) hp_grow
      have hs416 : mallocSlotsCost 416 ≤ sa3 := Nat.le_trans (Nat.le_max_left _ _) hs_grow
      have hst_fresh : 112 + m.mallocStackNeed ≤ growStack :=
        Nat.add_le_add_left (Nat.le_max_right _ _) 112
      sym_step
      have hfresh_pre :
          selfPtr + 0x48#64 = selfPtr + 0x48#64 ∧ (selfPtr + 0x48#64).toNat + 16 ≤ 2 ^ 64 ∧
          104 * 4 ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (104 * 4) ≤ pa3 ∧
          mallocSlotsCost (104 * 4) ≤ sa3 := ⟨rfl, by omega, by decide, hp416, hs416⟩
      sym_call (grow_one_chain_fresh_sym_ok m (selfPtr + 0x48#64) oldBuf pa3 sa3 hpl hdrop hrt hm)
      sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩
      sym_step
      sym_bind_regs rbRet1
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rbRet1)
      refine Entails.trans ?_ (sepExists_intro _ 4)
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine Entails.trans ?_ (sepExists_intro _ (pa3 - mallocPhysCost 416))
      refine Entails.trans ?_ (sepExists_intro _ (sa3 - mallocSlotsCost 416))
      have hp_post : pa3 - chainGrowPhysNeed 0 ≤ pa3 - mallocPhysCost 416 :=
        Nat.sub_le_sub_left (Nat.le_max_left _ _) pa3
      have hs_post : sa3 - chainGrowSlotsNeed 0 ≤ sa3 - mallocSlotsCost 416 :=
        Nat.sub_le_sub_left (Nat.le_max_left _ _) sa3
      have hcs_tot :
          CalleeSavedPreserved { rb0 with sp := spFrame, x19 := selfPtr, x21 := 0#64 } rbRet1 := by
        have h := ‹CalleeSavedPreserved _ rb_ret›
        exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl
                d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq
                d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }
      simp only [ProtoChainSliceOwn, Nat.mul_zero, Nat.sub_zero]
      have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
      rw [h0, BitVec.add_zero]
      rw [pure_eq_emp ⟨hcs_tot, rfl, by decide, by decide, by decide,
            hnewNe, by omega, by omega, hp_post, hs_post⟩, emp_sepConj, emp_sepConj]
      sep_cancel
    · simp only [hcap0, ↓reduceIte]
      have hu_chs := unpack_protoChainSlice m.Block chs oldBuf (by omega)
      sep_rw [hu_chs]
      refine reaches_push_past_ctx_regs ?_
      sym_open_inv as ⟨bs, H_chs, hbs_len, hpack_chs⟩
      have huninit_eq :
          ptsToUninit (oldBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) =
          ptsToUninit (oldBuf + BitVec.ofNat 64 bs.length) (104 * cap - bs.length) := by
        rw [hbs_len, hlen_eq, Nat.sub_self, Nat.mul_zero, Nat.sub_self]
      rw [huninit_eq]
      have hp_re : reallocPhysCost (104 * rawVecGrowOneCap cap) ≤ pa3 := by
        rw [hlen_eq] at hp_grow; exact Nat.le_trans (Nat.le_max_right _ _) hp_grow
      have hs_re : reallocSlotsCost (104 * rawVecGrowOneCap cap) ≤ sa3 := by
        rw [hlen_eq] at hs_grow; exact Nat.le_trans (Nat.le_max_right _ _) hs_grow
      have hst_grow : 112 + Nat.max 64 m.reallocStackNeed ≤ growStack :=
        Nat.add_le_add_left (Nat.le_max_left _ _) 112
      sym_step
      have hgrow_pre :
          selfPtr + 0x48#64 = selfPtr + 0x48#64 ∧ (selfPtr + 0x48#64).toNat + 16 ≤ 2 ^ 64 ∧
          1 ≤ cap ∧ oldBuf ≠ 0#64 ∧ bs.length ≤ 104 * cap ∧
          104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (104 * rawVecGrowOneCap cap) ≤ pa3 ∧
          reallocSlotsCost (104 * rawVecGrowOneCap cap) ≤ sa3 :=
        ⟨rfl, by omega, by omega, holdNe, by omega, hmax_req, hp_re, hs_re⟩
      sym_call (grow_one_chain_grow_sym_ok m (selfPtr + 0x48#64) oldBuf cap bs pa3 sa3
        hpl hdrop hrt hm)
      sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩
      let newCap := rawVecGrowOneCap cap
      have hcap_plus1 : chs.length + 1 ≤ newCap :=
        Nat.le_trans (by omega : chs.length + 1 ≤ 2 * cap) (Nat.le_max_left (2 * cap) 4)
      have hpack_new := hpack_chs newBuf (by omega)
      sep_rw [hpack_new]
      refine reaches_push_past_ctx_regs ?_
      have huninit_new :
          ptsToUninit (newBuf + BitVec.ofNat 64 bs.length) (104 * newCap - bs.length) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (newCap - chs.length)) := by
        rw [hbs_len]; exact congrArg (ptsToUninit _) (by omega)
      rw [huninit_new]
      sym_step
      sym_bind_regs rbRet2
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rbRet2)
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine Entails.trans ?_
        (sepExists_intro _ (pa3 - reallocPhysCost (104 * newCap) + freePhysRefund (104 * cap)))
      refine Entails.trans ?_ (sepExists_intro _ (sa3 - reallocSlotsCost (104 * newCap)))
      have hp_post : pa3 - chainGrowPhysNeed chs.length ≤
          pa3 - reallocPhysCost (104 * newCap) + freePhysRefund (104 * cap) := by
        rw [hlen_eq]
        exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_right _ _) pa3) (Nat.le_add_right _ _)
      have hs_post : sa3 - chainGrowSlotsNeed chs.length ≤ sa3 - reallocSlotsCost (104 * newCap) := by
        rw [hlen_eq]
        exact Nat.sub_le_sub_left (Nat.le_max_right _ _) sa3
      have hcs_tot :
          CalleeSavedPreserved
            { rb0 with sp := spFrame, x19 := selfPtr, x21 := BitVec.ofNat 64 chs.length }
            rbRet2 := by
        have h := ‹CalleeSavedPreserved _ rb_ret›
        exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl
                d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq
                d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }
      have hnewCap63 : newCap < 2 ^ 63 := by omega
      have hnew104_63 : 104 * newCap < 2 ^ 63 := by omega
      rw [pure_eq_emp ⟨hcs_tot, rfl, hcap_plus1, hnewCap63, hnew104_63,
            hnewNe, by omega, by omega, hp_post, hs_post⟩, emp_sepConj]
      sep_cancel
  · have hne : chs.length ≠ cap := fun h => by subst h; simp at heq
    have hcap_nz : cap ≠ 0 := by omega
    simp only [hcap_nz, ↓reduceIte]
    sym_bind_regs rbFall
    refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
    refine Entails.trans ?_ (sepExists_intro _ rbFall)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ oldBuf)
    refine Entails.trans ?_ (sepExists_intro _ pa3)
    refine Entails.trans ?_ (sepExists_intro _ sa3)
    have hcs_fall :
        CalleeSavedPreserved
          { rb0 with sp := spFrame, x19 := selfPtr, x21 := BitVec.ofNat 64 chs.length }
          rbFall :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl
        d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    rw [pure_eq_emp ⟨hcs_fall, rfl, by omega, hcap63, h104_63,
          holdNe, holdAl, holdBnd, by omega, by omega⟩, emp_sepConj]
    sep_cancel

end LibsignalBinary.Proofs.Protocol.SessionBuild6b
