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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `Chain::send_key` Prefix Pop & Clear Helpers (`LibsignalBinary.Proofs.Spqr.ChainSendLoop`)

Proves the prefix `VecDeque::pop_front` drop loop (`0xa4..0x154`) and first-link `send.next.clear()`
step (`0x158..0x17c`) of `Chain::send_key` (`chainSendKeyAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainSendLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Reaches ReachesAt
  emp ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_nil ptsToUninit_zero
  sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainSendKeyAtom SpqrChainPlacement add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok reachesAt_done reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_dir_shell reaches_merge_uninit
  reaches_prep_buf_dealloc ofNat64_eq_zero_iff ofNat64_sub_one
  decide_ofNat64_le_iff decide_ofNat64_lt_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_join_ptsTo reaches_split_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (
  SimdPreserved madd_112_eq
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (
  ofNat64_add ofNat64_sub
)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (
  cmn1_false_of_ne_max
)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (
  clearSendNextPrefix_one VecDequeAt vecDequeAt_focus_nth vecDeque_pop_front
)

/-! ## 1. Ring-Buffer Index & Header Helpers -/

theorem csel_next_head {head cap : Nat} (hhd : head < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 head + 1#64) -
      (if decide (BitVec.ofNat 64 head + 1#64 < BitVec.ofNat 64 cap) = true then
        0#64 else BitVec.ofNat 64 cap) =
    BitVec.ofNat 64 (if head + 1 < cap then head + 1 else 0) := by
  rw [ofNat64_add (a := head) (b := 1) (by omega),
    decide_ofNat64_lt_iff (by omega) (by omega)]
  by_cases h : head + 1 < cap
  · simp [h]
  · simp [show head + 1 = cap by omega]

theorem csel_head_madd0 {bufPtr : BitVec 64} {head cap : Nat}
    (hhd : head < cap) (hcap : cap * 112 < 2 ^ 63) :
    bufPtr +
      (BitVec.ofNat 64 head -
        (if decide (BitVec.ofNat 64 head < BitVec.ofNat 64 cap) = true then
          0#64 else BitVec.ofNat 64 cap)) * 112#64 =
    bufPtr + BitVec.ofNat 64 (head * 112) := by
  rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_true hhd]
  simp only [ite_true, BitVec.sub_zero]
  exact madd_112_eq bufPtr (by omega)

private theorem reaches_prep_hdr_ldp {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (hdrPtr buf : BitVec 64) (cap len : Nat)
    {R : SepProp}
    (hP : P ⊢ (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 len)) ∗ R)
    (hk : Reaches onExit pc
      (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf) ∗
        ptsToUninit (hdrPtr + 16#64) 8 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hP ?_
  refine reaches_join_ptsTo hdrPtr (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 buf) (by simp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (hdrPtr + 16#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  exact Reaches.mono_pre (by sep_perm) hk

private theorem reaches_forget_hdr_ldp {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (hdrPtr buf : BitVec 64) (cap : Nat)
    {R : SepProp}
    (hP : P ⊢ (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf) ∗
      ptsToUninit (hdrPtr + 16#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hP ?_
  refine reaches_forget_ptsTo hdrPtr 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit hdrPtr 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-! ## 2. Four-Stage Inlined `ChainEpoch` Drop (`0xe8 .. 0x134 -> 0x94`) -/

local macro "sendkey_drop_vec_stage" m:ident phys:ident slots:ident fsn:ident hdealloc:ident
    cap:ident buf:ident "(" bs:term ")" hle:ident
    zeroPc:num callPc:num postCall:tactic "|" forget0:tactic "|" forget1:tactic : tactic =>
  `(tactic| (
    by_cases hc : $cap = 0
    · subst hc; simp only [ite_true]
      sym_steps to $zeroPc
      $forget0
      sym_bind_regs rbCur; apply reachesAt_done rfl; sym_pack_post [rbCur]
    · have hcbz : (BitVec.ofNat 64 $cap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro heq
        exact hc ((ofNat64_eq_zero_iff (by omega)).mp heq)
      simp only [hc, ite_false]
      refine reaches_prep_buf_dealloc $buf $bs $cap $hle (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to $callPc
      sym_call (dealloc_no_refund_ok $m $buf $cap $phys $slots $fsn $hdealloc)
      $postCall
      $forget1
      sym_bind_regs rbCur; apply reachesAt_done rfl; sym_pack_post [rbCur]
      by_cs_preserved))

set_option maxHeartbeats 400000 in
private theorem sendkey_drop_ce_0xe8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed sb : Nat)
    (hsb : freeStackNeed ≤ sb)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (e : ChainEpoch) (frontPtr spF sretPtr selfPtr : BitVec 64)
    (head' restLen rem1 : Nat)
    (cap1 cap2 cap3 cap4 : Nat) (buf1 buf2 buf3 buf4 : BitVec 64)
    (padS padR : List (BitVec 8))
    (rb0 rb : AtomSep.MachineRegs)
    (_hsp_al : spF.toNat % 16 = 0)
    (_hsp_bnd : spF.toNat + 32 ≤ 2 ^ 64)
    (_hfront_bnd : frontPtr.toNat + 112 ≤ 2 ^ 64)
    (hpadS : padS.length = 4) (hpadR : padR.length = 4)
    (hc1_le : e.send.next.length ≤ cap1) (hc1_lt : cap1 < 2 ^ 63)
    (_hb1_ne : buf1 ≠ 0#64) (hb1_bnd : buf1.toNat + cap1 ≤ 2 ^ 64)
    (hc2_le : e.send.prev.data.length ≤ cap2) (hc2_lt : cap2 < 2 ^ 63)
    (_hb2_ne : buf2 ≠ 0#64) (hb2_bnd : buf2.toNat + cap2 ≤ 2 ^ 63 ∨ buf2.toNat + cap2 ≤ 2 ^ 64)
    (hc3_le : e.recv.next.length ≤ cap3) (hc3_lt : cap3 < 2 ^ 63)
    (_hb3_ne : buf3 ≠ 0#64) (hb3_bnd : buf3.toNat + cap3 ≤ 2 ^ 64)
    (hc4_le : e.recv.prev.data.length ≤ cap4) (hc4_lt : cap4 < 2 ^ 63)
    (_hb4_ne : buf4 ≠ 0#64) (hb4_bnd : buf4.toNat + cap4 ≤ 2 ^ 64)
    (hsp_rb : rb.sp = spF)
    (hx1 : rb.x1 = BitVec.ofNat 64 cap1)
    (hx9 : rb.x9 = frontPtr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = selfPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 cap4)
    (hx22 : rb.x22 = BitVec.ofNat 64 head')
    (hx23 : rb.x23 = BitVec.ofNat 64 cap3) (hx24 : rb.x24 = buf3)
    (hx25 : rb.x25 = BitVec.ofNat 64 cap2) (hx26 : rb.x26 = buf2)
    (hx27 : rb.x27 = BitVec.ofNat 64 restLen)
    (hx28 : rb.x28 = BitVec.ofNat 64 rem1)
    (hx29 : rb.x29 = spF + 0x70#64)
    (hsimd : SimdPreserved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr chainSendKeyAtom.id + 0xe8#64)
      (pl.atomAddr chainSendKeyAtom.id + 0x94#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
        ptsTo (spF + 0x18#64) .full (leBytes64 buf4) ∗
        ptsToU64 frontPtr .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (frontPtr + 8#64) .full buf1 ∗
        ptsToU64 (frontPtr + 16#64) .full (BitVec.ofNat 64 e.send.next.length) ∗
        (if cap1 = 0 then emp
         else ptsTo buf1 .full e.send.next ∗
           ptsToUninit (buf1 + BitVec.ofNat 64 e.send.next.length) (cap1 - e.send.next.length) ∗
           m.Block buf1 cap1) ∗
        ptsTo (frontPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 cap2) ++ leBytes64 buf2) ∗
        ptsToUninit (frontPtr + 0x18#64 + 16#64) 8 ∗
        (if cap2 = 0 then emp
         else ptsTo buf2 .full e.send.prev.data ∗
           ptsToUninit (buf2 + BitVec.ofNat 64 e.send.prev.data.length)
             (cap2 - e.send.prev.data.length) ∗
           m.Block buf2 cap2) ∗
        AtomSep.ptsToU32 (frontPtr + 0x30#64) .full e.send.ctr ∗
        ptsTo (frontPtr + 0x34#64) .full padS ∗
        ptsTo (frontPtr + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 cap3) ++ leBytes64 buf3) ∗
        ptsToUninit (frontPtr + 0x38#64 + 16#64) 8 ∗
        (if cap3 = 0 then emp
         else ptsTo buf3 .full e.recv.next ∗
           ptsToUninit (buf3 + BitVec.ofNat 64 e.recv.next.length) (cap3 - e.recv.next.length) ∗
           m.Block buf3 cap3) ∗
        ptsTo ((frontPtr + 0x38#64) + 0x18#64) .full
          (leBytes64 (BitVec.ofNat 64 cap4) ++ leBytes64 buf4) ∗
        ptsToUninit ((frontPtr + 0x38#64) + 0x18#64 + 16#64) 8 ∗
        (if cap4 = 0 then emp
         else ptsTo buf4 .full e.recv.prev.data ∗
           ptsToUninit (buf4 + BitVec.ofNat 64 e.recv.prev.data.length)
             (cap4 - e.recv.prev.data.length) ∗
           m.Block buf4 cap4) ∗
        AtomSep.ptsToU32 ((frontPtr + 0x38#64) + 0x30#64) .full e.recv.ctr ∗
        ptsTo ((frontPtr + 0x38#64) + 0x34#64) .full padR ∗
        m.Heap physAvail slotsAvail)
      (∃ₛ rb4 : AtomSep.MachineRegs,
        ⌜rb4.sp = spF ∧ rb4.x19 = sretPtr ∧ rb4.x20 = selfPtr ∧
          rb4.x22 = BitVec.ofNat 64 head' ∧ rb4.x27 = BitVec.ofNat 64 restLen ∧
          rb4.x28 = BitVec.ofNat 64 rem1 ∧ rb4.x29 = spF + 0x70#64 ∧
          SimdPreserved rb0 rb4⌝ ∗
        regsOwn rb4 ∗ AtomSep.StackBelow spF sb ∗
        ptsToUninit (spF + 0x18#64) 8 ∗
        ptsToUninit frontPtr 112 ∗
        m.Heap physAvail slotsAvail) := by
  have hb2_bnd64 : buf2.toNat + cap2 ≤ 2 ^ 64 := by rcases hb2_bnd with h | h <;> omega
  have hven1 := hpl.ven_send_dealloc1
  have hven2 := hpl.ven_send_dealloc2
  have hven3 := hpl.ven_send_dealloc3
  have hven4 := hpl.ven_send_dealloc4
  unfold ReachesAt
  have hs1 : ReachesAt onExit
      (pl.atomAddr chainSendKeyAtom.id + 0xe8#64) (pl.atomAddr chainSendKeyAtom.id + 0xf8#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 frontPtr .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (frontPtr + 8#64) .full buf1 ∗
        ptsToU64 (frontPtr + 16#64) .full (BitVec.ofNat 64 e.send.next.length) ∗
        (if cap1 = 0 then emp
         else ptsTo buf1 .full e.send.next ∗
           ptsToUninit (buf1 + BitVec.ofNat 64 e.send.next.length) (cap1 - e.send.next.length) ∗
           m.Block buf1 cap1) ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb1 : AtomSep.MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x19 = sretPtr ∧ rb1.x20 = selfPtr ∧
          rb1.x21 = BitVec.ofNat 64 cap4 ∧ rb1.x22 = BitVec.ofNat 64 head' ∧
          rb1.x23 = BitVec.ofNat 64 cap3 ∧ rb1.x24 = buf3 ∧
          rb1.x25 = BitVec.ofNat 64 cap2 ∧ rb1.x26 = buf2 ∧
          rb1.x27 = BitVec.ofNat 64 restLen ∧ rb1.x28 = BitVec.ofNat 64 rem1 ∧
          rb1.x29 = spF + 0x70#64 ∧ SimdPreserved rb0 rb1⌝ ∗
        regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToUninit frontPtr 24 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    have hrb : rb = { rb with sp := spF, x1 := BitVec.ofNat 64 cap1, x9 := frontPtr } := by
      cases rb; dsimp only at *; simp only [hsp_rb, hx1, hx9]
    conv in regsOwn rb => rw [hrb]
    sendkey_drop_vec_stage m physAvail slotsAvail freeStackNeed hdealloc
      cap1 buf1 (e.send.next) hc1_le 0xf8 0xf4 skip
      | (refine reaches_forget_vecHdr24 frontPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_)
      | (refine reaches_forget_vecHdr24 frontPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1,
    hx27_1, hx28_1, hx29_1, hsimd1⟩
  have hs2 : ReachesAt onExit
      (pl.atomAddr chainSendKeyAtom.id + 0xf8#64) (pl.atomAddr chainSendKeyAtom.id + 0x10c#64)
      (ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsTo (frontPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 cap2) ++ leBytes64 buf2) ∗
        ptsToUninit (frontPtr + 0x18#64 + 16#64) 8 ∗
        (if cap2 = 0 then emp
         else ptsTo buf2 .full e.send.prev.data ∗
           ptsToUninit (buf2 + BitVec.ofNat 64 e.send.prev.data.length)
             (cap2 - e.send.prev.data.length) ∗ m.Block buf2 cap2) ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb2 : AtomSep.MachineRegs,
        ⌜rb2.sp = spF ∧ rb2.x19 = sretPtr ∧ rb2.x20 = selfPtr ∧
          rb2.x21 = BitVec.ofNat 64 cap4 ∧ rb2.x22 = BitVec.ofNat 64 head' ∧
          rb2.x23 = BitVec.ofNat 64 cap3 ∧ rb2.x24 = buf3 ∧
          rb2.x27 = BitVec.ofNat 64 restLen ∧ rb2.x28 = BitVec.ofNat 64 rem1 ∧
          rb2.x29 = spF + 0x70#64 ∧ SimdPreserved rb0 rb2⌝ ∗
        regsOwn rb2 ∗ AtomSep.StackBelow spF sb ∗
        ptsToUninit (frontPtr + 0x18#64) 24 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    have hrb1 : rb1 = { rb1 with sp := spF, x25 := BitVec.ofNat 64 cap2, x26 := buf2 } := by
      cases rb1; dsimp only at *; simp only [hsp1, hx25_1, hx26_1]
    conv in regsOwn rb1 => rw [hrb1]
    sendkey_drop_vec_stage m physAvail slotsAvail freeStackNeed hdealloc
      cap2 buf2 (e.send.prev.data) hc2_le 0x10c 0x108 skip
      | (refine reaches_forget_hdr_ldp (frontPtr + 0x18#64) buf2 0 (by sep_frame; exact Entails.rfl) ?_)
      | (refine reaches_forget_hdr_ldp (frontPtr + 0x18#64) buf2 cap2 (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs2 ?_
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2,
    hx27_2, hx28_2, hx29_2, hsimd2⟩
  refine reaches_forget_dir_shell frontPtr e.send.ctr hpadS (by sep_frame; exact Entails.rfl) ?_
  have hs3 : ReachesAt onExit
      (pl.atomAddr chainSendKeyAtom.id + 0x10c#64) (pl.atomAddr chainSendKeyAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb2 ∗ AtomSep.StackBelow spF sb ∗
        ptsTo (frontPtr + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 cap3) ++ leBytes64 buf3) ∗
        ptsToUninit (frontPtr + 0x38#64 + 16#64) 8 ∗
        (if cap3 = 0 then emp
         else ptsTo buf3 .full e.recv.next ∗
           ptsToUninit (buf3 + BitVec.ofNat 64 e.recv.next.length) (cap3 - e.recv.next.length) ∗
           m.Block buf3 cap3) ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb3 : AtomSep.MachineRegs,
        ⌜rb3.sp = spF ∧ rb3.x19 = sretPtr ∧ rb3.x20 = selfPtr ∧
          rb3.x21 = BitVec.ofNat 64 cap4 ∧ rb3.x22 = BitVec.ofNat 64 head' ∧
          rb3.x27 = BitVec.ofNat 64 restLen ∧ rb3.x28 = BitVec.ofNat 64 rem1 ∧
          rb3.x29 = spF + 0x70#64 ∧ SimdPreserved rb0 rb3⌝ ∗
        regsOwn rb3 ∗ AtomSep.StackBelow spF sb ∗
        ptsToUninit (frontPtr + 0x38#64) 24 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    have hrb2 : rb2 = { rb2 with sp := spF, x23 := BitVec.ofNat 64 cap3, x24 := buf3 } := by
      cases rb2; dsimp only at *; simp only [hsp2, hx23_2, hx24_2]
    conv in regsOwn rb2 => rw [hrb2]
    sendkey_drop_vec_stage m physAvail slotsAvail freeStackNeed hdealloc
      cap3 buf3 (e.recv.next) hc3_le 0x120 0x11c skip
      | (refine reaches_forget_hdr_ldp (frontPtr + 0x38#64) buf3 0 (by sep_frame; exact Entails.rfl) ?_)
      | (refine reaches_forget_hdr_ldp (frontPtr + 0x38#64) buf3 cap3 (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hx21_3, hx22_3, hx27_3, hx28_3, hx29_3, hsimd3⟩
  have hrb3 : rb3 = { rb3 with sp := spF, x21 := BitVec.ofNat 64 cap4 } := by
    cases rb3; dsimp only at *; simp only [hsp3, hx21_3]
  conv in regsOwn rb3 => rw [hrb3]
  sendkey_drop_vec_stage m physAvail slotsAvail freeStackNeed hdealloc
    cap4 buf4 (e.recv.prev.data) hc4_le 0x94 0x130 (sym_steps to 0x94)
    | (refine reaches_forget_ptsTo (spF + 0x18#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_;
       refine reaches_forget_hdr_ldp ((frontPtr + 0x38#64) + 0x18#64) buf4 0 (by sep_frame; exact Entails.rfl) ?_;
       refine reaches_forget_dir_shell (frontPtr + 0x38#64) e.recv.ctr hpadR (by sep_frame; exact Entails.rfl) ?_;
       refine reaches_merge_uninit frontPtr 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_)
    | (refine reaches_forget_ptsTo (spF + 0x18#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_;
       refine reaches_forget_hdr_ldp ((frontPtr + 0x38#64) + 0x18#64) buf4 cap4 (by sep_frame; exact Entails.rfl) ?_;
       refine reaches_forget_dir_shell (frontPtr + 0x38#64) e.recv.ctr hpadR (by sep_frame; exact Entails.rfl) ?_;
       refine reaches_merge_uninit frontPtr 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_)

/-! ## 3. Prefix Pop-Front Loop (`0xa4 .. 0x154`) & Clear-First-Link (`0x158 .. 0x17c`) -/

set_option maxHeartbeats 400000 in
/-- Executes `rem` (`1 ≤ rem`) iterations of `Chain::send_key`'s prefix pop-front loop
(`0xa4 .. 0x154`), dropping `rem` front elements from `links` (`rem + 1 < links.length`). -/
theorem sendkey_pop_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed sb : Nat)
    (hsb : freeStackNeed ≤ sb)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (spF sretPtr selfPtr bufPtr : BitVec 64) (cap : Nat) (rb0 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsp_bnd : spF.toNat + 32 ≤ 2 ^ 64) :
    ∀ (rem : Nat) (links : List ChainEpoch) (head : Nat) (rb : AtomSep.MachineRegs),
      1 ≤ rem →
      rem + 1 < links.length →
      rb.sp = spF →
      rb.x8 = BitVec.ofNat 64 links.length →
      rb.x19 = sretPtr →
      rb.x20 = selfPtr →
      rb.x22 = BitVec.ofNat 64 head →
      rb.x27 = BitVec.ofNat 64 links.length →
      rb.x28 = BitVec.ofNat 64 (rem + 1) →
      rb.x29 = spF + 0x70#64 →
      SimdPreserved rb0 rb →
      ReachesAt onExit
        (pl.atomAddr chainSendKeyAtom.id + 0xa4#64)
        (pl.atomAddr chainSendKeyAtom.id + 0x154#64)
        (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
          ptsTo (spF + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsToUninit (spF + 0x18#64) 8 ∗
          VecDequeAt m.Block selfPtr bufPtr cap head links ∗
          m.Heap physAvail slotsAvail)
        (∃ₛ headOut : Nat, ∃ₛ rbOut : AtomSep.MachineRegs,
          ⌜rbOut.sp = spF ∧ rbOut.x19 = sretPtr ∧ rbOut.x20 = selfPtr ∧
            rbOut.x27 = BitVec.ofNat 64 (links.drop rem).length ∧
            rbOut.x28 = 1#64 ∧ rbOut.x29 = spF + 0x70#64 ∧
            SimdPreserved rb0 rbOut⌝ ∗
          regsOwn rbOut ∗ AtomSep.StackBelow spF sb ∗
          ptsTo (spF + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsToUninit (spF + 0x18#64) 8 ∗
          VecDequeAt m.Block selfPtr bufPtr cap headOut (links.drop rem) ∗
          m.Heap physAvail slotsAvail) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro links head rb _ hlt_len hsp hx8 hx19 hx20 hx22 hx27 hx28 hx29 hsimd
    unfold ReachesAt
    sym_open_inv [VecDequeAt] as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have hcap_pos : 0 < cap := by omega
    have hhd_lt : head < cap := hhd_pos hcap_pos
    have hne_nil : links ≠ [] := fun hnil => by simp [hnil] at hlt_len
    obtain ⟨e, rest, hlinks_eq⟩ := List.exists_cons_of_ne_nil hne_nil
    have hlen_cons : rest.length + 1 = links.length := by rw [hlinks_eq, List.length_cons]
    have hcbz8 : (BitVec.ofNat 64 links.length == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro heq
      have hz : links.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp heq
      clear heq; omega
    let head' := if head + 1 < cap then head + 1 else 0
    let frontPtr := bufPtr + BitVec.ofNat 64 (head * 112)
    have hfront_bnd : frontPtr.toNat + 112 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := head * 112) (n2 := 112) (by omega)
    obtain ⟨hhd'_lt, Rpop, hpop_ex, hpop_rep⟩ :=
      vecDeque_pop_front m.Block selfPtr bufPtr cap head e rest
        hhdr_bnd (by rw [← hlinks_eq]; exact hlen_le) hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd
    conv in (if cap = 0 then _ else _) => rw [hlinks_eq]
    sep_rw [hpop_ex]
    sym_open_inv [ChainEpochOwn, ChainEpochDirOwn, SpqrByteVecOwn] as
      ⟨padS, cap1, buf1, cap2, buf2, padR, cap3, buf3, cap4, buf4,
       _, _, hpadS, _, hc1_le, hc1_lt, hb1_ne, hb1_bnd,
       _, hc2_le, hc2_lt, hb2_ne, hb2_bnd,
       _, hpadR, _, hc3_le, hc3_lt, hb3_ne, hb3_bnd,
       _, hc4_le, hc4_lt, hb4_ne, hb4_bnd⟩
    have hrb : rb = { rb with
        sp := spF, x8 := BitVec.ofNat 64 links.length, x19 := sretPtr, x20 := selfPtr,
        x22 := BitVec.ofNat 64 head, x27 := BitVec.ofNat 64 links.length,
        x28 := BitVec.ofNat 64 (rem' + 1 + 1), x29 := spF + 0x70#64 } := by
      cases rb; dsimp only at *; simp only [hsp, hx8, hx19, hx20, hx22, hx27, hx28, hx29]
    conv in regsOwn rb => rw [hrb]
    refine reaches_join_ptsTo (selfPtr + 0x10#64)
      (leBytes64 (BitVec.ofNat 64 head)) (leBytes64 (BitVec.ofNat 64 links.length)) (by simp)
      (by
        rw [show selfPtr + 0x10#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 head)).length =
          selfPtr + 0x18#64 from addr_add_nat_add selfPtr 16 8]
        sep_frame; exact Entails.rfl) ?_
    refine reaches_prep_hdr_ldp (frontPtr + 0x18#64) buf2 cap2 e.send.prev.data.length
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_prep_hdr_ldp (frontPtr + 0x38#64) buf3 cap3 e.recv.next.length
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_prep_hdr_ldp ((frontPtr + 0x38#64) + 0x18#64) buf4 cap4 e.recv.prev.data.length
      (by sep_frame; exact Entails.rfl) ?_
    have hcmn1 : (BitVec.ofNat 64 cap1 + 1#64 == 0#64) = false :=
      cmn1_false_of_ne_max (fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
        change cap1 = 2 ^ 64 - 1 at ht; omega)
    sym_steps to 0xc8
    have hx9_front : bufPtr + BitVec.ofNat 64 head *
        BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = frontPtr := by
      change bufPtr + BitVec.ofNat 64 head * 112#64 = _
      exact madd_112_eq bufPtr (by omega)
    have hx22_hd' : (BitVec.ofNat 64 head + 1#64) -
        (if decide (BitVec.ofNat 64 head + 1#64 < BitVec.ofNat 64 cap) = true then
          0#64 else BitVec.ofNat 64 cap) = BitVec.ofNat 64 head' :=
      csel_next_head hhd_lt (by omega)
    have hx27_rest : BitVec.ofNat 64 links.length - 1#64 = BitVec.ofNat 64 rest.length := by
      rw [← hlen_cons]; exact ofNat64_sub_one (by omega) (by omega)
    conv in regsOwn _ => rw [hx9_front, hx22_hd', hx27_rest]
    sym_steps to 0xe8
    refine reaches_split_ptsTo (selfPtr + 0x10#64)
      (leBytes64 (BitVec.ofNat 64 head')) (leBytes64 (BitVec.ofNat 64 rest.length)) (by simp)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show selfPtr + 0x10#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 head')).length =
      selfPtr + 0x18#64 from addr_add_nat_add selfPtr 16 8]
    sym_bind_regs rbE8
    have hdrop := sendkey_drop_ce_0xe8 (onExit := onExit) m physAvail slotsAvail freeStackNeed sb
      hsb hpl hcode hdealloc e frontPtr spF sretPtr selfPtr head' rest.length (rem' + 1 + 1)
      cap1 cap2 cap3 cap4 buf1 buf2 buf3 buf4 padS padR rb0 rbE8
      hsp_al hsp_bnd hfront_bnd hpadS hpadR
      hc1_le hc1_lt hb1_ne hb1_bnd
      hc2_le hc2_lt hb2_ne (Or.inr hb2_bnd)
      hc3_le hc3_lt hb3_ne hb3_bnd
      hc4_le hc4_lt hb4_ne hb4_bnd
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by by_cs_preserved)
    simp only [ite_true] at *
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hdrop ?_
    sym_open_inv as ⟨rb94, hsp94, hx19_94, hx20_94, hx22_94, hx27_94, hx28_94, hx29_94, hsimd94⟩
    sep_rw [hpop_rep]
    have hrb94 : rb94 = { rb94 with
        sp := spF, x19 := sretPtr, x20 := selfPtr, x22 := BitVec.ofNat 64 head',
        x27 := BitVec.ofNat 64 rest.length, x28 := BitVec.ofNat 64 (rem' + 1 + 1),
        x29 := spF + 0x70#64 } := by
      cases rb94; dsimp only at *
      simp only [hsp94, hx19_94, hx20_94, hx22_94, hx27_94, hx28_94, hx29_94]
    conv in regsOwn rb94 => rw [hrb94]
    have hsub28 : BitVec.ofNat 64 (rem' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem' + 1) :=
      ofNat64_sub_one (by omega) (by omega)
    cases rem' with
    | zero =>
      have hdrop1 : links.drop 1 = rest := by rw [hlinks_eq]; rfl
      sym_steps to 0x154
      rw [hdrop1]
      sym_bind_regs rbEnd
      apply reachesAt_done rfl
      sym_pack_post [head', rbEnd]
    | succ rem'' =>
      have hgt1 : decide (BitVec.ofNat 64 (rem'' + 1 + 1) ≤ 1#64) = false := by
        rw [decide_eq_false_iff_not, BitVec.le_def,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change ¬ (rem'' + 1 + 1 ≤ 1); omega
      sym_steps to 0xa0
      conv in regsOwn _ => rw [hsub28]
      sym_steps to 0xa4
      have hdrop_s : links.drop (rem'' + 1 + 1) = rest.drop (rem'' + 1) := by
        rw [hlinks_eq]; rfl
      rw [hdrop_s]
      sym_bind_regs rbNext
      have hih := ih rest head' rbNext (by omega) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl (by by_cs_preserved)
      exact Reaches.mono_pre (by sep_perm) hih

private theorem reaches_clear_byteVec_len {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (elemPtr bufS : BitVec 64) (capS : Nat) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hvec_bnd : elemPtr.toNat + 24 ≤ 2 ^ 64)
    (hcS_le : bs.length ≤ capS) (hcS_lt : capS < 2 ^ 63)
    (hbS_ne : bufS ≠ 0#64) (hbS_bnd : bufS.toNat + capS ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsToU64 elemPtr .full (BitVec.ofNat 64 capS) ∗
        ptsToU64 (elemPtr + 8#64) .full bufS ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 0#64) ∗
        (if capS = 0 then emp
         else ptsTo bufS .full bs ∗
           (if AtomSep.Dfrac.full = .full then
              ptsToUninit (bufS + BitVec.ofNat 64 bs.length) (capS - bs.length) ∗
              block bufS capS
            else emp))) ∗ R)
    (hk : Reaches onExit pc (SpqrByteVecOwn block elemPtr .full [] ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hpack : ∀ (c : Nat), c < 2 ^ 63 → bufS.toNat + c ≤ 2 ^ 64 →
      (ptsToU64 elemPtr .full (BitVec.ofNat 64 c) ∗
        ptsToU64 (elemPtr + 8#64) .full bufS ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 0#64) ∗
        (if c = 0 then emp else ptsToUninit bufS c ∗ block bufS c)) ⊢
      SpqrByteVecOwn block elemPtr .full [] := fun c hc_lt hb => by
    unfold SpqrByteVecOwn
    apply Entails.trans _ (AtomSep.sepExists_intro _ c)
    apply Entails.trans _ (AtomSep.sepExists_intro _ bufS)
    refine Entails.trans ?_
      (AtomSep.pure_sepConj_intro_left ⟨hvec_bnd, Nat.zero_le _, hc_lt, hbS_ne, hb⟩ Entails.rfl)
    by_cases hc0 : c = 0 <;>
      simp only [hc0, List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil,
        ite_true, ite_false, AtomSep.emp_sepConj] <;> sep_perm
  by_cases hcS0 : capS = 0
  · subst hcS0; simp only [ite_true]
    have hp0 := hpack 0 (by decide) (by omega); simp only [ite_true] at hp0
    exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_left _ hp0)) hk
  · simp only [hcS0, ite_false, ite_true]
    refine reaches_prep_buf_dealloc bufS bs capS hcS_le (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    have hpS := hpack capS hcS_lt hbS_bnd; simp only [hcS0, ite_false] at hpS
    exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_left _ hpS)) hk

set_option maxHeartbeats 400000 in
/-- Clears `links1[0].send.next.len := 0` (`0x158 .. 0x17c`), transforming `links1` into
`Chain.clearSendNextPrefix 1 links1` while setting `x28 = 1#64`. -/
theorem sendkey_clear_link0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl)
    (spF sretPtr selfPtr bufPtr : BitVec 64) (cap head : Nat)
    (links1 : List ChainEpoch) (rb0 rb : AtomSep.MachineRegs)
    (hlen1 : 1 < links1.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = selfPtr)
    (hx27 : rb.x27 = BitVec.ofNat 64 links1.length)
    (hx29 : rb.x29 = spF + 0x70#64)
    (hsimd : SimdPreserved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr chainSendKeyAtom.id + 0x158#64)
      (pl.atomAddr chainSendKeyAtom.id + 0x17c#64)
      (ctx ∗ regsOwn rb ∗
        VecDequeAt m.Block selfPtr bufPtr cap head links1)
      (∃ₛ rbOut : AtomSep.MachineRegs,
        ⌜rbOut.sp = spF ∧ rbOut.x19 = sretPtr ∧ rbOut.x20 = selfPtr ∧
          rbOut.x27 = BitVec.ofNat 64 (Chain.clearSendNextPrefix 1 links1).length ∧
          rbOut.x28 = 1#64 ∧ rbOut.x29 = spF + 0x70#64 ∧
          SimdPreserved rb0 rbOut⌝ ∗
        regsOwn rbOut ∗
        VecDequeAt m.Block selfPtr bufPtr cap head (Chain.clearSendNextPrefix 1 links1)) := by
  unfold ReachesAt
  sym_open_inv [VecDequeAt] as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have hhd_lt : head < cap := hhd_pos (by omega)
  have hne_nil : links1 ≠ [] := fun hnil => by simp [hnil] at hlen1
  obtain ⟨link0, rest1, hlinks1_eq⟩ := List.exists_cons_of_ne_nil hne_nil
  have hget0 : links1[0]? = some link0 := by simp [hlinks1_eq]
  obtain ⟨_, R0, hex0, hrep0⟩ := vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head 0 links1
    hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hget0
  dsimp only at hex0 hrep0
  have helem0 : (if head + 0 < cap then head + 0 else head + 0 - cap) = head := by
    simp [hhd_lt]
  rw [helem0] at hex0 hrep0
  sep_rw [hex0]
  let elemPtr := bufPtr + BitVec.ofNat 64 (head * 112)
  dsimp only [ChainEpochOwn]
  conv in ChainEpochDirOwn _ elemPtr _ _ => unfold ChainEpochDirOwn
  conv in SpqrByteVecOwn _ elemPtr _ _ => unfold SpqrByteVecOwn
  sym_open_inv as
    ⟨padS, capS, bufS,
     helem_bnd, hdir_bnd, hpadS, hvec_bnd, hcS_le, hcS_lt, hbS_ne, hbS_bnd⟩
  have hrb : rb = { rb with
      sp := spF, x19 := sretPtr, x20 := selfPtr,
      x27 := BitVec.ofNat 64 links1.length, x29 := spF + 0x70#64 } := by
    cases rb; dsimp only at *; simp only [hsp, hx19, hx20, hx27, hx29]
  conv in regsOwn rb => rw [hrb]
  refine reaches_join_ptsTo (selfPtr + 8#64)
    (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by
      rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from
        addr_add_nat_add selfPtr 8 8]
      sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x178
  have hx8_elem : bufPtr +
      (BitVec.ofNat 64 head -
        (if decide (BitVec.ofNat 64 head < BitVec.ofNat 64 cap) = true then
          0#64 else BitVec.ofNat 64 cap)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = elemPtr := by
    change bufPtr + _ * 112#64 = _
    exact csel_head_madd0 hhd_lt hcap_lt63
  conv in regsOwn _ => rw [hx8_elem]
  sym_steps to 0x17c
  refine reaches_split_ptsTo (selfPtr + 8#64)
    (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from
    addr_add_nat_add selfPtr 8 8]
  have hset_eq : links1.set 0 { link0 with send := link0.send.clearNext } =
      Chain.clearSendNextPrefix 1 links1 := by
    rw [hlinks1_eq, clearSendNextPrefix_one]; rfl
  have hlen_clr : (Chain.clearSendNextPrefix 1 links1).length = links1.length :=
    ChainSendPure.length_clearSendNextPrefix 1 links1
  have hpack_ce :
      (SpqrByteVecOwn m.Block elemPtr .full [] ∗
        SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full link0.send.prev.data ∗
        AtomSep.ptsToU32 (elemPtr + 0x30#64) .full link0.send.ctr ∗
        ptsTo (elemPtr + 0x34#64) .full padS ∗
        ChainEpochDirOwn m.Block (elemPtr + 0x38#64) .full link0.recv) ⊢
      ChainEpochOwn m.Block elemPtr .full { link0 with send := link0.send.clearNext } := by
    unfold ChainEpochOwn
    dsimp only [CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.clearNext]
    refine Entails.trans ?_ (AtomSep.pure_sepConj_intro_left helem_bnd Entails.rfl)
    have hdir :
        (SpqrByteVecOwn m.Block elemPtr .full [] ∗
          SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full link0.send.prev.data ∗
          AtomSep.ptsToU32 (elemPtr + 0x30#64) .full link0.send.ctr ∗
          ptsTo (elemPtr + 0x34#64) .full padS) ⊢
        ChainEpochDirOwn m.Block elemPtr .full
          { link0.send with next := [] } := by
      unfold ChainEpochDirOwn
      apply Entails.trans _ (AtomSep.sepExists_intro _ padS)
      refine Entails.trans ?_
        (AtomSep.pure_sepConj_intro_left ⟨hdir_bnd, hpadS⟩ Entails.rfl)
      sep_perm
    refine Entails.trans ?_ (sepConj_mono_left _ hdir)
    sep_perm
  have hrep0' := hrep0 { link0 with send := link0.send.clearNext }
  rw [hset_eq] at hrep0'
  refine reaches_clear_byteVec_len m.Block elemPtr bufS capS link0.send.next
    hvec_bnd hcS_le hcS_lt hbS_ne hbS_bnd
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [hpack_ce]
  sep_rw [hrep0']
  sym_bind_regs rbCur
  apply reachesAt_done rfl
  rw [hlen_clr]
  have hsimd_cur : SimdPreserved rb0 rbCur := hsimd
  sym_pack_post [rbCur]

end LibsignalBinary.Proofs.Spqr.ChainSendLoop
