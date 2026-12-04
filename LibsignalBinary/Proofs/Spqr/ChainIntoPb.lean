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
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.CarbonHoareBase
meta import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop

/-!
# SPQR v1.6.0 `Chain::into_pb` (`LibsignalBinary.Proofs.Spqr.ChainIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract `chain_into_pb_sym_ok` for the exported symbol
`spqrChainIntoPbSym` (`spqr::chain::Chain::into_pb(self @ x0, sret @ x8)`), establishing
`ChainPBOwn m.Block sretPtr .full ch.intoPb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Entails Reaches regsOwn)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
)
open CryptoVerification.LibsignalSpqrV1 (Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainIntoPbSym ChainEpochSliceOwn ChainEpochPBSliceOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainIntoPbAtom SpqrChainPlacement SpqrChainCodeCtx
  optAllocPhysCost optAllocSlotsCost VecDequeChainEpochWithCapOwn
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
  chainEpochPBSliceOwn_append
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
  lsl7_sub_lsl4 ofNat64_eq_zero_iff madd_112_eq
)
open LibsignalBinary.Proofs.Common.CarbonHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (
  intoPb_len_le_max ofNat64_sub ofNat64_add decide_ofNat64_lt_iff intoPb_umulh_div7 intoPbMapFn
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop (
  intoPb_loop1 intoPb_loop2 chainIntoPbSpec intoPb_epilogue
)

private theorem simdPreserved_of_csAbove {a b c d : Carbon.MachineRegs}
    (hab : Carbon.CalleeSavedPreserved a { a with simd := b.simd })
    (hcd : KeyHistoryDrop.CsAboveX20 c d) (hbc : c.simd = b.simd := by rfl) :
    Carbon.CalleeSavedPreserved a { a with simd := d.simd } :=
  { d8_eq := hcd.d8_eq.trans (hbc ▸ hab.d8_eq), d9_eq := hcd.d9_eq.trans (hbc ▸ hab.d9_eq)
    d10_eq := hcd.d10_eq.trans (hbc ▸ hab.d10_eq), d11_eq := hcd.d11_eq.trans (hbc ▸ hab.d11_eq)
    d12_eq := hcd.d12_eq.trans (hbc ▸ hab.d12_eq), d13_eq := hcd.d13_eq.trans (hbc ▸ hab.d13_eq)
    d14_eq := hcd.d14_eq.trans (hbc ▸ hab.d14_eq), d15_eq := hcd.d15_eq.trans (hbc ▸ hab.d15_eq) }

private theorem bv64_ofNat_beq_false {a b : Nat} (hne : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  rw [Bool.eq_false_iff]; intro heq
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at ht; omega

private theorem bv64_ne0_beq_false {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; exact hne ((ofNat64_eq_zero_iff hlt).mp heq)

private theorem intoPb_madd_sub0 (bufPtr : BitVec 64) {k : Nat} (hk : k * 112 < 2 ^ 64) :
    BitVec.ofNat 64 k * BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) -
        0#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) + bufPtr =
      bufPtr + BitVec.ofNat 64 (k * 112) := by
  rw [BitVec.zero_mul, BitVec.sub_zero, BitVec.add_comm]; exact madd_112_eq bufPtr hk

private theorem stk168_eq_segments (spF : BitVec 64) :
    Carbon.ptsToUninit (spF + 24#64) 168 =
      (Carbon.ptsToUninit (spF + 24#64) 4 ∗ Carbon.ptsToUninit (spF + 0x1c#64) 148 ∗
       Carbon.ptsToUninit (spF + 0x1c#64 + BitVec.ofNat 64 148) 16) := by
  have hs := ptsToUninit_eq_segments [4, 148, 16] (spF + 24#64) (by decide)
  dsimp only [listNatSum, UninitSegments] at hs
  rw [addr_add_nat_add spF 24 4] at hs; exact hs

private theorem reaches_cleanup_stk148 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) {stk : List (BitVec 8)}
    (hstk : stk.length = 148)
    (hp : P ⊢ (Carbon.ptsToUninit (spF + 24#64) 4 ∗ Carbon.ptsTo (spF + 0x1c#64) .full stk ∗
        Carbon.ptsToUninit (spF + 0x1c#64 + BitVec.ofNat 64 148) 16) ∗ R)
    (hk : Reaches onExit pc (Carbon.ptsToUninit (spF + 24#64) 168 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp (reaches_forget_ptsTo (spF + 0x1c#64) 148
    (by sep_frame; exact Entails.rfl) hstk ?_)
  exact Reaches.mono_pre (by rw [stk168_eq_segments spF]; sep_perm) hk

private abbrev IntoPbWrappedFrame (block : BitVec 64 → Nat → SepProp)
    (rb0 : Carbon.MachineRegs) (ch : Chain) (cap head : Nat) (bufPtr : BitVec 64)
    (pad stkInit : List (BitVec 8)) : SepProp :=
  Carbon.ptsToUninit (rb0.sp - 288#64) 4 ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 4#64) .full (leBytes32 ch.dir.toI32) ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 8#64) .full (leBytes64 ch.currentEpoch ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
  Carbon.ptsToUninit (rb0.sp - 288#64 + 24#64) 4 ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 0x1c#64) .full stkInit ∗
  Carbon.ptsToUninit (rb0.sp - 288#64 + 0x1c#64 + BitVec.ofNat 64 148) 16 ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 192#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 208#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 224#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 240#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 256#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  Carbon.ptsTo (rb0.sp - 288#64 + 272#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
  Carbon.ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ Carbon.ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
  Carbon.ptsToU64 (rb0.x0 + 0x10#64) .full (BitVec.ofNat 64 head) ∗
  Carbon.ptsToU64 (rb0.x0 + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
  Defs.SpqrByteVecOwn block (rb0.x0 + 0x20#64) .full ch.nextRoot ∗
  Carbon.ptsToU64 (rb0.x0 + 0x38#64) .full ch.currentEpoch ∗
  Carbon.ptsToU64 (rb0.x0 + 0x40#64) .full ch.sendEpoch ∗
  Carbon.ptsToU32 (rb0.x0 + 0x48#64) .full ch.params.maxJump ∗
  Carbon.ptsToU32 (rb0.x0 + 0x4c#64) .full ch.params.maxOooKeys ∗
  Carbon.ptsToU32 (rb0.x0 + 0x50#64) .full ch.dir.toI32 ∗ Carbon.ptsTo (rb0.x0 + 0x54#64) .full pad

set_option maxHeartbeats 400000 in
private theorem intoPb_wrapped {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ch : Chain) (cap head : Nat) (bufPtr newBufPtr : BitVec 64)
    (pad stkInit : List (BitVec 8)) (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (rb0 rb_al : Carbon.MachineRegs) (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl)
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rb0.sp.toNat)
    (hspF_al : (rb0.sp - 288#64).toNat % 16 = 0) (hspF_bnd288 : (rb0.sp - 288#64).toNat + 288 ≤ 2 ^ 64)
    (htr_dir : BitVec.truncate 32 (BitVec.zeroExtend 64 ch.dir.toI32) = ch.dir.toI32)
    (hself_bnd : rb0.x0.toNat + 0x58 ≤ 2 ^ 64) (hsret_bnd : rb0.x8.toNat + 0x50 ≤ 2 ^ 64)
    (hpad : pad.length = 4) (hstkInit : stkInit.length = 148) (hlen_pos : 1 ≤ ch.links.length)
    (hlen_le_cap : ch.links.length ≤ cap) (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hhd_lt : head < cap) (hwrap : ¬ head + ch.links.length ≤ cap)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hlen_lt63 : ch.links.length * 112 < 2 ^ 63)
    (hnew_ne : newBufPtr ≠ 0#64) (hnew_al8 : newBufPtr.toNat % 8 = 0)
    (hnew_bnd : newBufPtr.toNat + ch.links.length * 112 ≤ 2 ^ 64)
    (hsp_ra : rb_al.sp = rb0.sp - 288#64) (hx29_ra : rb_al.x29 = rb0.sp - 288#64 + 192#64)
    (hx0_ra : rb_al.x0 = newBufPtr) (hx19_ra : rb_al.x19 = rb0.x0) (hx20_ra : rb_al.x20 = rb0.x8)
    (hx22_ra : rb_al.x22 = BitVec.ofNat 64 ch.links.length) (hx24_ra : rb_al.x24 = 8#64)
    (hx25_ra : rb_al.x25 = BitVec.ofNat 64 ch.links.length) (hx26_ra : rb_al.x26 = ch.sendEpoch)
    (hx27_ra : rb_al.x27 = BitVec.ofNat 64 head) (hx28_ra : rb_al.x28 = bufPtr)
    (hx3_ra : rb_al.x3 = BitVec.ofNat 64 cap)
    (hcs_al : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := rb_al.simd }) :
    Reaches onExit (pl.atomAddr chainIntoPbAtom.id + 0x9c#64)
      (ctx ∗ regsOwn rb_al ∗
        Carbon.StackBelow (rb0.sp - 288#64) (352 + allocStackNeed + freeStackNeed - 288) ∗
        IntoPbWrappedFrame m.Block rb0 ch cap head bufPtr pad stkInit ∗
        ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch.links.take (cap - head)) ∗
        ChainEpochSliceOwn m.Block bufPtr .full (ch.links.drop (cap - head)) ∗
        Carbon.ptsToUninit (bufPtr + BitVec.ofNat 64 ((ch.links.drop (cap - head)).length * 112))
          ((head - (ch.links.drop (cap - head)).length) * 112) ∗
        m.Block bufPtr (cap * 112) ∗
        Carbon.ptsToUninit newBufPtr (ch.links.length * 112) ∗ m.Block newBufPtr (ch.links.length * 112) ∗
        Carbon.ptsToUninit rb0.x8 0x50 ∗
        m.Heap (physAvail - mallocPhysCost (ch.links.length * 112))
          (slotsAvail - mallocSlotsCost (ch.links.length * 112)))
      (ChainIntoPbLoop.exactAbiPost rb0
        (chainIntoPbSpec m.Heap m.Block rb0.x0 rb0.x8 ch physAvail slotsAvail allocStackNeed freeStackNeed)) := by
  dsimp only [IntoPbWrappedFrame]
  let len := ch.links.length; let firstLen := cap - head; let wrapLen := len - firstLen
  have hcap_ne0 : cap ≠ 0 := by omega
  have hfirst_pos : 1 ≤ firstLen := by omega
  have hwrap_pos : 1 ≤ wrapLen := by omega
  have hlo_hd : decide (BitVec.ofNat 64 head < BitVec.ofNat 64 cap) = true := by
    rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_true_iff]; exact hhd_lt
  obtain ⟨f0, fRest, hf_eq⟩ := List.exists_cons_of_ne_nil (show ch.links.take firstLen ≠ [] by
    intro h; have := congrArg List.length h; rw [List.length_take_of_le (by omega), List.length_nil] at this; omega)
  obtain ⟨w0, wRest, hw_eq⟩ := List.exists_cons_of_ne_nil (show ch.links.drop firstLen ≠ [] by
    intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega)
  have hf_len : (f0 :: fRest).length = firstLen := by rw [← hf_eq, List.length_take_of_le (by omega)]
  have hw_len : (w0 :: wRest).length = wrapLen := by rw [← hw_eq, List.length_drop]
  have hhi_true : decide (BitVec.ofNat 64 (cap - head) < BitVec.ofNat 64 ch.links.length) = true := by
    rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_true_iff]; omega
  have hlo_false : decide (BitVec.ofNat 64 ch.links.length < BitVec.ofNat 64 (cap - head)) = false := by
    rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
  have hne_hd_cap := bv64_ofNat_beq_false (a := head) (b := cap) (by omega) (by omega) (by omega)
  have hrb_al : rb_al = { rb_al with
      sp := rb0.sp - 288#64, x29 := rb0.sp - 288#64 + 192#64,
      x0 := newBufPtr, x19 := rb0.x0, x20 := rb0.x8, x22 := BitVec.ofNat 64 ch.links.length,
      x24 := 8#64, x25 := BitVec.ofNat 64 ch.links.length, x26 := ch.sendEpoch,
      x27 := BitVec.ofNat 64 head, x28 := bufPtr, x3 := BitVec.ofNat 64 cap } := by
    cases rb_al; dsimp only at *
    simp only [hsp_ra, hx29_ra, hx0_ra, hx19_ra, hx20_ra, hx22_ra, hx24_ra, hx25_ra, hx26_ra, hx27_ra, hx28_ra, hx3_ra]
  conv in regsOwn rb_al => rw [hrb_al]
  sym_steps to 0xb4
  conv in regsOwn _ => rw [ofNat64_sub (by omega) (by omega), ofNat64_add (by omega)]
  sym_steps to 0xb8
  conv in regsOwn _ => rw [ofNat64_sub (by omega) (by omega)]
  sym_steps to 0x12c
  conv in regsOwn _ =>
    rw [lsl7_sub_lsl4 (cap := wrapLen) (by omega), lsl7_sub_lsl4 (cap := firstLen) (by omega),
      (show BitVec.truncate 64 ((BitVec.zeroExtend 128 ((BitVec.ofNat 64 (firstLen * 112) - 112#64) >>> 4) *
          2635249153387078803#128) >>> 64) = BitVec.ofNat 64 (firstLen - 1) from intoPb_umulh_div7 hfirst_pos (by omega)),
      show BitVec.ofNat 64 (firstLen - 1) + 1#64 = BitVec.ofNat 64 firstLen by
        rw [ofNat64_add (by omega)]; congr 1; omega,
      intoPb_madd_sub0 bufPtr (by omega),
      show rb0.sp - 288#64 + 192#64 - 64#64 = rb0.sp - 288#64 + 0x80#64 by bv_omega]
  rw [show ch.links.length * 112 = firstLen * 112 + wrapLen * 112 by omega]
  refine reaches_split_uninit newBufPtr (firstLen * 112) (wrapLen * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [firstLen] at hf_eq hw_eq; rw [hf_eq, hw_eq, ← hf_len]
  sym_bind_regs rbL1
  have hx17_l1 : rbL1.x17 = bufPtr + BitVec.ofNat 64 (head * 112) + 56#64 := by
    have hm112 := madd_112_eq bufPtr (k := head) (by omega); dsimp only [rbL1]; rw [← hm112]; bv_omega
  have hl1 := intoPb_loop1 (onExit := onExit) m.Block hcode (rb0.sp - 288#64) rbL1 hspF_al hspF_bnd288 f0 fRest
    (bufPtr + BitVec.ofNat 64 (head * 112)) newBufPtr stkInit rbL1
    (by rw [hf_len]; omega)
    (by rw [hf_len]; exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega))
    (by rw [hf_len]; dsimp only [firstLen, len] at *; omega) hstkInit rfl rfl rfl rfl rfl rfl hx17_l1 rfl rfl {}
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hl1 ?_
  sym_open_inv as ⟨rbAfter1, stkAfter1, hsp1, hx29_1, hx0_1, hx3_1, hx8_1, hx9_1, hx10_1,
    hx11_1, hx19_1, hx20_1, hcs1, hstk1⟩
  have hcbz9_false := bv64_ne0_beq_false (n := wrapLen * 112) (by omega) (by omega)
  have hrb1 : rbAfter1 = { rbAfter1 with
      sp := rb0.sp - 288#64, x29 := rb0.sp - 288#64 + 0xc0#64,
      x0 := newBufPtr, x3 := BitVec.ofNat 64 cap, x8 := BitVec.ofNat 64 firstLen,
      x9 := BitVec.ofNat 64 (wrapLen * 112), x10 := rb0.sp - 288#64 + 0x80#64,
      x11 := 0x2492492492492493#64, x28 := bufPtr } := by
    have hx28_1 : rbAfter1.x28 = bufPtr := hcs1.x28_eq
    have hf_len' : fRest.length + 1 = firstLen := by simpa [List.length_cons] using hf_len
    dsimp only [rbL1] at hx0_1 hx3_1 hx8_1 hx9_1 hx10_1 hx11_1; rw [hf_len'] at hx8_1
    cases rbAfter1; dsimp only at *; simp only [hsp1, hx29_1, hx0_1, hx3_1, hx8_1, hx9_1, hx10_1, hx11_1, hx28_1]
  conv in regsOwn rbAfter1 => rw [hrb1]
  sym_steps to 0x200
  conv in regsOwn _ =>
    rw [(show BitVec.truncate 64 ((BitVec.zeroExtend 128 ((BitVec.ofNat 64 (wrapLen * 112) - 112#64) >>> 4) *
            2635249153387078803#128) >>> 64) = BitVec.ofNat 64 (wrapLen - 1) from intoPb_umulh_div7 hwrap_pos (by omega)),
      show BitVec.ofNat 64 firstLen + BitVec.ofNat 64 (wrapLen - 1) + 1#64 = BitVec.ofNat 64 len by
        rw [ofNat64_add (by omega), ofNat64_add (by omega)]; congr 1; omega,
      show rb0.sp - 288#64 + 0xc0#64 - 64#64 = rb0.sp - 288#64 + 0x80#64 by bv_omega]
  rw [hf_len, ← hw_len]; sym_bind_regs rbL2
  have hx15_l2 : rbL2.x15 = newBufPtr + BitVec.ofNat 64 (firstLen * 112) + 52#64 := by
    dsimp only [rbL2]; rw [madd_112_eq newBufPtr (k := firstLen) (by omega)]
  have hl2 := intoPb_loop2 (onExit := onExit) m.Block hcode (rb0.sp - 288#64) rbL1 hspF_al hspF_bnd288 w0 wRest
    bufPtr (newBufPtr + BitVec.ofNat 64 (firstLen * 112)) stkAfter1 rbL2
    (by rw [hw_len]; omega) (by rw [hw_len]; omega)
    (by rw [hw_len]; dsimp only [firstLen, wrapLen, len] at *; exact add_ofNat_bound (n1 := firstLen * 112) (n2 := wrapLen * 112) (by omega))
    hstk1 rfl rfl rfl rfl rfl rfl rfl hx15_l2 rfl (hcs1.of_step rbL2 (h28 := hcs1.x28_eq.symm))
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hl2 ?_
  sym_open_inv as ⟨rbAfter2, stkAfter2, hsp2, hx29_2, hx0_2, hx2_2, hx3_2, hx8_2, hx11_2,
    hx19_2, hx20_2, hcs2, hstk2⟩
  have hrb2 : rbAfter2 = { rbAfter2 with
      sp := rb0.sp - 288#64, x29 := rb0.sp - 288#64 + 0xc0#64,
      x0 := newBufPtr, x2 := BitVec.ofNat 64 len, x3 := BitVec.ofNat 64 cap,
      x8 := BitVec.ofNat 64 firstLen, x11 := BitVec.ofNat 64 (wrapLen - 1), x25 := BitVec.ofNat 64 len } := by
    have hx25_2 : rbAfter2.x25 = BitVec.ofNat 64 len := hcs2.x25_eq
    have hw_len' : wRest.length = wrapLen - 1 := by simp [List.length_cons] at hw_len; omega
    dsimp only [rbL2] at hx0_2 hx2_2 hx3_2 hx8_2 hx11_2; rw [hw_len'] at hx11_2
    cases rbAfter2; dsimp only at *; simp only [hsp2, hx29_2, hx0_2, hx2_2, hx3_2, hx8_2, hx11_2, hx25_2]
  conv in regsOwn rbAfter2 => rw [hrb2]
  sym_steps to 0x2a8
  conv in regsOwn _ =>
    rw [show BitVec.ofNat 64 (wrapLen - 1) + BitVec.ofNat 64 (firstLen + 1) = BitVec.ofNat 64 len by
      rw [ofNat64_add (by omega)]; congr 1; omega]
  sym_steps to 0x334
  have hjoin_pb :
      (ChainEpochPBSliceOwn m.Block newBufPtr .full ((f0 :: fRest).map intoPbMapFn) ∗
        ChainEpochPBSliceOwn m.Block (newBufPtr + BitVec.ofNat 64 (firstLen * 112)) .full ((w0 :: wRest).map intoPbMapFn)) =
      ChainEpochPBSliceOwn m.Block newBufPtr .full (ch.links.map intoPbMapFn) := by
    rw [show newBufPtr + BitVec.ofNat 64 (firstLen * 112) =
        newBufPtr + BitVec.ofNat 64 (((f0 :: fRest).map intoPbMapFn).length * 112) by rw [List.length_map, hf_len],
      ← chainEpochPBSliceOwn_append, ← List.map_append, ← hf_eq, ← hw_eq, List.take_append_drop]
  sep_rw [Entails.of_eq hjoin_pb]; rw [hw_len]
  refine reaches_merge_uninit bufPtr (wrapLen * 112) ((head - wrapLen) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show wrapLen * 112 + (head - wrapLen) * 112 = head * 112 by omega]
  refine reaches_merge_uninit bufPtr (head * 112) (firstLen * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show head * 112 + firstLen * 112 = cap * 112 by omega, show firstLen * 112 + wrapLen * 112 = ch.links.length * 112 by omega]
  refine reaches_cleanup_stk148 (rb0.sp - 288#64) hstk2 (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb334
  refine Reaches.mono_pre ?_ (intoPb_epilogue m rb0.x0 rb0.x8 bufPtr newBufPtr
    cap ch.links.length head ch pad physAvail slotsAvail allocStackNeed freeStackNeed
    rb0 rb334 hpl hctx hcode hdealloc hsp0 hsp_bound hself_bnd hsret_bnd hpad
    hcap_lt63 hbuf_ne hbuf_al hbuf_bnd rfl hlen_lt63 hnew_ne hnew_al8 hnew_bnd
    rfl (by simp [rb334, hx19_2, rbL2, hx19_1, rbL1]) (by simp [rb334, hx20_2, rbL2, hx20_1, rbL1])
    rfl (by simp [rb334]; exact hcs2.x22_eq) rfl rfl
    (by simp [rb334]; exact hcs2.x26_eq) (by simp [rb334]; exact hcs2.x28_eq) rfl rfl
    (simdPreserved_of_csAbove (c := rbL1) (d := rbAfter2) hcs_al hcs2))
  have hmul_ne0 : ch.links.length * 112 ≠ 0 := by omega
  have hln_ne0 : ch.links.length ≠ 0 := by omega
  simp only [optAllocPhysCost, optAllocSlotsCost, hcap_ne0, hln_ne0, ite_false, htr_dir, Nat.mul_comm 112, hmul_ne0]
  sep_cancel

set_option maxHeartbeats 400000 in
/-- Verified `AbiCallOk` contract for `spqrChainIntoPbSym` (`Chain::into_pb`). -/
theorem chain_into_pb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch
        physAvail slotsAvail allocStackNeed freeStackNeed) := by
  rw [hpl.sym_chain_into_pb]
  have hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_sh := hpl.ven_into_pb_shim
  have hven_al := hpl.ven_into_pb_alloc
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainIntoPbSpec]
  sym_open_inv [ChainOwn]
  rw [vecDequeChainEpochOwn_eq_exists_cap]
  sym_open_inv [VecDequeChainEpochWithCapOwn]
  subst ‹rb0.x0 = selfPtr› ‹rb0.x8 = sretPtr›
  have hmax := ‹112 * ch.links.length ≤ MAX_MALLOC_REQ›
  have hlen_lt63 : ch.links.length * 112 < 2 ^ 63 := by
    dsimp only [MAX_MALLOC_REQ] at hmax; omega
  have hls_max : decide (BitVec.ofNat 64 ch.links.length ≤ 0x0124924924924924#64) = true :=
    intoPb_len_le_max hmax
  sym_stack_alloc 288
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : (rb0.sp - 288#64).toNat = rb0.sp.toNat - 288 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ rb0.sp.toNat; omega)]
    rfl
  have hspF_al : (rb0.sp - 288#64).toNat % 16 = 0 := by omega
  have hspF_bnd288 : (rb0.sp - 288#64).toNat + 288 ≤ 2 ^ 64 := by omega
  sym_steps to 0x74
  have htr_dir : BitVec.truncate 32 (BitVec.zeroExtend 64 ch.dir.toI32) = ch.dir.toI32 := by simp
  conv in Reaches _ _ _ _ =>
    arg 3
    simp only [BitVec.add_assoc]
  conv in regsOwn _ => rw [lsl7_sub_lsl4 hlen_lt63]
  by_cases hlen0 : ch.links.length = 0
  · have hlinks : ch.links = [] := List.eq_nil_of_length_eq_zero hlen0
    have hcbz23 : (BitVec.ofNat 64 (ch.links.length * 112) == 0#64) = true := by simp [hlen0]
    have hcbz25 : (BitVec.ofNat 64 ch.links.length == 0#64) = true := by simp [hlen0]
    sym_steps to 0x334
    sym_bind_regs rb334
    refine Reaches.mono_pre ?_ (intoPb_epilogue m rb0.x0 rb0.x8 bufPtr 8#64
      cap 0 head ch pad physAvail slotsAvail allocStackNeed freeStackNeed
      rb0 rb334 hpl hctx hcode hdealloc hsp0 ‹288 ≤ rb0.sp.toNat›
      ‹rb0.x0.toNat + 0x58 ≤ 2 ^ 64› ‹rb0.x8.toNat + 0x50 ≤ 2 ^ 64› ‹pad.length = 4›
      ‹cap * 112 < 2 ^ 63› ‹bufPtr ≠ 0#64› ‹bufPtr.toNat % 8 = 0›
      ‹bufPtr.toNat + cap * 112 ≤ 2 ^ 64› hlen0.symm (by decide) (by decide)
      (by decide) (by decide)
      rfl rfl rfl (by simp [rb334, hlen0]) rfl rfl rfl rfl rfl rfl rfl {})
    by_cases hold0 : cap = 0
    · simp only [hlinks, List.length_nil, Nat.mul_zero, optAllocPhysCost, optAllocSlotsCost,
        hold0, List.map_nil, ite_true, Nat.sub_zero, Carbon.emp_sepConj, htr_dir]
      sep_perm
    · have hhd_le : head ≤ cap := by omega
      simp only [hold0, hhd_le, ite_false, ite_true, hlinks, List.length_nil, Nat.add_zero,
        Nat.mul_zero, optAllocPhysCost, optAllocSlotsCost, ChainEpochSliceOwn, Carbon.emp_sepConj, htr_dir]
      have hmerge : (Carbon.ptsToUninit bufPtr (head * 112) ∗
          Carbon.ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) ((cap - head) * 112)) =
          Carbon.ptsToUninit bufPtr (cap * 112) := by
        rw [← Carbon.ptsToUninit_add (by omega),
          show head * 112 + (cap - head) * 112 = cap * 112 by
            rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]]
      rw [← hmerge]; sep_perm
  · let len := ch.links.length
    have hlen_pos : 1 ≤ len := by dsimp only [len]; omega
    have hcap_ne0 : cap ≠ 0 := by have := ‹ch.links.length ≤ cap›; omega
    have hhd_lt : head < cap := ‹0 < cap → head < cap› (by omega)
    have hcbz23_false := bv64_ne0_beq_false (n := ch.links.length * 112) (by omega) (by omega)
    have hcbz25_false := bv64_ne0_beq_false (n := ch.links.length) (by omega) (by omega)
    have hreq_ne0 : 112 * ch.links.length ≠ 0 := by omega
    have hne_nil : ch.links ≠ [] := fun hnil => hlen0 (by simp [hnil])
    have hreq_toNat : (BitVec.ofNat 64 (ch.links.length * 112)).toNat = ch.links.length * 112 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hphys_al : mallocPhysCost (BitVec.ofNat 64 (ch.links.length * 112)).toNat ≤ physAvail := by
      rw [hreq_toNat]; simpa [optAllocPhysCost, hreq_ne0, hne_nil, Nat.mul_comm] using ‹optAllocPhysCost (112 * ch.links.length) ≤ physAvail›
    have hslots_al : mallocSlotsCost (BitVec.ofNat 64 (ch.links.length * 112)).toNat ≤ slotsAvail := by
      rw [hreq_toNat]; simpa [optAllocSlotsCost, hreq_ne0, hne_nil, Nat.mul_comm] using ‹optAllocSlotsCost (112 * ch.links.length) ≤ slotsAvail›
    have hmax_al : (BitVec.ofNat 64 (ch.links.length * 112)).toNat ≤ MAX_MALLOC_REQ := by rw [hreq_toNat]; simpa [Nat.mul_comm] using hmax
    have hpos_al : 1 ≤ (BitVec.ofNat 64 (ch.links.length * 112)).toNat := by rw [hreq_toNat]; omega
    have hal16 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 := by decide
    have hal_req : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (BitVec.ofNat 64 (ch.links.length * 112)).toNat := by
      rw [hreq_toNat]; change 8 ≤ ch.links.length * 112; omega
    obtain ⟨ep0, restLinks, hlinks⟩ := List.exists_cons_of_ne_nil hne_nil
    have hlen_cons : restLinks.length + 1 = len := by dsimp only [len]; rw [hlinks, List.length_cons]
    sym_steps to 0x78; sym_call hshim; sym_steps to 0x88; sym_call (halloc physAvail slotsAvail)
    rw [hreq_toNat]; sym_bind_regs rb_al
    let newBufPtr := rb_al.x0
    sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
    have hcbz0_false := beq_false_of_ne hnew_ne
    change newBufPtr ≠ 0#64 at hnew_ne; change newBufPtr.toNat % 16 = 0 at hnew_al16
    change newBufPtr.toNat + ch.links.length * 112 ≤ 2 ^ 64 at hnew_bnd
    have hnew_al8 : newBufPtr.toNat % 8 = 0 := by omega
    sym_steps to 0x9c; sym_bind_regs rb9c
    have hcs_al : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := rb9c.simd } := by by_cs_preserved
    sep_rw [Entails.of_eq (stk168_eq_segments (rb0.sp - 288#64))]
    refine reaches_materialize_uninit (rb0.sp - 288#64 + 0x1c#64) 148 (by sep_frame; exact Entails.rfl) fun stkInit hstkInit => ?_
    have hlo_hd : decide (BitVec.ofNat 64 head < BitVec.ofNat 64 cap) = true := by
      rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_true_iff]; exact hhd_lt
    by_cases hwrap : head + len ≤ cap
    · have hlinks_nw : head + ch.links.length ≤ cap := hwrap
      simp only [hcap_ne0, hlinks_nw, ite_false, ite_true]
      have hhi_false : decide (BitVec.ofNat 64 (cap - head) < BitVec.ofNat 64 ch.links.length) = false := by
        rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
      have hne_hd_end := bv64_ofNat_beq_false (a := head) (b := head + ch.links.length) (by omega) (by omega) (by omega)
      sym_steps to 0xb4
      conv in regsOwn _ => rw [ofNat64_sub (by omega) (by omega), ofNat64_add (by omega)]
      sym_steps to 0xf4
      have hx8_sel :
          (if decide (BitVec.ofNat 64 ch.links.length < BitVec.ofNat 64 (cap - head)) = true then
            BitVec.ofNat 64 ch.links.length else BitVec.ofNat 64 (cap - head)) = BitVec.ofNat 64 len := by
        dsimp only [len]; rw [decide_ofNat64_lt_iff (by omega) (by omega)]
        by_cases hlt : ch.links.length < cap - head; · simp [hlt]
        · simp [show cap - head = ch.links.length by omega]
      sym_steps to 0xf8; conv in regsOwn _ => rw [hx8_sel]
      sym_steps to 0x12c
      conv in regsOwn _ =>
        rw [lsl7_sub_lsl4 (cap := len) hlen_lt63,
          (show BitVec.truncate 64 ((BitVec.zeroExtend 128 ((BitVec.ofNat 64 (len * 112) - 112#64) >>> 4) *
              2635249153387078803#128) >>> 64) = BitVec.ofNat 64 (len - 1) from intoPb_umulh_div7 hlen_pos hlen_lt63),
          show BitVec.ofNat 64 (len - 1) + 1#64 = BitVec.ofNat 64 len by rw [ofNat64_add (by omega)]; congr 1; omega,
          intoPb_madd_sub0 bufPtr (by omega),
          show rb0.sp - 288#64 + 192#64 - 64#64 = rb0.sp - 288#64 + 0x80#64 by bv_omega]
      sym_bind_regs rbL1
      have hx17_l1 : rbL1.x17 = bufPtr + BitVec.ofNat 64 (head * 112) + 56#64 := by
        have hm112 := madd_112_eq bufPtr (k := head) (by omega); dsimp only [rbL1]; rw [← hm112]; bv_omega
      dsimp only [len] at hlen_cons
      have hl1 := intoPb_loop1 (onExit := onExit) m.Block hcode (rb0.sp - 288#64) rbL1 hspF_al hspF_bnd288 ep0 restLinks
        (bufPtr + BitVec.ofNat 64 (head * 112)) newBufPtr stkInit rbL1
        (by rw [List.length_cons, hlen_cons]; exact hlen_lt63)
        (by rw [List.length_cons, hlen_cons]; exact add_ofNat_bound (n1 := head * 112) (n2 := len * 112) (by omega))
        (by rw [List.length_cons, hlen_cons]; exact hnew_bnd) hstkInit rfl rfl rfl rfl rfl rfl hx17_l1 rfl
        (by dsimp only [rbL1, len]; rw [List.length_cons, hlen_cons]) {}
      conv in ChainEpochSliceOwn _ _ _ ch.links => rw [hlinks]
      rw [← hlen_cons] at hnew_bnd
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hl1 ?_
      sym_open_inv as ⟨rbAfter1, stkAfter1, hsp1, hx29_1, hx0_1, hx3_1, hx8_1, hx9_1, hx10_1,
        hx11_1, hx19_1, hx20_1, hcs1, hstk1⟩
      dsimp only [rbL1] at hx0_1 hx3_1 hx8_1 hx9_1 hx10_1 hx11_1
      have hrb1 : rbAfter1 = { rbAfter1 with
          sp := rb0.sp - 288#64, x29 := rb0.sp - 288#64 + 0xc0#64,
          x0 := newBufPtr, x3 := BitVec.ofNat 64 cap, x8 := BitVec.ofNat 64 len,
          x9 := 0#64, x25 := BitVec.ofNat 64 len } := by
        have hx25_1 : rbAfter1.x25 = BitVec.ofNat 64 len := hcs1.x25_eq
        cases rbAfter1; dsimp only [len, newBufPtr, rb_al] at *
        simp only [hsp1, hx29_1, hx0_1, hx3_1, hx8_1, hx9_1, hx25_1]
      conv in regsOwn rbAfter1 => rw [hrb1]
      sym_steps to 0x334
      refine reaches_merge_uninit bufPtr (head * 112) (len * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show head * 112 + len * 112 = (head + len) * 112 by omega]
      refine reaches_merge_uninit bufPtr ((head + len) * 112) ((cap - (head + len)) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show (head + len) * 112 + (cap - (head + len)) * 112 = cap * 112 by omega]
      refine reaches_cleanup_stk148 (rb0.sp - 288#64) hstk1 (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb334; rw [hlen_cons] at hnew_bnd
      refine Reaches.mono_pre ?_ (intoPb_epilogue m rb0.x0 rb0.x8 bufPtr newBufPtr
        cap ch.links.length head ch pad physAvail slotsAvail allocStackNeed freeStackNeed
        rb0 rb334 hpl hctx hcode hdealloc hsp0 ‹288 ≤ rb0.sp.toNat›
        ‹rb0.x0.toNat + 0x58 ≤ 2 ^ 64› ‹rb0.x8.toNat + 0x50 ≤ 2 ^ 64› ‹pad.length = 4›
        ‹cap * 112 < 2 ^ 63› ‹bufPtr ≠ 0#64› ‹bufPtr.toNat % 8 = 0› ‹bufPtr.toNat + cap * 112 ≤ 2 ^ 64› rfl
        hlen_lt63 hnew_ne hnew_al8 hnew_bnd
        rfl (by simp [rb334, hx19_1, rbL1]) (by simp [rb334, hx20_1, rbL1])
        rfl (by simp [rb334]; exact hcs1.x22_eq) rfl rfl
        (by simp [rb334]; exact hcs1.x26_eq) (by simp [rb334]; exact hcs1.x28_eq) rfl rfl
        (simdPreserved_of_csAbove (c := rbL1) (d := rbAfter1) hcs_al hcs1))
      have hln_ne0 : ch.links.length ≠ 0 := by omega
      have hmul_ne0 : ch.links.length * 112 ≠ 0 := by omega
      dsimp only [newBufPtr, rb_al]; conv_rhs => rw [hlinks]
      simp only [optAllocPhysCost, optAllocSlotsCost, hcap_ne0, List.length_cons,
        hlen_cons, hln_ne0, ite_false, htr_dir, Nat.mul_comm 112, hmul_ne0]
      sep_cancel
    · have hlinks_w : ¬ head + ch.links.length ≤ cap := hwrap
      simp only [hcap_ne0, hlinks_w, ite_false, ite_true]
      refine Reaches.mono_pre ?_ (intoPb_wrapped m ch cap head bufPtr newBufPtr pad stkInit
        physAvail slotsAvail allocStackNeed freeStackNeed rb0 rb9c hpl hctx hcode hdealloc
        hsp0 hsp_bound hspF_al hspF_bnd288 htr_dir
        ‹rb0.x0.toNat + 0x58 ≤ 2 ^ 64› ‹rb0.x8.toNat + 0x50 ≤ 2 ^ 64› ‹pad.length = 4›
        hstkInit hlen_pos ‹ch.links.length ≤ cap› ‹cap * 112 < 2 ^ 63› hhd_lt hlinks_w
        ‹bufPtr ≠ 0#64› ‹bufPtr.toNat % 8 = 0› ‹bufPtr.toNat + cap * 112 ≤ 2 ^ 64›
        hlen_lt63 hnew_ne hnew_al8 hnew_bnd
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcs_al)
      dsimp only [IntoPbWrappedFrame, newBufPtr, rb_al]; simp only [List.length_drop]; sep_cancel

end LibsignalBinary.Proofs.Spqr.ChainIntoPb
