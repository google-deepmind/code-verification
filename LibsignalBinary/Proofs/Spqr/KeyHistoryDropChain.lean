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

/-!
# SPQR v1.6.0 `spqr::chain::Chain` Drop Glue (`LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain`)

Proves the `0-sorry` `AbiCallOk` contract `drop_chain_atom_ok` for
`core::ptr::drop_in_place<spqr::chain::Chain>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_mono_left bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  dropChainAtom SpqrChainPlacement SpqrChainCodeCtx addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok
  reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_merge_uninit reaches_prep_buf_dealloc
  lsl7_sub_lsl4 ofNat64_eq_zero_iff ofNat64_sub ofNat64_add
  decide_ofNat64_le_iff decide_ofNat64_lt_iff madd_112_eq
  drop_slice_chain_epoch_atom_ok
)

/-! ## 1. Shell Forgetting Helpers -/

private theorem uninit_of_u64x4 (p w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ⊢
      |==> ptsToUninit p 32 := by
  have heq :
      (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
        ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) := by
    rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 0x10#64 from addr_add_nat_add p 8 8,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w2).length = 8#64 from rfl,
      show p + 0x10#64 + 8#64 = p + 0x18#64 from addr_add_nat_add p 16 8]; rfl
  rw [heq]
  exact (by simp : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3).length = 32) ▸
    ptsTo_uninit_of_full p _

private theorem reaches_forget_u64x4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 w3 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 32 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (uninit_of_u64x4 p w0 w1 w2 w3)) (bupd_frame_r _ R)))
    hk

private theorem uninit_of_chain_tail32 (ptr ep0 ep1 : BitVec 64)
    (mj mo dir : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    (ptsToU64 (ptr + 0x38#64) .full ep0 ∗ ptsToU64 (ptr + 0x40#64) .full ep1 ∗
      ptsToU32 (ptr + 0x48#64) .full mj ∗ ptsToU32 (ptr + 0x4c#64) .full mo ∗
      ptsToU32 (ptr + 0x50#64) .full dir ∗ ptsTo (ptr + 0x54#64) .full pad) ⊢
      |==> ptsToUninit (ptr + 0x38#64) 32 := by
  have heq :
      (ptsToU64 (ptr + 0x38#64) .full ep0 ∗ ptsToU64 (ptr + 0x40#64) .full ep1 ∗
        ptsToU32 (ptr + 0x48#64) .full mj ∗ ptsToU32 (ptr + 0x4c#64) .full mo ∗
        ptsToU32 (ptr + 0x50#64) .full dir ∗ ptsTo (ptr + 0x54#64) .full pad) =
      ptsTo (ptr + 0x38#64) .full
        (leBytes64 ep0 ++ leBytes64 ep1 ++ leBytes32 mj ++ leBytes32 mo ++ leBytes32 dir ++ pad) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes64 ep0).length = 8#64 from rfl,
      show (ptr + 0x38#64) + 8#64 = ptr + 0x40#64 from addr_add_nat_add ptr 56 8,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes64 ep1).length = 8#64 from rfl,
      show (ptr + 0x40#64) + 8#64 = ptr + 0x48#64 from addr_add_nat_add ptr 64 8,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 mj).length = 4#64 from rfl,
      show (ptr + 0x48#64) + 4#64 = ptr + 0x4c#64 from addr_add_nat_add ptr 72 4,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 mo).length = 4#64 from rfl,
      show (ptr + 0x4c#64) + 4#64 = ptr + 0x50#64 from addr_add_nat_add ptr 76 4,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 dir).length = 4#64 from rfl,
      show (ptr + 0x50#64) + 4#64 = ptr + 0x54#64 from addr_add_nat_add ptr 80 4]; rfl
  rw [heq]
  exact (by simp [hpad] :
    (leBytes64 ep0 ++ leBytes64 ep1 ++ leBytes32 mj ++ leBytes32 mo ++ leBytes32 dir ++ pad).length = 32) ▸
    ptsTo_uninit_of_full (ptr + 0x38#64) _

private theorem reaches_forget_chain_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} (ptr w4 w5 w6 ep0 ep1 : BitVec 64)
    (mj mo dir : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit ptr 32 ∗
      ptsToU64 (ptr + 0x20#64) .full w4 ∗ ptsToU64 (ptr + 0x20#64 + 8#64) .full w5 ∗
      ptsToU64 (ptr + 0x20#64 + 16#64) .full w6 ∗
      ptsToU64 (ptr + 0x38#64) .full ep0 ∗ ptsToU64 (ptr + 0x40#64) .full ep1 ∗
      ptsToU32 (ptr + 0x48#64) .full mj ∗ ptsToU32 (ptr + 0x4c#64) .full mo ∗
      ptsToU32 (ptr + 0x50#64) .full dir ∗ ptsTo (ptr + 0x54#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 88 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_vecHdr24 (ptr + 0x20#64) w4 w5 w6 (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ (uninit_of_chain_tail32 ptr ep0 ep1 mj mo dir hpad))
        (bupd_frame_r _ _))) ?_
  refine reaches_merge_uninit ptr 32 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 56 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame) hk

@[expose] def dropSliceChainEpochEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap physAvail slotsAvail

theorem drop_slice_chain_epoch_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ChainDefs.dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochEmptySpec m.Heap basePtr physAvail slotsAvail freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := KeyHistoryDrop.dropSliceChainEpochSpec m.Heap m.Block basePtr []
      physAvail slotsAvail freeStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (drop_slice_chain_epoch_atom_ok m basePtr [] physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  · dsimp only [dropSliceChainEpochEmptySpec, KeyHistoryDrop.dropSliceChainEpochSpec,
      Defs.ChainEpochSliceOwn]
    sym_open_inv as ⟨hx0, hx1⟩; rw [Carbon.emp_sepConj]
    exact Entails.trans Entails.rfl (Carbon.assert_pure_left (Carbon.pure_intro
      ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩))
  · dsimp only [dropSliceChainEpochEmptySpec, KeyHistoryDrop.dropSliceChainEpochSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, Carbon.emp_sepConj]
    exact Entails.rfl

/-! ## 2. `drop_in_place<spqr::chain::Chain>` (`dropChainAtom`) -/

/-- `AbiSpec` for `core::ptr::drop_in_place<spqr::chain::Chain>(ptr @ x0)`. -/
@[expose] def dropChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗
    ChainOwn block ptr .full ch ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit ptr 88 ∗
    heap physAvail slotsAvail

theorem dropChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropChainSpec heap block ptr ch physAvail slotsAvail freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropChainSpec heap block ptr ch physAvail slotsAvail freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } rb

private theorem CsAboveX22.step_call_simd {rb0 rb1 rbCall rbRet : MachineRegs}
    (h0 : CsAboveX22 rb0 rb1) (hcs : CalleeSavedPreserved rbCall rbRet)
    (hsimd : rbCall.simd = rb1.simd := by rfl) :
    CsAboveX22 rb0 { rb1 with simd := rbRet.simd } :=
  { x23_eq := h0.x23_eq, x24_eq := h0.x24_eq, x25_eq := h0.x25_eq
    x26_eq := h0.x26_eq, x27_eq := h0.x27_eq, x28_eq := h0.x28_eq
    d8_eq := hcs.d8_eq.trans (hsimd ▸ h0.d8_eq), d9_eq := hcs.d9_eq.trans (hsimd ▸ h0.d9_eq)
    d10_eq := hcs.d10_eq.trans (hsimd ▸ h0.d10_eq), d11_eq := hcs.d11_eq.trans (hsimd ▸ h0.d11_eq)
    d12_eq := hcs.d12_eq.trans (hsimd ▸ h0.d12_eq), d13_eq := hcs.d13_eq.trans (hsimd ▸ h0.d13_eq)
    d14_eq := hcs.d14_eq.trans (hsimd ▸ h0.d14_eq), d15_eq := hcs.d15_eq.trans (hsimd ▸ h0.d15_eq) }

private theorem CsAboveX22.of_step {rb0 rb1 : MachineRegs}
    (h0 : CsAboveX22 rb0 rb1) (rbCur : MachineRegs)
    (hx23 : rbCur.x23 = rb1.x23 := by rfl) (hx24 : rbCur.x24 = rb1.x24 := by rfl)
    (hx25 : rbCur.x25 = rb1.x25 := by rfl) (hx26 : rbCur.x26 = rb1.x26 := by rfl)
    (hx27 : rbCur.x27 = rb1.x27 := by rfl) (hx28 : rbCur.x28 = rb1.x28 := by rfl)
    (hsimd : rbCur.simd = rb1.simd := by rfl) :
    CsAboveX22 rb0 rbCur :=
  { x23_eq := hx23.trans h0.x23_eq, x24_eq := hx24.trans h0.x24_eq
    x25_eq := hx25.trans h0.x25_eq, x26_eq := hx26.trans h0.x26_eq
    x27_eq := hx27.trans h0.x27_eq, x28_eq := hx28.trans h0.x28_eq
    d8_eq := hsimd ▸ h0.d8_eq, d9_eq := hsimd ▸ h0.d9_eq
    d10_eq := hsimd ▸ h0.d10_eq, d11_eq := hsimd ▸ h0.d11_eq
    d12_eq := hsimd ▸ h0.d12_eq, d13_eq := hsimd ▸ h0.d13_eq
    d14_eq := hsimd ▸ h0.d14_eq, d15_eq := hsimd ▸ h0.d15_eq }

local macro "drop_chain_dealloc_finish" m:ident ptr:ident bufPtr:ident cap:ident
    phys:ident slots:ident fsn:ident hdealloc:ident hcs0:ident hcsA:ident hcsB:ident hcsCall:ident : tactic =>
  `(tactic| (
    sym_steps to 0x8c
    rw [lsl7_sub_lsl4 ‹$cap * 112 < 2 ^ 63›]
    sym_call (dealloc_no_refund_ok $m $bufPtr ($cap * 112) $phys $slots $fsn $hdealloc)
    refine reaches_forget_u64x4 $ptr _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]
    exact (((($hcs0).step_call_simd $hcsA).step_call_simd $hcsB).step_call_simd $hcsCall).of_step rbCur))

private theorem drop_chain_links_part {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr spFrame : BitVec 64) (links : List ChainEpoch)
    (physAvail slotsAvail freeStackNeed : Nat)
    (rb0 rb : MachineRegs)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl)
    (hdealloc : ∀ (p : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req pa sa freeStackNeed))
    (hx0 : rb.x0 = ptr)
    (hsp_rb : rb.sp = spFrame)
    (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr dropChainAtom.id + 0x10#64)
      (pl.atomAddr dropChainAtom.id + 0x90#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (32 + freeStackNeed) ∗
        VecDequeChainEpochOwn m.Block ptr .full links ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spFrame ∧ rb1.x19 = ptr ∧ CsAboveX22 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame (32 + freeStackNeed) ∗
        ptsToUninit ptr 32 ∗ m.Heap physAvail slotsAvail) := by
  unfold ReachesAt
  have hven_s1 := hpl.ven_drop_chain_slice1
  have hven_s2 := hpl.ven_drop_chain_slice2
  have hven_d1 := hpl.ven_drop_chain_dealloc1
  have hrb_eq : rb = { rb with x0 := ptr, sp := spFrame } := by cases rb; subst hx0 hsp_rb; rfl
  sym_open_inv [VecDequeChainEpochOwn]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1c
  sym_branch hcbz_len
  · have hnil : links = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hcbz_len)
    subst hnil; simp only [List.length_nil] at *
    sym_steps to 0x68
    have hcall_empty := drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail
      freeStackNeed hpl hctx hdealloc
    sym_call hcall_empty; have hcsA := hcs
    sym_steps to 0x74; sym_call hcall_empty; have hcsB := hcs
    sym_branch hcbz_cap
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_cap
      subst hc0; simp only [ite_true]
      refine reaches_forget_u64x4 ptr _ _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact ((hcs0.step_call_simd hcsA).step_call_simd hcsB).of_step rbCur
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_cap
      have hhd_le : head ≤ cap := Nat.le_of_lt (‹0 < cap → head < cap› (by omega))
      simp only [hc_ne, Nat.add_zero, hhd_le, ite_false, ite_true, Defs.ChainEpochSliceOwn,
        Carbon.emp_sepConj]
      refine reaches_merge_uninit bufPtr (head * 112) ((cap - head) * 112)
        (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show head * 112 + (cap - head) * 112 = cap * 112 by rw [← Nat.add_mul, Nat.add_sub_of_le hhd_le]]
      drop_chain_dealloc_finish m ptr bufPtr cap physAvail slotsAvail freeStackNeed hdealloc
        hcs0 hcsA hcsB hcs
  · have hlen_pos : 1 ≤ links.length := by
      by_contra h0
      have hz : links.length = 0 := by omega
      rw [hz] at hcbz_len; simp at hcbz_len
    have hc_ne : cap ≠ 0 := by omega
    have hhd_lt : head < cap := ‹0 < cap → head < cap› (by omega)
    have hlo : decide (BitVec.ofNat 64 head < BitVec.ofNat 64 cap) = true := by
      rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_true_iff]; exact hhd_lt
    sym_steps to 0x38
    rw [ofNat64_sub (Nat.le_of_lt hhd_lt) (by omega)]
    sym_branch hls
    · have hle_rem : links.length ≤ cap - head := by
        rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_true_iff] at hls; exact hls
      have hno_wrap : head + links.length ≤ cap := by omega
      simp only [hc_ne, hno_wrap, ite_false, ite_true]
      sym_steps to 0x68
      rw [ofNat64_add (a := head) (b := links.length) (by omega),
        ofNat64_sub (a := head + links.length) (b := head) (by omega) (by omega),
        show head + links.length - head = links.length by omega,
        madd_112_eq bufPtr (k := head) (by omega)]
      sym_call (drop_slice_chain_epoch_atom_ok m (bufPtr + BitVec.ofNat 64 (head * 112)) links
        physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
      have hcsA := hcs
      sym_steps to 0x74
      sym_call (drop_slice_chain_epoch_empty_atom_ok m bufPtr physAvail slotsAvail
        freeStackNeed hpl hctx hdealloc)
      have hcsB := hcs
      refine reaches_merge_uninit bufPtr (head * 112) (links.length * 112)
        (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show head * 112 + links.length * 112 = (head + links.length) * 112 from (Nat.add_mul _ _ _).symm]
      refine reaches_merge_uninit bufPtr ((head + links.length) * 112)
        ((cap - (head + links.length)) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show (head + links.length) * 112 + (cap - (head + links.length)) * 112 = cap * 112 by
        rw [← Nat.add_mul, Nat.add_sub_of_le hno_wrap]]
      sym_branch hcbz_cap
      · exfalso; exact hc_ne ((ofNat64_eq_zero_iff (by omega)).mp hcbz_cap)
      · drop_chain_dealloc_finish m ptr bufPtr cap physAvail slotsAvail freeStackNeed hdealloc
          hcs0 hcsA hcsB hcs
    · have hgt_rem : ¬ links.length ≤ cap - head := by
        rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_false_iff_not] at hls; exact hls
      have hwrap : ¬ head + links.length ≤ cap := by omega
      simp only [hc_ne, hwrap, ite_false, ite_true]
      sym_steps to 0x68
      have htake_len : (links.take (cap - head)).length = cap - head := List.length_take_of_le (by omega)
      have hdrop_len : (links.drop (cap - head)).length = links.length - (cap - head) := List.length_drop
      conv in regsOwn _ =>
        rw [ofNat64_sub (a := links.length) (b := cap - head) (by omega) (by omega),
          ofNat64_sub (a := cap) (b := head) (by omega) (by omega),
          ← hdrop_len, ← htake_len, madd_112_eq bufPtr (k := head) (by omega)]
      sym_call (drop_slice_chain_epoch_atom_ok m (bufPtr + BitVec.ofNat 64 (head * 112))
        (links.take (cap - head)) physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
      have hcsA := hcs; rw [htake_len]
      sym_steps to 0x74
      sym_call (drop_slice_chain_epoch_atom_ok m bufPtr (links.drop (cap - head))
        physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
      have hcsB := hcs; rw [hdrop_len]
      refine reaches_merge_uninit bufPtr ((links.length - (cap - head)) * 112)
        ((head - (links.length - (cap - head))) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show (links.length - (cap - head)) * 112 + (head - (links.length - (cap - head))) * 112 =
        head * 112 by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]]
      refine reaches_merge_uninit bufPtr (head * 112) ((cap - head) * 112)
        (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show head * 112 + (cap - head) * 112 = cap * 112 by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]]
      sym_branch hcbz_cap
      · exfalso; exact hc_ne ((ofNat64_eq_zero_iff (by omega)).mp hcbz_cap)
      · drop_chain_dealloc_finish m ptr bufPtr cap physAvail slotsAvail freeStackNeed hdealloc
          hcs0 hcsA hcsB hcs

/-- Verified `AbiCallOk` contract for `drop_in_place<spqr::chain::Chain>`. -/
theorem drop_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropChainSpec m.Heap m.Block ptr ch physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_d2 := hpl.ven_drop_chain_dealloc2
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropChainSpec]
  sym_open_inv [ChainOwn]; subst ‹rb0.x0 = ptr›
  sym_stack_alloc 48; sym_steps to 0x10
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  have hstack_eq : 80 + freeStackNeed - 48 = 32 + freeStackNeed := by omega
  rw [hstack_eq]; sym_bind_regs rbEntry
  have hlinks := drop_chain_links_part m rb0.x0 (rb0.sp - 48#64) ch.links
    physAvail slotsAvail freeStackNeed rb0 rbEntry hsp_al hpl hctx hcode hdealloc rfl rfl {}
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hlinks ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩; unfold CsAboveX22 at hcs1; rw [← hstack_eq]
  sym_open_inv [SpqrByteVecOwn]
  have hrb1 : rb1 = { rb1 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by
    cases rb1; subst hsp1 hx19_1; rfl
  conv in regsOwn _ => rw [hrb1]
  sym_steps to 0x94
  sym_branch hcbz_nr
  · have hnr0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_nr
    subst hnr0; simp only [ite_true]
    sym_steps to 0xbc; sym_stack_free
    refine reaches_forget_chain_rest rb0.x0 _ _ _ _ _ _ _ _ ‹pad.length = 4›
      (by sep_frame; exact Entails.rfl) ?_
    sym_ret
  · have hnr_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_nr
    simp only [hnr_ne, ite_false, ite_true]
    refine reaches_prep_buf_dealloc bufPtr ch.nextRoot cap (by omega) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0xac; sym_stack_free
    refine reaches_forget_chain_rest rb0.x0 _ _ _ _ _ _ _ _ ‹pad.length = 4›
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail freeStackNeed hdealloc)

end LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain
