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

/-!
# SPQR v1.6.0 `ChainEpoch` Slice Drop Glue (`LibsignalBinary.Proofs.Spqr.KeyHistoryDrop`)

Proves the `0-sorry` `AbiCallOk` contract `drop_slice_chain_epoch_atom_ok` for
`core::ptr::drop_in_place<&mut [spqr::chain::ChainEpoch]>` and shared drop combinators in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_mono_left
  bupd_mono bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn ChainEpochSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  dropSliceChainEpochAtom SpqrChainPlacement SpqrChainCodeCtx add_ofNat_bound addr_add_nat_add
)

/-! ## 1. Shared Deallocation, Callee-Saved, `ReachesAt`, & Memory Combinators -/

/-- `free(ptr)` contract weakening `physAvail + freePhysRefund req` back to `physAvail` so drop
loops and `.jump26` tail-calls preserve caller heap budgets independent of hidden `Vec` capacities. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap physAvail slotsAvail

theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) :
    (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) :
    (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail freeStackNeed : Nat)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (hdealloc ptr req physAvail slotsAvail)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem regs_with_sp {rb : MachineRegs} {sp : BitVec 64} (hsp : rb.sp = sp) :
    rb = { rb with sp := sp } := by
  cases rb; subst hsp; rfl

theorem regs_with_sp_x20 {rb : MachineRegs} {sp x20 : BitVec 64}
    (hsp : rb.sp = sp) (hx20 : rb.x20 = x20) :
    rb = { rb with sp := sp, x20 := x20 } := by
  cases rb; subst hsp hx20; rfl

theorem regs_with_sp_x19_x20 {rb : MachineRegs} {sp x19 x20 : BitVec 64}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) (hx20 : rb.x20 = x20) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20 } := by
  cases rb; subst hsp hx19 hx20; rfl

/-- `x21..x28` and `d8..d15` preserved relative to `rb0` (for loops using `x19, x20, x29, sp`). -/
@[expose] def CsAboveX20 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX20.of_step {rb0 rb : MachineRegs} (h : CsAboveX20 rb0 rb) (rb' : MachineRegs)
    (h21 : rb'.x21 = rb.x21 := by rfl) (h22 : rb'.x22 = rb.x22 := by rfl)
    (h23 : rb'.x23 = rb.x23 := by rfl) (h24 : rb'.x24 = rb.x24 := by rfl)
    (h25 : rb'.x25 = rb.x25 := by rfl) (h26 : rb'.x26 = rb.x26 := by rfl)
    (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : rb'.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl)
    (hd9 : rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hd10 : rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hd11 : rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hd12 : rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hd13 : rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hd14 : rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hd15 : rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    CsAboveX20 rb0 rb' :=
  { x21_eq := h21.trans h.x21_eq, x22_eq := h22.trans h.x22_eq
    x23_eq := h23.trans h.x23_eq, x24_eq := h24.trans h.x24_eq
    x25_eq := h25.trans h.x25_eq, x26_eq := h26.trans h.x26_eq
    x27_eq := h27.trans h.x27_eq, x28_eq := h28.trans h.x28_eq
    d8_eq := hd8.trans h.d8_eq, d9_eq := hd9.trans h.d9_eq
    d10_eq := hd10.trans h.d10_eq, d11_eq := hd11.trans h.d11_eq
    d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX20.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX20 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX20 rb rb_call := by exact {}) :
    CsAboveX20 rb0 rb_ret :=
  (h.of_step rb_call hpre.x21_eq hpre.x22_eq hpre.x23_eq hpre.x24_eq hpre.x25_eq hpre.x26_eq
    hpre.x27_eq hpre.x28_eq hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq
    hpre.d14_eq hpre.d15_eq).of_step rb_ret
    hcs.x21_eq hcs.x22_eq hcs.x23_eq hcs.x24_eq hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX20.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX20 rb0 rb) (rbCur : MachineRegs)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX20 rb rb_call := by exact {})
    (h21 : rbCur.x21 = rb.x21 := by rfl) (h22 : rbCur.x22 = rb.x22 := by rfl)
    (h23 : rbCur.x23 = rb.x23 := by rfl) (h24 : rbCur.x24 = rb.x24 := by rfl)
    (h25 : rbCur.x25 = rb.x25 := by rfl) (h26 : rbCur.x26 = rb.x26 := by rfl)
    (h27 : rbCur.x27 = rb.x27 := by rfl) (h28 : rbCur.x28 = rb.x28 := by rfl)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX20 rb0 rbCur :=
  let hc := h.of_call hcs hpre
  h.of_step rbCur h21 h22 h23 h24 h25 h26 h27 h28
    ((congrArg (BitVec.truncate 64) hd8).trans (hc.d8_eq.trans h.d8_eq.symm))
    ((congrArg (BitVec.truncate 64) hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg (BitVec.truncate 64) hd10).trans (hc.d10_eq.trans h.d10_eq.symm))
    ((congrArg (BitVec.truncate 64) hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg (BitVec.truncate 64) hd12).trans (hc.d12_eq.trans h.d12_eq.symm))
    ((congrArg (BitVec.truncate 64) hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg (BitVec.truncate 64) hd14).trans (hc.d14_eq.trans h.d14_eq.symm))
    ((congrArg (BitVec.truncate 64) hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

theorem reachesAt_done {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {P Q : SepProp} (hpc : pc = pc') (h : P ⊢ Q) :
    ReachesAt onExit pc pc' P Q := by
  subst hpc; exact ReachesAt.conseq h Entails.rfl (ReachesAt.refl onExit pc Q)

theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ Frame)
    (hstep : ReachesAt onExit pc nextPc A Q)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.bind_at (ReachesAt.frame Frame hstep) hcont)

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ R)))
    hk

theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h1 : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    rw [List.append_assoc,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 16#64 from addr_add_nat_add p 8 8]
    rfl
  rw [h1]; exact (by simp : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24) ▸
    ptsTo_uninit_of_full p _

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2)) (bupd_frame_r _ R)))
    hk

theorem uninit_of_dir_shell (p : BitVec 64) (ctr : BitVec 32)
    {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ⊢
      |==> ptsToUninit p 56 := by
  have htail : (ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) =
      ptsTo (p + 0x30#64) .full (leBytes32 ctr ++ pad) := by
    rw [ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 ctr).length = 4#64 from rfl,
      show (p + 0x30#64) + 4#64 = p + 0x34#64 from addr_add_nat_add p 48 4]; rfl
  have hu48 : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24) = ptsToUninit p 48 :=
    (ptsToUninit_add (m := 24) (n := 24) (by decide)).symm
  have hu56 : (ptsToUninit p 48 ∗ ptsToUninit (p + 0x30#64) 8) = ptsToUninit p 56 :=
    (ptsToUninit_add (m := 48) (n := 8) (by decide)).symm
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ∗
      (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24))) ?_
  rw [htail, hu48]
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ ((by simp [hpad] : (leBytes32 ctr ++ pad).length = 8) ▸
      ptsTo_uninit_of_full (p + 0x30#64) _)) (bupd_frame_r _ _)) ?_
  apply bupd_mono; rw [← hu56]; sep_perm

theorem reaches_forget_dir_shell {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (ctr : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 56 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (uninit_of_dir_shell p ctr hpad)) (bupd_frame_r _ R)))
    hk

theorem uninit_of_optDir_none (p : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 48) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> ptsToUninit p 56 := by
  have heq : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail) := by
    rw [ptsTo_append (by simp [htail])]; rfl
  rw [heq]; exact (by simp [htail] : (leBytes64 vecNoneNicheWord ++ tail).length = 56) ▸
    ptsTo_uninit_of_full p _

theorem reaches_forget_optDir_none {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 48) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 56 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (uninit_of_optDir_none p htail)) (bupd_frame_r _ R)))
    hk

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem reaches_prep_buf_dealloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    {post : BitVec 64 → SepProp}
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_ptsTo ptr bs.length (Entails.trans hperm (by sep_perm)) rfl ?_
  refine reaches_merge_uninit ptr bs.length (cap - bs.length) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show bs.length + (cap - bs.length) = cap by omega]; exact hk

theorem lsl7_sub_lsl4 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) =
      BitVec.ofNat 64 (cap * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h7 : (BitVec.ofNat 64 cap <<< 7).toNat = cap * 128 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have h4 : (BitVec.ofNat 64 cap <<< 4).toNat = cap * 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h4, h7]; omega), h7, h4,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]
  exact ⟨fun heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega,
    fun h0 => by subst h0; rfl⟩

theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem ofNat64_eq_one_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 1#64) = true ↔ n = 1 := by
  simp only [beq_iff_eq]
  exact ⟨fun heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega,
    fun h1 => by subst h1; rfl⟩

theorem ofNat64_sub_one {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem ofNat64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem ofNat64_add {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have := hab; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem decide_ofNat64_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  by_cases h : a ≤ b <;>
    simp only [h, decide_true, decide_false, decide_eq_true_iff, decide_eq_false_iff_not,
      BitVec.le_def, BitVec.toNat_ofNat] <;> omega

theorem decide_ofNat64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  by_cases h : a < b <;>
    simp only [h, decide_true, decide_false, decide_eq_true_iff, decide_eq_false_iff_not,
      BitVec.lt_def, BitVec.toNat_ofNat] <;> omega

theorem madd_112_eq (bufPtr : BitVec 64) {k : Nat} (hk : k * 112 < 2 ^ 64) :
    bufPtr + BitVec.ofNat 64 k * BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) =
      bufPtr + BitVec.ofNat 64 (k * 112) := by
  have := hk; congr 1; apply BitVec.eq_of_toNat_eq
  have h112 : (BitVec.zeroExtend 64 (BitVec.truncate 32 112#64)).toNat = 112 := rfl
  rw [BitVec.toNat_mul, h112]; simp only [BitVec.toNat_ofNat]; omega

/-! ## 2. `drop_in_place<&mut [ChainEpoch]>` (`dropSliceChainEpochAtom`) -/

/-- `AbiSpec` for `core::ptr::drop_in_place<&mut [ChainEpoch]>(basePtr @ x0, len @ x1)`. -/
@[expose] def dropSliceChainEpochSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochSliceOwn block basePtr .full es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit basePtr (es.length * 112) ∗
    heap physAvail slotsAvail

theorem dropSliceChainEpochSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropSliceChainEpochSpec heap block basePtr es
      physAvail slotsAvail freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropSliceChainEpochSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropSliceChainEpochSpec heap block basePtr es
      physAvail slotsAvail freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

local macro "drop_ce_vec_stage" m:ident phys:ident slots:ident fsn:ident hdealloc:ident
    hspIn:ident hx20In:ident hcsIn:ident hcsCall:ident
    "(" hdrAddr:term ")" "(" bs:term ")" branchPc:num callPc:num
    extraDone:tactic "|" postCall:tactic : tactic =>
  `(tactic| (
    dsimp only [SpqrByteVecOwn]
    sym_open_inv as ⟨cap, bufPtr, _, hle, hcap63, hne, hbnd⟩
    conv in regsOwn _ => rw [regs_with_sp_x20 $hspIn $hx20In]
    sym_steps to $branchPc
    sym_branch hcbz
    · have hc : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
      subst hc; simp only [ite_true]
      refine reaches_forget_vecHdr24 $hdrAddr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      $extraDone
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact ($hcsIn).of_step rbCur
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
      simp only [hc_ne, ite_false, ite_true]
      refine reaches_prep_buf_dealloc bufPtr $bs cap hle (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to $callPc
      sym_call (dealloc_no_refund_ok $m bufPtr cap $phys $slots $fsn $hdealloc)
      $postCall
      refine reaches_forget_vecHdr24 $hdrAddr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      $extraDone
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact ($hcsIn).of_sym_call rbCur $hcsCall))

private theorem drop_ce_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropSliceChainEpochAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (e : ChainEpoch) (elemPtr spFrame : BitVec 64) (rem : Nat) (rb0 rb : MachineRegs)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hsp_rb : rb.sp = spFrame)
    (hx19 : rb.x19 = BitVec.ofNat 64 rem)
    (hx20 : rb.x20 = elemPtr + 0x38#64)
    (hcs0 : CsAboveX20 rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr dropSliceChainEpochAtom.id + 0x28#64)
      (pl.atomAddr dropSliceChainEpochAtom.id + 0x1c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
        ChainEpochOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spFrame ∧ rb1.x19 = BitVec.ofNat 64 rem ∧ rb1.x20 = elemPtr + 0x38#64 ∧
          CsAboveX20 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame freeStackNeed ∗
        ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) := by
  unfold ReachesAt
  have hven1 := hpl.ven_drop_slice_ce_dealloc1
  have hven2 := hpl.ven_drop_slice_ce_dealloc2
  have hven3 := hpl.ven_drop_slice_ce_dealloc3
  have hven4 := hpl.ven_drop_slice_ce_dealloc4
  sym_open_inv [ChainEpochOwn, ChainEpochDirOwn]
  have hs1 : ReachesAt onExit (pl.atomAddr dropSliceChainEpochAtom.id + 0x28#64)
      (pl.atomAddr dropSliceChainEpochAtom.id + 0x3c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
        SpqrByteVecOwn m.Block elemPtr .full e.send.next ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spFrame ∧ rb1.x19 = BitVec.ofNat 64 rem ∧ rb1.x20 = elemPtr + 0x38#64 ∧
          CsAboveX20 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame freeStackNeed ∗
        ptsToUninit elemPtr 24 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    drop_ce_vec_stage m physAvail slotsAvail freeStackNeed hdealloc hsp_rb hx20 hcs0 hcs
      (elemPtr) (e.send.next) 0x2c 0x38 skip | skip
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩
  have hs2 : ReachesAt onExit (pl.atomAddr dropSliceChainEpochAtom.id + 0x3c#64)
      (pl.atomAddr dropSliceChainEpochAtom.id + 0x50#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame freeStackNeed ∗
        SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full e.send.prev.data ∗
        m.Heap physAvail slotsAvail)
      (∃ₛ rb2 : MachineRegs,
        ⌜rb2.sp = spFrame ∧ rb2.x19 = BitVec.ofNat 64 rem ∧ rb2.x20 = elemPtr + 0x38#64 ∧
          CsAboveX20 rb0 rb2⌝ ∗
        regsOwn rb2 ∗ StackBelow spFrame freeStackNeed ∗
        ptsToUninit (elemPtr + 0x18#64) 24 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    drop_ce_vec_stage m physAvail slotsAvail freeStackNeed hdealloc hsp1 hx20_1 hcs1 hcs
      (elemPtr + 0x18#64) (e.send.prev.data) 0x40 0x4c skip | skip
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs2 ?_
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hcs2⟩
  refine reaches_forget_dir_shell elemPtr e.send.ctr ‹pad.length = 4›
    (by sep_frame; exact Entails.rfl) ?_
  have hs3 : ReachesAt onExit (pl.atomAddr dropSliceChainEpochAtom.id + 0x50#64)
      (pl.atomAddr dropSliceChainEpochAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame freeStackNeed ∗
        SpqrByteVecOwn m.Block (elemPtr + 0x38#64) .full e.recv.next ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb3 : MachineRegs,
        ⌜rb3.sp = spFrame ∧ rb3.x19 = BitVec.ofNat 64 rem ∧ rb3.x20 = elemPtr + 0x38#64 ∧
          CsAboveX20 rb0 rb3⌝ ∗
        regsOwn rb3 ∗ StackBelow spFrame freeStackNeed ∗
        ptsToUninit (elemPtr + 0x38#64) 24 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    drop_ce_vec_stage m physAvail slotsAvail freeStackNeed hdealloc hsp2 hx20_2 hcs2 hcs
      (elemPtr + 0x38#64) (e.recv.next) 0x54 0x60 skip | skip
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hcs3⟩
  drop_ce_vec_stage m physAvail slotsAvail freeStackNeed hdealloc hsp3 hx20_3 hcs3 hcs
    ((elemPtr + 0x38#64) + 0x18#64) (e.recv.prev.data) 0x68 0x74
    (refine reaches_forget_dir_shell (elemPtr + 0x38#64) e.recv.ctr ‹pad_1.length = 4›
       (by sep_frame; exact Entails.rfl) ?_;
     refine reaches_merge_uninit elemPtr 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_) |
    (sym_steps to 0x1c)

private theorem drop_ce_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropSliceChainEpochAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (e : ChainEpoch) (rest : List ChainEpoch) (elemPtr : BitVec 64) (rb : MachineRegs),
      (e :: rest).length < 2 ^ 63 →
      elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      rb.sp = spFrame →
      rb.x19 = BitVec.ofNat 64 (e :: rest).length →
      rb.x20 = elemPtr + 0x38#64 →
      CsAboveX20 rb0 rb →
      ReachesAt onExit
        (pl.atomAddr dropSliceChainEpochAtom.id + 0x28#64)
        (pl.atomAddr dropSliceChainEpochAtom.id + 0x7c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
          ChainEpochOwn m.Block elemPtr .full e ∗
          ChainEpochSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
          m.Heap physAvail slotsAvail)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ CsAboveX20 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame freeStackNeed ∗
          ptsToUninit elemPtr ((e :: rest).length * 112) ∗
          m.Heap physAvail slotsAvail)
  | e, rest, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hcs0 => by
    unfold ReachesAt
    have hone := drop_ce_one m physAvail slotsAvail freeStackNeed hpl hcode hdealloc
      e elemPtr spFrame (e :: rest).length rb0 rb hsp_al hsp_rb hx19 hx20 hcs0
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩
    conv in regsOwn _ => rw [regs_with_sp_x19_x20 hsp1 hx19_1 hx20_1]
    cases rest with
    | nil =>
      sym_steps to 0x7c
      simp only [ChainEpochSliceOwn, List.length_singleton, Nat.one_mul]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact hcs1.of_step rbCur
    | cons e2 rest2 =>
      sym_steps to 0x24
      sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq
        have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · dsimp only [ChainEpochSliceOwn]
        have hsub := ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega)
        sym_bind_regs rbNext
        have hnext20 : rbNext.x20 = (elemPtr + 0x70#64) + 0x38#64 := by
          change elemPtr + 168#64 = (elemPtr + 112#64) + 56#64; rw [BitVec.add_assoc]; rfl
        have hih := drop_ce_loop m physAvail slotsAvail freeStackNeed hpl hcode hdealloc
          spFrame rb0 hsp_al e2 rest2 (elemPtr + 0x70#64) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (n1 := 112) (n2 := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega))
          rfl (by simpa [List.length_cons] using hsub) hnext20 (hcs1.of_step rbNext)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp_rb', hcs'⟩
        refine reaches_merge_uninit elemPtr 112 ((e2 :: rest2).length * 112)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']

/-- Verified `AbiCallOk` contract for `drop_in_place<&mut [ChainEpoch]>`. -/
theorem drop_slice_chain_epoch_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochSpec m.Heap m.Block basePtr es physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropSliceChainEpochAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropSliceChainEpochSpec]
  sym_open_inv as ⟨hx0, hx1, hlen, hbnd⟩; subst hx0
  have hrb0 : rb0 = { rb0 with x1 := BitVec.ofNat 64 es.length } := by cases rb0; subst hx1; rfl
  cases es with
  | nil =>
    simp only [ChainEpochSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero] at hrb0 ⊢
    conv in regsOwn _ => rw [hrb0]
    sym_steps; sym_ret
  | cons e rest =>
    dsimp only [ChainEpochSliceOwn]; conv in regsOwn _ => rw [hrb0]
    sym_branch hcbz
    · exfalso; simp only [List.length_cons] at hlen hcbz
      have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
    · sym_stack_alloc 32; sym_steps to 0x28
      have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]
        change (rb0.sp.toNat - 32) % 16 = 0; omega
      sym_bind_regs rbEntry
      have hloop := drop_ce_loop m physAvail slotsAvail freeStackNeed hpl hcode hdealloc
        (rb0.sp - 32#64) rb0 hsp_al e rest rb0.x0 rbEntry hlen hbnd rfl rfl rfl {}
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
      sym_open_inv as ⟨rb', hsp_rb', hcs'⟩; unfold CsAboveX20 at hcs'
      conv in regsOwn _ => rw [regs_with_sp hsp_rb']
      sym_steps to 0x84; sym_stack_free; sym_ret

end LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
