/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.FrameAuto
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropSliceChainEpochDecomp

/-!
# SPQR v1.6.0 `ChainEpoch` Slice Drop Glue (`LibsignalBinary.Proofs.Spqr.KeyHistoryDrop`)

Proves the `0-sorry` `AbiCallOk` contract `drop_slice_chain_epoch_atom_ok` for
`core::ptr::drop_in_place<&mut [spqr::chain::ChainEpoch]>` and shared drop combinators in
`LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_mono_left
  bupd_mono bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn ChainEpochSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  dropSliceChainEpochAtom SpqrChainPlacement SpqrChainCodeCtx add_ofNat_bound addr_add_nat_add
)

public section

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

#derive_abi_frames freeBlockNoRefundSpec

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

end -- end `public section`

section DropSliceV5

open ProofLib.V4 (Val BlockId wpBlockTerm)
open ProofLib.Core.V5 (MidProg progArch wpProgCall)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr wpProgOps_call_ext_gpr0_bupd
)
open GeneratedLean.VDec.SpqrV5DropSliceChainEpochDecomp (
  spqrDropSliceChainEpoch_ccTable spqrDropSliceChainEpoch_hints
  spqrDropSliceChainEpoch_l2 spqrDropSliceChainEpoch_lowerSoundWith
)

private theorem uninit_of_vec_buf (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
  exact Entails.rfl

private theorem bupd_uninit_of_dir (p : BitVec 64) (ctr : BitVec 32)
    {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24) ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ⊢
      |==> ptsToUninit p 56 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24)) ∗
      (ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad)) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_sep_pair Entails.rfl Entails.rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  rw [← AtomSep.bupd_trans (ptsToUninit p 56)]
  exact bupd_mono (Entails.trans (by sep_perm) (uninit_of_dir_shell p ctr hpad))

private theorem bupd_merge_uninit (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ((|==> ptsToUninit addr m) ∗ (|==> ptsToUninit (addr + BitVec.ofNat 64 m) n)) ⊢
      |==> ptsToUninit addr (m + n) := by
  refine Entails.trans (AtomSep.bupd_sep_pair Entails.rfl Entails.rfl) (bupd_mono ?_)
  rw [← ptsToUninit_add h]; exact Entails.rfl

private theorem bupd_uninit_of_epoch (p : BitVec 64) (ctr1 ctr2 : BitVec 32)
    {pad1 pad2 : List (BitVec 8)} (hp1 : pad1.length = 4) (hp2 : pad2.length = 4) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24) ∗
      ptsToU32 (p + 0x30#64) .full ctr1 ∗ ptsTo (p + 0x34#64) .full pad1 ∗
      (|==> ptsToUninit (p + 0x38#64) 24) ∗ (|==> ptsToUninit ((p + 0x38#64) + 0x18#64) 24) ∗
      ptsToU32 ((p + 0x38#64) + 0x30#64) .full ctr2 ∗
      ptsTo ((p + 0x38#64) + 0x34#64) .full pad2) ⊢
      |==> ptsToUninit p 112 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24) ∗
          ptsToU32 (p + 0x30#64) .full ctr1 ∗ ptsTo (p + 0x34#64) .full pad1) ∗
        ((|==> ptsToUninit (p + 0x38#64) 24) ∗ (|==> ptsToUninit ((p + 0x38#64) + 0x18#64) 24) ∗
          ptsToU32 ((p + 0x38#64) + 0x30#64) .full ctr2 ∗
          ptsTo ((p + 0x38#64) + 0x34#64) .full pad2)) ?_
  refine Entails.trans (AtomSep.sepConj_mono (bupd_uninit_of_dir p ctr1 hp1)
    (bupd_uninit_of_dir (p + 0x38#64) ctr2 hp2)) ?_
  exact bupd_merge_uninit p 56 56 (by decide)

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗
    block rb.x0 rb.x1.toNat ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

private theorem dealloc_any_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m.Heap m.Block physAvail slotsAvail freeStackNeed) := by
  intro rb0 stackCap hsp0 hcap
  refine Reaches.mono_pre ?_
    (dealloc_no_refund_ok m rb0.x0 rb0.x1.toNat physAvail slotsAvail freeStackNeed hdealloc
      rb0 stackCap hsp0 hcap)
  dsimp only [freeAnyNoRefundSpec, freeBlockNoRefundSpec]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜rb0.x0 ≠ 0#64⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
      ptsToUninit rb0.x0 rb0.x1.toNat ∗ m.Block rb0.x0 rb0.x1.toNat ∗
      m.Heap physAvail slotsAvail)) ?_
  apply AtomSep.pure_sepConj_elim_left; intro hne
  exact Entails.trans
    (AtomSep.pure_sepConj_intro_left (φ := rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64) ⟨rfl, hne⟩ Entails.rfl)
    (by sep_perm)

private theorem atomVeneers_drop_slice_ce {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrChainPlacement pl) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropSliceChainEpochAtom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  rcases List.mem_cons.mp hr with rfl | hr; · exact hpl.ven_drop_slice_ce_dealloc1
  rcases List.mem_cons.mp hr with rfl | hr; · exact hpl.ven_drop_slice_ce_dealloc2
  rcases List.mem_cons.mp hr with rfl | hr; · exact hpl.ven_drop_slice_ce_dealloc3
  rcases List.mem_cons.mp hr with rfl | hr; · exact hpl.ven_drop_slice_ce_dealloc4
  exact False.elim (List.not_mem_nil hr)

private def dropSliceDeallocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [ptr, reqBv, _] =>
    ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr reqBv.toNat ∗ m.Block ptr reqBv.toNat ∗ m.Heap physAvail slotsAvail
  | _ => ⌜False⌝

private def dropSliceExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty
    (fun s => if s == 0 then pl.symAddr rustDeallocSym else pl.atomAddr dropSliceChainEpochAtom.id)
    spqrDropSliceChainEpoch_ccTable).withCall 0 1
    (mkV4GprSpec 1 3 0 (dropSliceDeallocPre m physAvail slotsAvail)
      (fun _ _ => m.Heap physAvail slotsAvail))

private def dropSliceProg : MidProg :=
  MidProg.add MidProg.empty 1
    { fn := spqrDropSliceChainEpoch_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrDropSliceChainEpoch_hints.frameSize
        spqrDropSliceChainEpoch_hints.chunks }

private abbrev dropSliceWpBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (cfg : Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (progArch arm64V4Arch .erased dropSliceProg (dropSliceExt m physAvail slotsAvail) cfg
      (fun o _ => onExit o))
    .erased (dropSliceExt m physAvail slotsAvail) cfg spqrDropSliceChainEpoch_l2 ab post post
    (fun o _ => onExit o) blkId args

private theorem dropSlice_vec_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (cfg : Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post : List Val → SepProp) (blkCap blkCall blkNext : BlockId)
    (capOff? : Option (BitVec 64)) (ptrOff hdrAddr ptr56 remBv : BitVec 64)
    (bs : List (BitVec 8)) (R : SepProp)
    (hCapAddr : ptr56 + capOff?.getD 0#64 = hdrAddr)
    (hPtrAddr : ptr56 + ptrOff = hdrAddr + 8#64)
    (hBlkCap : spqrDropSliceChainEpoch_l2.blocks[blkCap]? = some (match capOff? with
      | some off =>
        { params := [.int .w64, .int .w64]
          ops := [.pure (.const .w64 off) [], .pure (.bin .add .w64) [1, 0], .load .w64 0,
            .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
          term := .condBr 0 blkNext [6, 5] blkCall [2, 6, 5] }
      | none =>
        { params := [.int .w64, .int .w64]
          ops := [.load .w64 0, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
          term := .condBr 0 blkNext [4, 3] blkCall [2, 4, 3] }))
    (hBlkCall : spqrDropSliceChainEpoch_l2.blocks[blkCall]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 ptrOff) [], .pure (.bin .add .w64) [1, 0], .load .w64 0,
          .pure (.const .w32 1#32) [], .pure (.const .w64 1#64) [], .call 0 1 [2, 7, 0]]
        term := .br blkNext [6, 5] })
    (hCont : ((|==> ptsToUninit hdrAddr 24) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceWpBlk m physAvail slotsAvail cfg ab post blkNext
        [.int .w64 remBv, .int .w64 ptr56]) :
    (SpqrByteVecOwn m.Block hdrAddr .full bs ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceWpBlk m physAvail slotsAvail cfg ab post blkCap
        [.int .w64 remBv, .int .w64 ptr56] := by
  dsimp only [SpqrByteVecOwn]
  rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro bufPtr
  rw [AtomSep.sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨_, hle, hcap63, hne, _⟩
  simp only [↓reduceIte]
  have hStepCap :
      ((ptsToU64 hdrAddr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrAddr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else
          ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          m.Block bufPtr cap)) ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
      (if (BitVec.ofNat 64 cap == 0#64) = true then
        dropSliceWpBlk m physAvail slotsAvail cfg ab post blkNext [.int .w64 remBv, .int .w64 ptr56]
      else
        dropSliceWpBlk m physAvail slotsAvail cfg ab post blkCall
          [.int .w64 (BitVec.ofNat 64 cap), .int .w64 remBv, .int .w64 ptr56]) := by
    have hFinish : ((ptsToU64 hdrAddr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrAddr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
        (m.Heap physAvail slotsAvail ∗ R)) ⊢
        dropSliceWpBlk m physAvail slotsAvail cfg ab post blkNext
          [.int .w64 remBv, .int .w64 ptr56] :=
      Entails.trans (sepConj_mono_left _ (uninit_of_vecHdr24 hdrAddr _ _ _)) hCont
    by_cases hc : cap = 0
    · subst hc; simp only [ite_true]; prog_branch
      exact Entails.trans (by sep_perm) hFinish
    · simp only [hc, ite_false]
      have hneq0 : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h0; exact hc ((ofNat64_eq_zero_iff (by omega)).mp h0)
      prog_branch
      refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
        (A := progArch arm64V4Arch .erased dropSliceProg (dropSliceExt m physAvail slotsAvail) cfg
          (fun o _ => onExit o)) hBlkCall ?_
      prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64])
        (F := (ptsToU64 hdrAddr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrAddr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ R)
        rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
      · dsimp only [dropSliceDeallocPre]
        rw [show (BitVec.ofNat 64 cap).toNat = cap by simp only [BitVec.toNat_ofNat]; omega]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
            (m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail ∗
              ((ptsToU64 hdrAddr .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 (hdrAddr + 8#64) .full bufPtr ∗
                ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ R))) ?_
        refine Entails.trans (sepConj_mono_left _ (uninit_of_vec_buf bufPtr bs cap hle (by omega))) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        exact Entails.trans (AtomSep.pure_sepConj_intro_left hne Entails.rfl) (by sep_perm)
      · prog_steps 1; exact Entails.trans (by sep_perm) hFinish
  cases capOff? with
  | some off =>
    simp only [Option.getD_some] at hCapAddr; dsimp only at hBlkCap
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := progArch arm64V4Arch .erased dropSliceProg (dropSliceExt m physAvail slotsAvail) cfg
        (fun o _ => onExit o)) hBlkCap ?_
    prog_steps_block; exact hStepCap
  | none =>
    simp only [Option.getD_none, BitVec.add_zero] at hCapAddr; dsimp only at hBlkCap; subst hCapAddr
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := progArch arm64V4Arch .erased dropSliceProg (dropSliceExt m physAvail slotsAvail) cfg
        (fun o _ => onExit o)) hBlkCap ?_
    prog_steps_block; exact hStepCap

private theorem dropSlice_loop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (cfg : Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post : List Val → SepProp) :
    ∀ (e : ChainEpoch) (rest : List ChainEpoch) (elemPtr : BitVec 64) (R : SepProp),
      (e :: rest).length < 2 ^ 63 →
      elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      (((|==> ptsToUninit elemPtr ((e :: rest).length * 112)) ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢ post []) →
      (ChainEpochOwn m.Block elemPtr .full e ∗
        ChainEpochSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceWpBlk m physAvail slotsAvail cfg ab post 3
        [.int .w64 (BitVec.ofNat 64 (e :: rest).length), .int .w64 (elemPtr + 0x38#64)]
  | e, rest, elemPtr, R, hlen, hbnd, hPost => by
    dsimp only [ChainEpochOwn, ChainEpochDirOwn]
    rw [AtomSep.sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; intro _
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
    apply AtomSep.sepExists_elim; intro pad
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨_, hpad⟩
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc,
      AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right]
    apply AtomSep.sepExists_elim; intro pad2
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(elemPtr + 0x38#64).toNat + 56 ≤ 2 ^ 64 ∧ pad2.length = 4⌝ ∗
        (SpqrByteVecOwn m.Block elemPtr .full e.send.next ∗
         SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full e.send.prev.data ∗
         ptsToU32 (elemPtr + 0x30#64) .full e.send.ctr ∗ ptsTo (elemPtr + 0x34#64) .full pad ∗
         SpqrByteVecOwn m.Block (elemPtr + 0x38#64) .full e.recv.next ∗
         SpqrByteVecOwn m.Block ((elemPtr + 0x38#64) + 0x18#64) .full e.recv.prev.data ∗
         ptsToU32 ((elemPtr + 0x38#64) + 0x30#64) .full e.recv.ctr ∗
         ptsTo ((elemPtr + 0x38#64) + 0x34#64) .full pad2 ∗
         ChainEpochSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
         m.Heap physAvail slotsAvail ∗ R)) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨_, hpad2⟩
    refine Entails.trans (by sep_perm)
      (dropSlice_vec_stage m physAvail slotsAvail cfg ab post 3 4 5
        (some 0xffffffffffffffc8#64) 0xffffffffffffffd0#64
        elemPtr (elemPtr + 0x38#64) (BitVec.ofNat 64 (e :: rest).length) e.send.next _
        (by rw [BitVec.add_assoc]; exact BitVec.add_zero elemPtr)
        (by rw [BitVec.add_assoc]; rfl) rfl rfl ?_)
    refine Entails.trans (by sep_perm)
      (dropSlice_vec_stage m physAvail slotsAvail cfg ab post 5 6 7
        (some 0xffffffffffffffe0#64) 0xffffffffffffffe8#64
        (elemPtr + 0x18#64) (elemPtr + 0x38#64) (BitVec.ofNat 64 (e :: rest).length) e.send.prev.data _
        (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) rfl rfl ?_)
    refine Entails.trans (by sep_perm)
      (dropSlice_vec_stage m physAvail slotsAvail cfg ab post 7 8 9
        none 8#64 (elemPtr + 0x38#64) (elemPtr + 0x38#64) (BitVec.ofNat 64 (e :: rest).length)
        e.recv.next _ (BitVec.add_zero _) rfl rfl rfl ?_)
    refine Entails.trans (by sep_perm)
      (dropSlice_vec_stage m physAvail slotsAvail cfg ab post 9 10 2
        (some 0x18#64) 0x20#64
        ((elemPtr + 0x38#64) + 0x18#64) (elemPtr + 0x38#64) (BitVec.ofNat 64 (e :: rest).length)
        e.recv.prev.data _ rfl (by rw [BitVec.add_assoc (elemPtr + 0x38#64)]; rfl) rfl rfl ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((|==> ptsToUninit elemPtr 24) ∗ (|==> ptsToUninit (elemPtr + 0x18#64) 24) ∗
          ptsToU32 (elemPtr + 0x30#64) .full e.send.ctr ∗ ptsTo (elemPtr + 0x34#64) .full pad ∗
          (|==> ptsToUninit (elemPtr + 0x38#64) 24) ∗
          (|==> ptsToUninit ((elemPtr + 0x38#64) + 0x18#64) 24) ∗
          ptsToU32 ((elemPtr + 0x38#64) + 0x30#64) .full e.recv.ctr ∗
          ptsTo ((elemPtr + 0x38#64) + 0x34#64) .full pad2) ∗
        (ChainEpochSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
          m.Heap physAvail slotsAvail ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_uninit_of_epoch elemPtr e.send.ctr e.recv.ctr hpad hpad2)) ?_
    wp_erased_enter_l2; prog_steps_block
    cases rest with
    | nil =>
      simp only [ChainEpochSliceOwn, List.length_singleton, Nat.one_mul] at hPost ⊢
      prog_branch; wp_erased_enter_l2; prog_steps_block
      exact Entails.trans (by sep_perm) hPost
    | cons e2 rest2 =>
      have hne1 : (BitVec.ofNat 64 (e :: e2 :: rest2).length == 1#64) = false := by
        rw [Bool.eq_false_iff]; intro h1
        have := (ofNat64_eq_one_iff (by omega)).mp h1; simp only [List.length_cons] at this; omega
      prog_branch
      dsimp only [ChainEpochSliceOwn]
      rw [show BitVec.ofNat 64 (e :: e2 :: rest2).length - 1#64 = BitVec.ofNat 64 (e2 :: rest2).length by
            simpa [List.length_cons] using ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega),
          show elemPtr + 168#64 = (elemPtr + 0x70#64) + 0x38#64 by rw [BitVec.add_assoc]; rfl]
      refine Entails.trans (by sep_perm)
        (dropSlice_loop_wp m physAvail slotsAvail cfg ab post e2 rest2 (elemPtr + 0x70#64)
          ((|==> ptsToUninit elemPtr 112) ∗ R)
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (n1 := 112) (n2 := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega)) ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((|==> ptsToUninit elemPtr 112) ∗
          (|==> ptsToUninit (elemPtr + 0x70#64) ((e2 :: rest2).length * 112))) ∗
          (m.Heap physAvail slotsAvail ∗ R)) ?_
      refine Entails.trans (sepConj_mono_left _
        (bupd_merge_uninit elemPtr 112 ((e2 :: rest2).length * 112)
          (by simp only [List.length_cons] at hbnd ⊢; omega))) ?_
      rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by
        simp only [List.length_cons]; omega]
      exact hPost

/-- Verified `AbiCallOk` contract for `drop_in_place<&mut [ChainEpoch]>`. -/
public theorem drop_slice_chain_epoch_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  let stackOf : ProofLib.V4.SymId → Nat := fun s => if s == 0 then freeStackNeed else 32 + freeStackNeed
  have hExt : Arm64ExtSound onExit ctx (dropSliceExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 3) (nRets := 0)
      (arm64ExtSound_empty _ _ _) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [dropSliceDeallocPre, freeAnyNoRefundSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail freeStackNeed hdealloc)
      (by decide) (by decide)
  have hLinked : Arm64ProgLinked onExit ctx dropSliceProg (dropSliceExt m physAvail slotsAvail) stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx _ _ _ hCalls
    refine spqrDropSliceChainEpoch_lowerSoundWith onExit pl ctx envCtx freeStackNeed
      (fun _ => freeStackNeed) hcode (atomVeneers_drop_slice_ce hpl) (fun _ _ => Nat.le_refl _) ?_
    intro desc calleeCc sig spec hmem hCcLookup hSig hCall
    simp only [spqrDropSliceChainEpoch_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    refine ⟨rfl, ?_⟩
    rw [show pl.resolveTarget (AtomSep.ObjLink.TargetRef.sym rustDeallocSym false) 0 =
        (dropSliceExt m physAvail slotsAvail).symAddr 0 from BitVec.add_zero _]
    exact hCalls 0 1 calleeCc sig spec hCcLookup hSig hCall
  apply AtomSep.AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 2) (nRets := 0) (sym := 1) (ccId := 0) (tp := 0#64)
    (abiSpec := { dropSliceChainEpochSpec m.Heap m.Block basePtr es physAvail slotsAvail freeStackNeed with
      post := fun _ _ => |==> (ptsToUninit basePtr (es.length * 112) ∗ m.Heap physAvail slotsAvail) })
    hLinked rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [p, lenBv] =>
        ⌜p = basePtr ∧ lenBv = BitVec.ofNat 64 es.length ∧
          es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
        ChainEpochSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (postFn := fun _ _ => |==> (ptsToUninit basePtr (es.length * 112) ∗ m.Heap physAvail slotsAvail))
    (fun rb => by dsimp only [dropSliceChainEpochSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl) ?_ (by decide) (by decide)
  intro xs hxs
  rcases xs with _ | ⟨p, _ | ⟨lenBv, _ | _⟩⟩ <;> simp at hxs
  dsimp only []
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜p = basePtr ∧ lenBv = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ChainEpochSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail)) ?_
  apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, rfl, hlen, hbnd⟩
  prog_inline; intro ab _; dsimp only [List.map]
  wp_erased_enter_l2; prog_steps_block
  cases es with
  | nil =>
    simp only [ChainEpochSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero]
    prog_branch; wp_erased_enter_l2; prog_steps_block
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    exact Entails.trans (AtomSep.bupd_intro _) (bupd_mono (by sep_cancel))
  | cons e rest =>
    dsimp only [ChainEpochSliceOwn]
    prog_branch; wp_erased_enter_l2; prog_pure_n 4; prog_steps 1
    refine Entails.trans (by sep_perm)
      (dropSlice_loop_wp m physAvail slotsAvail _ ab _ e rest p ctx hlen hbnd ?_)
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    refine Entails.trans (by sep_perm :
      _ ⊢ (|==> ptsToUninit p ((e :: rest).length * 112)) ∗
        (m.Heap physAvail slotsAvail ∗ ctx)) ?_
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_cancel))

end DropSliceV5

end LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
