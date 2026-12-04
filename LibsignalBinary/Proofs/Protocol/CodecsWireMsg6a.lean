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
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `Vec::into_boxed_slice` Budget & Shrink Contract (`Protocol.CodecsWireMsg6a`)

Defines `RdlReallocShrinkOk` (with `rdlReallocShrinkOk_of_allocGrow` bridge), `freeBlockNoRefundSpec`,
and proves `vec_into_boxed_slice_budget_atom_ok` (`AllocGrow.vecIntoBoxedSliceAtom`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_zero bupd_intro bupd_frame_r
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.RustStd (rustDeallocSym rustReallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecIntoBoxedSliceAtom BoxSliceRetOwn rdlReallocShrinkSpec
)

/-! ## 1. `RdlReallocShrinkOk`, Dealloc Helpers, & `vecIntoBoxedSliceBudgetSpec` -/

@[expose] def vecIntoBoxedPhysCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else reallocPhysCost bs.length

@[expose] def vecIntoBoxedSlotsCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else reallocSlotsCost bs.length

@[expose] def rdlReallocShrinkBudgetSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = 1#64 ∧
      rb.x3 = BitVec.ofNat 64 bs.length ∧ oldPtr ≠ 0#64 ∧
      0 < bs.length ∧ bs.length < oldCap ∧ bs.length ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost bs.length ≤ physAvail ∧ reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ pa sa : Nat,
      ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + bs.length ≤ 2 ^ 64 ∧
        physAvail - reallocPhysCost bs.length ≤ pa ∧
        slotsAvail - reallocSlotsCost bs.length ≤ sa⌝ ∗
      ptsTo rb'.x0 .full bs ∗ block rb'.x0 bs.length ∗ heap pa sa

@[simp] theorem rdlReallocShrinkBudgetSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oc pa sa sn : Nat) :
    (rdlReallocShrinkBudgetSpec heap block oldPtr bs oc pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlReallocShrinkBudgetSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oc pa sa sn : Nat) :
    (rdlReallocShrinkBudgetSpec heap block oldPtr bs oc pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- External shrink hypothesis for `___rust_realloc` (`0 < bs.length < oldCap`). -/
@[expose] def RdlReallocShrinkOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap physAvail slotsAvail : Nat),
    0 < bs.length → bs.length < oldCap → bs.length ≤ MAX_MALLOC_REQ →
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocShrinkBudgetSpec m.Heap m.Block oldPtr bs oldCap physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed))

/-- Zero-cost `AllocGrow.rdlReallocShrinkSpec` immediately satisfies `RdlReallocShrinkOk`. -/
theorem rdlReallocShrinkOk_of_allocGrow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (h0 : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap pa sa : Nat),
      0 < bs.length → bs.length < oldCap →
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocShrinkSpec m.Heap m.Block oldPtr bs oldCap pa sa
          (Nat.max 64 m.reallocStackNeed))) :
    RdlReallocShrinkOk ctx m := by
  intro oldPtr bs oldCap pa sa hpos hlt _
  refine AbiCallOk.conseq
    (spec := rdlReallocShrinkSpec m.Heap m.Block oldPtr bs oldCap pa sa
      (Nat.max 64 m.reallocStackNeed))
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (h0 oldPtr bs oldCap pa sa hpos hlt)
  · dsimp only [rdlReallocShrinkSpec, rdlReallocShrinkBudgetSpec]
    refine pure_sepConj_elim_left fun ⟨h0a, h1a, h2a, h3a, hnz, hpos', hlt', _, _, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0a, h1a, h2a, h3a, hnz, hpos', hlt'⟩ Entails.rfl
  · dsimp only [rdlReallocShrinkSpec, rdlReallocShrinkBudgetSpec]
    refine pure_sepConj_elim_left fun ⟨hnz, hbnd⟩ => ?_
    let G : Nat → Nat → SepProp := fun pa' sa' =>
      ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + bs.length ≤ 2 ^ 64 ∧
        pa - reallocPhysCost bs.length ≤ pa' ∧ sa - reallocSlotsCost bs.length ≤ sa'⌝ ∗
      ptsTo rb'.x0 .full bs ∗ m.Block rb'.x0 bs.length ∗ m.Heap pa' sa'
    exact Entails.trans
      (pure_sepConj_intro_left ⟨hnz, hbnd, Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl)
      (Entails.trans (sepExists_intro (G pa) sa) (sepExists_intro (fun pa' => sepExists (G pa')) pa))

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

/-- Budget-aware `Vec<u8>::into_boxed_slice` specification (`vecIntoBoxedSliceAtom`). -/
@[expose] def vecIntoBoxedSliceBudgetSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + subStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ bs.length ≤ MAX_MALLOC_REQ ∧
      vecIntoBoxedPhysCost bs ≤ physAvail ∧ vecIntoBoxedSlotsCost bs ≤ slotsAvail⌝ ∗
    RustVecU8Own block selfPtr .full bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - vecIntoBoxedPhysCost bs ≤ pa ∧
        slotsAvail - vecIntoBoxedSlotsCost bs ≤ sa⌝ ∗
      ptsToUninit selfPtr 24 ∗ BoxSliceRetOwn block rb'.x0 rb'.x1 bs ∗ heap pa sa

@[simp] theorem vecIntoBoxedSliceBudgetSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8))
    (pa sa sn : Nat) :
    (vecIntoBoxedSliceBudgetSpec heap block selfPtr bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem vecIntoBoxedSliceBudgetSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (bs : List (BitVec 8))
    (pa sa sn : Nat) :
    (vecIntoBoxedSliceBudgetSpec heap block selfPtr bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide

private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have hl8a : (leBytes64 w0).length = 8 := by simp [leBytes64]
  have hl8b : (leBytes64 w1).length = 8 := by simp [leBytes64]
  have hl8c : (leBytes64 w2).length = 8 := by simp [leBytes64]
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    have h := (ptsTo_append (addr := p + 8#64) (dq := .full)
      (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by rw [hl8b, hl8c]; decide)).symm
    rw [hl8b] at h; simpa [ptsToU64, BitVec.add_assoc] using h
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    have h := (ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2)
      (by rw [hl8a, List.length_append, hl8b, hl8c]; decide)).symm
    rw [hl8a] at h; exact h
  rw [h16, h24]
  have hlen24 : (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 := by
    rw [List.length_append, List.length_append, hl8a, hl8b, hl8c]
  simpa [hlen24] using ptsTo_uninit_of_full p (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left Frame (uninit_of_vecHdr24 p w0 w1 w2))
      (bupd_frame_r _ Frame)) hk)

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right]
  exact Reaches.exists_left hk

private theorem close_bupd_exists2 {P : SepProp} {Φ : Nat → Nat → SepProp}
    (pa sa : Nat) (h : P ⊢ Φ pa sa) :
    P ⊢ |==> sepExists fun p => sepExists fun s => Φ p s :=
  Entails.trans h (Entails.trans
    (Entails.trans (sepExists_intro (Φ pa) sa) (sepExists_intro (fun p => sepExists (Φ p)) pa))
    (bupd_intro _))

attribute [local simp]
  rdlReallocShrinkBudgetSpec_frameX16 rdlReallocShrinkBudgetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-- `Vec<u8>::into_boxed_slice` (`vecIntoBoxedSliceAtom`) satisfies `vecIntoBoxedSliceBudgetSpec`. -/
theorem vec_into_boxed_slice_budget_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m) :
    AbiCallOk onExit (pl.atomAddr vecIntoBoxedSliceAtom.id) ctx
      (vecIntoBoxedSliceBudgetSpec m.Heap m.Block selfPtr bs physAvail slotsAvail
        (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed))) := by
  have hcode : ctx ⊢ CodeAtomLoaded vecIntoBoxedSliceAtom pl :=
    Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven2c := hpl.no_veneers vecIntoBoxedSliceAtom.id 0x2c
  have hven58 := hpl.no_veneers vecIntoBoxedSliceAtom.id 0x58
  have hlt63 := max_malloc_req_lt_pow63
  apply AbiCallOk.of_exact_stack; intro rb hsp
  conv => arg 3; dsimp only [vecIntoBoxedSliceBudgetSpec, RustVecU8Own]; simp only [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hx0, hbsMax, hpaIn, hsaIn⟩ => ?_
  refine reaches_pull_exists_4 fun cap => reaches_pull_exists_4 fun bufPtr => ?_
  simp only [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hself24, hbs_le_cap, hcap63, hbuf_nz, hbuf_bnd⟩ => ?_
  subst hx0
  have hbs63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hbsMax hlt63
  have hcap_tn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 32; sym_steps; sym_branch hls
  · have hcap_le : cap ≤ bs.length := by
      have h := BitVec.le_def.mp (of_decide_eq_true hls); rwa [hcap_tn, hbs_tn] at h
    have hcap_eq : cap = bs.length := Nat.le_antisymm hcap_le hbs_le_cap
    subst hcap_eq; sym_steps
    refine reaches_forget_vecHdr24 rb.x0 (BitVec.ofNat 64 bs.length) bufPtr
      (BitVec.ofNat 64 bs.length) (by sep_frame; exact Entails.rfl) ?_
    sym_stack_free; dsimp only [vecIntoBoxedSliceBudgetSpec, BoxSliceRetOwn]
    by_cases hz : bs.length = 0
    · simp only [hz, ↓reduceIte]; sym_ret
      refine close_bupd_exists2 physAvail slotsAvail ?_
      have hp1 : physAvail - vecIntoBoxedPhysCost bs ≤ physAvail := Nat.sub_le _ _
      have hp2 : slotsAvail - vecIntoBoxedSlotsCost bs ≤ slotsAvail := Nat.sub_le _ _
      have hp3 : True ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 0 ≤ 2 ^ 64 ∧ True :=
        ⟨trivial, hbuf_nz, by omega, trivial⟩
      sep_frame
    · simp only [hz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sym_ret
      refine close_bupd_exists2 physAvail slotsAvail ?_
      have hp1 : physAvail - vecIntoBoxedPhysCost bs ≤ physAvail := Nat.sub_le _ _
      have hp2 : slotsAvail - vecIntoBoxedSlotsCost bs ≤ slotsAvail := Nat.sub_le _ _
      have hp3 : bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ True :=
        ⟨hbs63, hbuf_nz, hbuf_bnd, trivial⟩
      sep_frame
  · have hlt_cap : bs.length < cap := by
      by_contra hge
      have hle_bv : BitVec.ofNat 64 cap ≤ BitVec.ofNat 64 bs.length := by
        rw [BitVec.le_def, hcap_tn, hbs_tn]; omega
      rw [decide_eq_true hle_bv] at hls; cases hls
    have hcap_nz : cap ≠ 0 := by omega
    simp only [hcap_nz, ↓reduceIte]; sym_steps
    refine reaches_forget_vecHdr24 rb.x0 (BitVec.ofNat 64 cap) bufPtr
      (BitVec.ofNat 64 bs.length) (by sep_frame; exact Entails.rfl) ?_
    sym_branch hcbz
    · have hbs0 : bs.length = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz); rwa [hbs_tn] at ht
      have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs0
      subst hbs_nil
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]
      have hfree_sn : m.freeStackNeed ≤ Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) :=
        Nat.le_max_left _ _
      have hpure_free : bufPtr = bufPtr ∧ bufPtr ≠ 0#64 := ⟨rfl, hbuf_nz⟩
      sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap physAvail slotsAvail hpl hrt hm)
      sym_steps; sym_stack_free
      dsimp only [vecIntoBoxedSliceBudgetSpec, BoxSliceRetOwn]
      simp only [List.length_nil, ↓reduceIte]; sym_ret
      refine close_bupd_exists2 physAvail slotsAvail ?_
      have hp1 : physAvail - vecIntoBoxedPhysCost [] ≤ physAvail := Nat.sub_le _ _
      have hp2 : slotsAvail - vecIntoBoxedSlotsCost [] ≤ slotsAvail := Nat.sub_le _ _
      have hp3 : True ∧ BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) ≠ 0#64 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat + 0 ≤ 2 ^ 64 ∧ True :=
        ⟨trivial, by decide, by decide, trivial⟩
      sep_frame
    · have hbs_pos : 0 < bs.length := by
        by_contra h0; have hz : bs.length = 0 := by omega
        rw [hz] at hcbz; simp at hcbz
      have hbs_ne0 : bs.length ≠ 0 := Nat.ne_of_gt hbs_pos
      have hpa_sh : reallocPhysCost bs.length ≤ physAvail := by simpa [vecIntoBoxedPhysCost, hbs_ne0] using hpaIn
      have hsa_sh : reallocSlotsCost bs.length ≤ slotsAvail := by simpa [vecIntoBoxedSlotsCost, hbs_ne0] using hsaIn
      have hsh_sn : Nat.max 64 m.reallocStackNeed ≤
          Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) := Nat.le_max_right _ _
      sym_steps
      have hpure_sh : bufPtr = bufPtr ∧ BitVec.ofNat 64 cap = BitVec.ofNat 64 cap ∧
          (1#64 : BitVec 64) = 1#64 ∧ BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length ∧
          bufPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < cap ∧ bs.length ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost bs.length ≤ physAvail ∧ reallocSlotsCost bs.length ≤ slotsAvail :=
        ⟨rfl, rfl, rfl, rfl, hbuf_nz, hbs_pos, hlt_cap, hbsMax, hpa_sh, hsa_sh⟩
      sym_call (hshrink bufPtr bs cap physAvail slotsAvail hbs_pos hlt_cap hbsMax)
      refine reaches_pull_exists_4 fun pa' => reaches_pull_exists_4 fun sa' => ?_
      simp only [sepConj_assoc]
      refine reaches_pull_pure_4 fun ⟨hret_nz, hret_bnd, hpa_out, hsa_out⟩ => ?_
      sym_branch hoom
      · exact absurd (beq_iff_eq.mp hoom) hret_nz
      · sym_steps; sym_stack_free
        dsimp only [vecIntoBoxedSliceBudgetSpec, BoxSliceRetOwn]
        sym_ret
        refine close_bupd_exists2 pa' sa' ?_
        simp only [vecIntoBoxedPhysCost, vecIntoBoxedSlotsCost, hbs_ne0, ↓reduceIte]
        have hp3 := And.intro hbs63 (And.intro hret_nz (And.intro hret_bnd trivial))
        sep_frame

theorem vec_into_boxed_slice_budget_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr vecIntoBoxedSliceAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (vecIntoBoxedSliceBudgetSpec m.Heap m.Block selfPtr bs physAvail slotsAvail
        (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed))) := by
  rw [hsym]; exact vec_into_boxed_slice_budget_atom_ok m selfPtr bs physAvail slotsAvail hpl hctx hrt hm hshrink

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
