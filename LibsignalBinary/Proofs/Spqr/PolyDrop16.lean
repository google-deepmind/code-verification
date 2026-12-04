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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 16-Way Slice & `PolyEncoder` Drop Glues (`LibsignalBinary.Proofs.Spqr.PolyDrop16`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for the 16-way polynomial/point/sorted-set slice
drop glues and `PolyEncoder` drop glue:
1. `core::ptr::drop_in_place::<[Poly; 16]>` (`dropGluePoly16Atom`),
2. `core::ptr::drop_in_place::<[SortedSet<Pt>; 16]>` (`dropGlueSortedSet16Atom`),
3. `core::ptr::drop_in_place::<PolyEncoder>` (`dropGluePolyEncoderAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDrop16

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj
  sepExists_sepConj_left
  ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (SortedSetPt PolyEncoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlDeallocNoRefundSpec
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes ptListLeBytes
  PolySliceOwn PointSliceOwn PolyEncoderOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGluePolyEncoderAtom dropGlueSortedSet16Atom
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement SpqrDropCodeCtx dealloc_noRefund_of_mallocng
  FlatVecSliceOwn polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn
  sortedSetSliceOwn_eq_flatVecSliceOwn
  DropSliceReady dropSliceReady_zero flatVecSliceOwn_to_dropSliceReady_gen
  merge_slot_uninit join_slot_bupd bupd_rest unpack_dropSlotReady5 pair_u32_pad4_to_uninit8
  cap_ofNat64_eq_zero_iff callee_saved_regs_eq lsl1_cap_toNat lsl2_cap_toNat
)

attribute [local simp] unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

/-- Parametric AAPCS64 contract for 16-element `FlatVecSliceOwn` drop glues (`elemSize ∈ {2, 4}`). -/
@[expose] def dropGlueFlat16UnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
    FlatVecSliceOwn Block elemSize 2 basePtr bss ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit basePtr 384 ∗
    Heap physAvail slotsAvail

theorem dropGlueFlat16UnifiedSpec_frameX16
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueFlat16UnifiedSpec Heap Block elemSize basePtr bss physAvail slotsAvail deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueFlat16UnifiedSpec_frameX30
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueFlat16UnifiedSpec Heap Block elemSize basePtr bss physAvail slotsAvail deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp] dropGlueFlat16UnifiedSpec_frameX16 dropGlueFlat16UnifiedSpec_frameX30

/-- AAPCS64 contract for 16-element `FlatVecSliceOwn` drop glues (`elemSize ∈ {2, 4}`). -/
@[expose] def dropGlueFlat16Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
    FlatVecSliceOwn m.Block elemSize 2 basePtr bss ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit basePtr 384 ∗
    m.Heap physAvail slotsAvail

theorem dropGlueFlat16Spec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueFlat16Spec m elemSize basePtr bss physAvail slotsAvail deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueFlat16Spec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (elemSize : Nat) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueFlat16Spec m elemSize basePtr bss physAvail slotsAvail deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem fold_stackSlots4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R0 S1 S2 S3 S4 U D H : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (C ∗ R0 ∗ (S3 ∗ S1 ∗ S2 ∗ S4) ∗ U ∗ D ∗ H) post) :
    Reaches onExit pc (C ∗ R0 ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ U ∗ D ∗ H) post :=
  Reaches.mono_pre (by sep_perm) h

set_option hygiene false in
local macro "prove_cs" : tactic =>
  `(tactic| (
    repeat (cases ‹CalleeSavedPreserved _ _›)
    constructor <;> first | rfl | (try dsimp only [rb_frame] at *; simp only [*])))

-- Linearly-joined step macro for slots `k = 1 .. 14` (avoids 2^16 branch blowup).
set_option hygiene false in
local macro "join_drop_slot16" atomIdent:ident "," offLit:num "," nextOffLit:num "," remLit:num ","
    nextPcLit:num "," venOff:num "," elemSz:num "," lslLem:ident "," hvenFn:ident : tactic =>
  `(tactic| (
    suffices hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr ($atomIdent).id + BitVec.ofNat 64 $nextPcLit)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗
            ptsToUninit basePtr $nextOffLit ∗
            DropSliceReady Block $elemSz (basePtr + BitVec.ofNat 64 $nextOffLit) $remLit ∗
            Heap physAvail slotsAvail)
          postGoal by
      intro rb_cur hcs_cur
      rw [← callee_saved_regs_eq hcs_cur]
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
      have hnext_addr :
          (basePtr + BitVec.ofNat 64 $offLit) + 24#64 = basePtr + BitVec.ofNat 64 $nextOffLit := by
        rw [BitVec.add_assoc]; rfl
      rw [hnext_addr]
      sym_steps
      sym_branch hcbz
      · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hcap0
        simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hnext ?_
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $offLit) 0#64 bufPtr lenWord
          $offLit $nextOffLit rfl (by decide) (by omega)]
        sep_frame
      · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hcap0, ↓reduceIte]
        have _hven : pl.veneerAt ($atomIdent).id $venOff = none := $hvenFn $venOff (by decide)
        dsimp only [stackSlots]
        sym_steps
        have _hlsl : _ = cap * $elemSz := $lslLem hreq63
        have hdealloc := hdealloc_ok bufPtr (cap * $elemSz) physAvail slotsAvail
        sym_call hdealloc
        refine join_slot_bupd (by prove_cs) hnext ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $offLit)
          (BitVec.ofNat 64 cap) bufPtr lenWord $offLit $nextOffLit rfl (by decide) (by omega)]
        sep_frame
    ))

set_option maxHeartbeats 300000 in
private theorem drop_poly16_tail8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (rb : MachineRegs) (basePtr : BitVec 64)
    (physAvail slotsAvail deallocSN : Nat)
    (hbnd384 : basePtr.toNat + 384 ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 32 ≤ rb.sp.toNat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    ∀ rb_next : MachineRegs,
      CalleeSavedPreserved { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 } rb_next →
      Reaches onExit (pl.atomAddr dropGluePoly16Atom.id + BitVec.ofNat 64 0xd0)
        (ctx ∗ regsOwn rb_next ∗
          (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
            ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
            StackBelow (rb.sp - 32#64) deallocSN) ∗
          ptsToUninit basePtr 192 ∗
          DropSliceReady Block 2 (basePtr + BitVec.ofNat 64 192) 8 ∗
          Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
          (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)) := by
  have hven_fn := hpl.ven_poly16
  have hsp_frame : (rb.sp - 32#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 32) % 16 = 0; omega
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
    StackBelow (rb.sp - 32#64) deallocSN
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
  change ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
    Reaches onExit _ (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 192 ∗
      DropSliceReady Block 2 (basePtr + BitVec.ofNat 64 192) 8 ∗ Heap physAvail slotsAvail) postGoal
  join_drop_slot16 dropGluePoly16Atom, 192, 216, 7, 0xe8, 0xe4, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 216, 240, 6, 0x100, 0xfc, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 240, 264, 5, 0x118, 0x114, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 264, 288, 4, 0x130, 0x12c, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 288, 312, 3, 0x148, 0x144, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 312, 336, 2, 0x160, 0x15c, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 336, 360, 1, 0x178, 0x174, 2, lsl1_cap_toNat, hven_fn
  intro rb15 hcs15
  rw [← callee_saved_regs_eq hcs15]
  refine unpack_dropSlotReady5 fun cap15 bufPtr15 lenWord15 _h24 hcap15 _hreq15 hne15 => ?_
  rw [dropSliceReady_zero, emp_sepConj]
  dsimp only [stackSlots]
  have hsp_restore : rb.sp - 32#64 + 32#64 = rb.sp := BitVec.sub_add_cancel rb.sp 32#64
  sym_steps
  sym_branch hcbz15
  · have hc15 : cap15 = 0 := (cap_ofNat64_eq_zero_iff hcap15).mp hcbz15
    subst hc15
    simp only [↓reduceIte, emp_sepConj]
    sym_steps
    refine bupd_rest
      (stackSlots ∗ ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
      (by
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + 360#64) 0#64 bufPtr15 lenWord15 360 384 rfl rfl (by omega)]
        sep_frame) ?_
    dsimp only [stackSlots, postGoal]
    sym_stack_free
    sym_ret
  · have hc15 : cap15 ≠ 0 := by rintro rfl; simp at hcbz15
    simp only [hc15, ↓reduceIte]
    have _hven15 : pl.veneerAt dropGluePoly16Atom.id 0x194 = none := hven_fn 0x194 (by decide)
    sym_steps to 0x194
    refine bupd_rest
      (stackSlots ∗
        ptsToUninit bufPtr15 (cap15 * 2) ∗ Block bufPtr15 (cap15 * 2) ∗
        ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
      (by
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + 360#64) (BitVec.ofNat 64 cap15) bufPtr15 lenWord15
          360 384 rfl rfl (by omega)]
        sep_frame) ?_
    dsimp only [stackSlots, postGoal]
    sym_stack_free
    have hdealloc15 := hdealloc_ok bufPtr15 (cap15 * 2) physAvail slotsAvail
    sym_call hdealloc15
    sep_frame

set_option maxHeartbeats 300000 in
/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[Poly; 16]>`
(`dropGluePoly16Atom`), covering both `PolySliceOwn` and `PointSliceOwn`. -/
theorem drop_glue_poly16_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueFlat16UnifiedSpec Heap Block 2 basePtr bss physAvail slotsAvail deallocSN) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueFlat16UnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hbnd384, hlen16⟩ => ?_
  subst hx0
  set basePtr := rb.x0
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
  refine bupd_rest
    (StackBelow rb.sp (32 + deallocSN) ∗
      ptsToUninit basePtr 0 ∗ DropSliceReady Block 2 basePtr 16 ∗ Heap physAvail slotsAvail)
    (by
      rw [ptsToUninit_zero basePtr, ← hlen16]
      sep_rw [flatVecSliceOwn_to_dropSliceReady_gen Block basePtr bss]
      sep_frame) ?_
  sym_stack_alloc 32
  sym_steps to 0x0c
  rw [Nat.add_sub_cancel_left]
  have hven_fn := hpl.ven_poly16
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
    StackBelow (rb.sp - 32#64) deallocSN
  refine fold_stackSlots4 ?_
  change Reaches onExit _ (ctx ∗ regsOwn _ ∗ stackSlots ∗ ptsToUninit basePtr 0 ∗
    DropSliceReady Block 2 basePtr 16 ∗ Heap physAvail slotsAvail) postGoal
  suffices hslot1 : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit (pl.atomAddr dropGluePoly16Atom.id + BitVec.ofNat 64 0x28)
        (ctx ∗ regsOwn rb_next ∗ stackSlots ∗
          ptsToUninit basePtr 24 ∗
          DropSliceReady Block 2 (basePtr + BitVec.ofNat 64 24) 15 ∗
          Heap physAvail slotsAvail)
        postGoal by
    refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
    sym_steps
    sym_branch hcbz
    · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
      subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      refine join_slot_bupd (by constructor <;> rfl) hslot1 ?_
      sep_rw [merge_slot_uninit basePtr basePtr 0#64 bufPtr lenWord 0 24 (by simp) rfl (by omega)]
      sep_frame
    · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hcap0, ↓reduceIte]
      have _hven : pl.veneerAt dropGluePoly16Atom.id 0x24 = none := hven_fn 0x24 (by decide)
      dsimp only [stackSlots]
      sym_steps
      have _hlsl : _ = cap * 2 := lsl1_cap_toNat hreq63
      have hdealloc := hdealloc_ok bufPtr (cap * 2) physAvail slotsAvail
      sym_call hdealloc
      refine join_slot_bupd (by prove_cs) hslot1 ?_
      dsimp only [stackSlots]
      sep_rw [merge_slot_uninit basePtr basePtr (BitVec.ofNat 64 cap) bufPtr lenWord
        0 24 (by simp) rfl (by omega)]
      sep_frame
  join_drop_slot16 dropGluePoly16Atom, 24, 48, 14, 0x40, 0x3c, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 48, 72, 13, 0x58, 0x54, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 72, 96, 12, 0x70, 0x6c, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 96, 120, 11, 0x88, 0x84, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 120, 144, 10, 0xa0, 0x9c, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 144, 168, 9, 0xb8, 0xb4, 2, lsl1_cap_toNat, hven_fn
  join_drop_slot16 dropGluePoly16Atom, 168, 192, 8, 0xd0, 0xcc, 2, lsl1_cap_toNat, hven_fn
  exact drop_poly16_tail8 Heap Block rb basePtr physAvail slotsAvail deallocSN hbnd384 hsp hsp_bound
    hpl hcode hdealloc_ok

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[Poly; 16]>` (`dropGluePoly16Atom`),
covering both `PolySliceOwn` and `PointSliceOwn`. -/
theorem drop_glue_poly16_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueFlat16Spec m 2 basePtr bss physAvail slotsAvail deallocSN) :=
  drop_glue_poly16_unified_atom_ok m.Heap m.Block basePtr bss physAvail slotsAvail deallocSN
    hpl hcode (dealloc_noRefund_of_mallocng m hdealloc_ok)

set_option maxHeartbeats 300000 in
private theorem drop_sorted16_tail8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (rb : MachineRegs) (basePtr : BitVec 64)
    (physAvail slotsAvail deallocSN : Nat)
    (hbnd384 : basePtr.toNat + 384 ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 32 ≤ rb.sp.toNat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    ∀ rb_next : MachineRegs,
      CalleeSavedPreserved { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 } rb_next →
      Reaches onExit (pl.atomAddr dropGlueSortedSet16Atom.id + BitVec.ofNat 64 0xd0)
        (ctx ∗ regsOwn rb_next ∗
          (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
            ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
            StackBelow (rb.sp - 32#64) deallocSN) ∗
          ptsToUninit basePtr 192 ∗
          DropSliceReady Block 4 (basePtr + BitVec.ofNat 64 192) 8 ∗
          Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
          (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)) := by
  have hven_fn := hpl.ven_sorted16
  have hsp_frame : (rb.sp - 32#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 32) % 16 = 0; omega
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
    StackBelow (rb.sp - 32#64) deallocSN
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
  change ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
    Reaches onExit _ (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 192 ∗
      DropSliceReady Block 4 (basePtr + BitVec.ofNat 64 192) 8 ∗ Heap physAvail slotsAvail) postGoal
  join_drop_slot16 dropGlueSortedSet16Atom, 192, 216, 7, 0xe8, 0xe4, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 216, 240, 6, 0x100, 0xfc, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 240, 264, 5, 0x118, 0x114, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 264, 288, 4, 0x130, 0x12c, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 288, 312, 3, 0x148, 0x144, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 312, 336, 2, 0x160, 0x15c, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 336, 360, 1, 0x178, 0x174, 4, lsl2_cap_toNat, hven_fn
  intro rb15 hcs15
  rw [← callee_saved_regs_eq hcs15]
  refine unpack_dropSlotReady5 fun cap15 bufPtr15 lenWord15 _h24 hcap15 _hreq15 hne15 => ?_
  rw [dropSliceReady_zero, emp_sepConj]
  dsimp only [stackSlots]
  have hsp_restore : rb.sp - 32#64 + 32#64 = rb.sp := BitVec.sub_add_cancel rb.sp 32#64
  sym_steps
  sym_branch hcbz15
  · have hc15 : cap15 = 0 := (cap_ofNat64_eq_zero_iff hcap15).mp hcbz15
    subst hc15
    simp only [↓reduceIte, emp_sepConj]
    sym_steps
    refine bupd_rest
      (stackSlots ∗ ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
      (by
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + 360#64) 0#64 bufPtr15 lenWord15 360 384 rfl rfl (by omega)]
        sep_frame) ?_
    dsimp only [stackSlots, postGoal]
    sym_stack_free
    sym_ret
  · have hc15 : cap15 ≠ 0 := by rintro rfl; simp at hcbz15
    simp only [hc15, ↓reduceIte]
    have _hven15 : pl.veneerAt dropGlueSortedSet16Atom.id 0x194 = none := hven_fn 0x194 (by decide)
    sym_steps to 0x194
    refine bupd_rest
      (stackSlots ∗
        ptsToUninit bufPtr15 (cap15 * 4) ∗ Block bufPtr15 (cap15 * 4) ∗
        ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
      (by
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + 360#64) (BitVec.ofNat 64 cap15) bufPtr15 lenWord15
          360 384 rfl rfl (by omega)]
        sep_frame) ?_
    dsimp only [stackSlots, postGoal]
    sym_stack_free
    have hdealloc15 := hdealloc_ok bufPtr15 (cap15 * 4) physAvail slotsAvail
    sym_call hdealloc15
    sep_frame

set_option maxHeartbeats 300000 in
/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[SortedSet<Pt>; 16]>`
(`dropGlueSortedSet16Atom`). -/
theorem drop_glue_sorted_set16_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64)
    (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      { stackNeed := 32 + deallocSN
        pre := fun rb =>
          ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
          SortedSetSliceOwn Block basePtr .full sets ∗
          Heap physAvail slotsAvail
        post := fun _ _ =>
          ptsToUninit basePtr 384 ∗
          Heap physAvail slotsAvail } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn]
  refine reaches_pure_4th fun ⟨hx0, hbnd384, hlen16⟩ => ?_
  subst hx0
  set basePtr := rb.x0
  set bss := sets.map fun s => ptListLeBytes s.vec
  have hbss16 : bss.length = 16 := by simp [bss, hlen16]
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail)
  refine bupd_rest
    (StackBelow rb.sp (32 + deallocSN) ∗
      ptsToUninit basePtr 0 ∗ DropSliceReady Block 4 basePtr 16 ∗ Heap physAvail slotsAvail)
    (by
      rw [ptsToUninit_zero basePtr, ← hbss16]
      sep_rw [flatVecSliceOwn_to_dropSliceReady_gen Block basePtr bss]
      sep_frame) ?_
  sym_stack_alloc 32
  sym_steps to 0x0c
  rw [Nat.add_sub_cancel_left]
  have hven_fn := hpl.ven_sorted16
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
    StackBelow (rb.sp - 32#64) deallocSN
  refine fold_stackSlots4 ?_
  change Reaches onExit _ (ctx ∗ regsOwn _ ∗ stackSlots ∗ ptsToUninit basePtr 0 ∗
    DropSliceReady Block 4 basePtr 16 ∗ Heap physAvail slotsAvail) postGoal
  suffices hslot1 : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit (pl.atomAddr dropGlueSortedSet16Atom.id + BitVec.ofNat 64 0x28)
        (ctx ∗ regsOwn rb_next ∗ stackSlots ∗
          ptsToUninit basePtr 24 ∗
          DropSliceReady Block 4 (basePtr + BitVec.ofNat 64 24) 15 ∗
          Heap physAvail slotsAvail)
        postGoal by
    refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
    sym_steps
    sym_branch hcbz
    · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
      subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      refine join_slot_bupd (by constructor <;> rfl) hslot1 ?_
      sep_rw [merge_slot_uninit basePtr basePtr 0#64 bufPtr lenWord 0 24 (by simp) rfl (by omega)]
      sep_frame
    · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hcap0, ↓reduceIte]
      have _hven : pl.veneerAt dropGlueSortedSet16Atom.id 0x24 = none := hven_fn 0x24 (by decide)
      dsimp only [stackSlots]
      sym_steps
      have _hlsl : _ = cap * 4 := lsl2_cap_toNat hreq63
      have hdealloc := hdealloc_ok bufPtr (cap * 4) physAvail slotsAvail
      sym_call hdealloc
      refine join_slot_bupd (by prove_cs) hslot1 ?_
      dsimp only [stackSlots]
      sep_rw [merge_slot_uninit basePtr basePtr (BitVec.ofNat 64 cap) bufPtr lenWord
        0 24 (by simp) rfl (by omega)]
      sep_frame
  join_drop_slot16 dropGlueSortedSet16Atom, 24, 48, 14, 0x40, 0x3c, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 48, 72, 13, 0x58, 0x54, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 72, 96, 12, 0x70, 0x6c, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 96, 120, 11, 0x88, 0x84, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 120, 144, 10, 0xa0, 0x9c, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 144, 168, 9, 0xb8, 0xb4, 4, lsl2_cap_toNat, hven_fn
  join_drop_slot16 dropGlueSortedSet16Atom, 168, 192, 8, 0xd0, 0xcc, 4, lsl2_cap_toNat, hven_fn
  exact drop_sorted16_tail8 Heap Block rb basePtr physAvail slotsAvail deallocSN hbnd384 hsp hsp_bound
    hpl hcode hdealloc_ok

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<[SortedSet<Pt>; 16]>`
(`dropGlueSortedSet16Atom`). -/
theorem drop_glue_sorted_set16_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      { stackNeed := 32 + deallocSN
        pre := fun rb =>
          ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
          SortedSetSliceOwn m.Block basePtr .full sets ∗
          m.Heap physAvail slotsAvail
        post := fun _ _ =>
          ptsToUninit basePtr 384 ∗
          m.Heap physAvail slotsAvail } :=
  drop_glue_sorted_set16_unified_atom_ok m.Heap m.Block basePtr sets physAvail slotsAvail deallocSN
    hpl hcode (dealloc_noRefund_of_mallocng m hdealloc_ok)

/-- Parametric AAPCS64 contract for `core::ptr::drop_in_place::<PolyEncoder>`
(`dropGluePolyEncoderAtom`). -/
@[expose] def dropGluePolyEncoderUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = encPtr⌝ ∗
    PolyEncoderOwn Block encPtr .full enc ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit encPtr 0x190 ∗
    Heap physAvail slotsAvail

/-- AAPCS64 contract for `core::ptr::drop_in_place::<PolyEncoder>` (`dropGluePolyEncoderAtom`). -/
@[expose] def dropGluePolyEncoderSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = encPtr⌝ ∗
    PolyEncoderOwn m.Block encPtr .full enc ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit encPtr 0x190 ∗
    m.Heap physAvail slotsAvail

theorem dropGluePolyEncoderSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat) :
    (dropGluePolyEncoderSpec m encPtr enc physAvail slotsAvail deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGluePolyEncoderSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat) :
    (dropGluePolyEncoderSpec m encPtr enc physAvail slotsAvail deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<PolyEncoder>`
(`dropGluePolyEncoderAtom`). -/
theorem drop_glue_poly_encoder_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hctx : ctx ⊢ SpqrDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGluePolyEncoderUnifiedSpec Heap Block encPtr enc physAvail slotsAvail deallocSN) := by
  have hcode_enc : ctx ⊢ CodeAtomLoaded dropGluePolyEncoderAtom pl :=
    Entails.trans hctx (by unfold SpqrDropCodeCtx; sep_cancel)
  have hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrDropCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [dropGluePolyEncoderUnifiedSpec]
  refine reaches_pure_4th fun hx0 => ?_
  subst hx0
  set encPtr := rb.x0
  have hex_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
        (PolyEncoderOwn Block encPtr .full enc ∗ Heap physAvail slotsAvail)) =
      (PolyEncoderOwn Block encPtr .full enc ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail)) := by
    sep_perm
  rw [hex_front]
  unfold PolyEncoderOwn
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad0 => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad1 => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hbnd400, hpad0, hpad1⟩ => ?_
  have _hven_enc := hpl.ven_poly_enc
  have _hmid_bnd : (encPtr + 8#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hhi_bnd : (encPtr + 0x188#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x188#64 : BitVec 64).toNat = 392 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h18c : encPtr + 0x18c#64 = (encPtr + 0x188#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
  suffices hcommon : ∀ (disc : BitVec 32) (bss : List (List (BitVec 8))),
      bss.length = 16 →
      Reaches onExit (pl.atomAddr dropGluePolyEncoderAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail ∗
          ptsTo (encPtr + 4#64) .full pad0 ∗
          ptsToU32 (encPtr + 0x188#64) .full enc.idx ∗
          ptsTo (encPtr + 0x18c#64) .full pad1 ∗
          ptsToU32 encPtr .full disc ∗
          FlatVecSliceOwn Block 2 2 (encPtr + 8#64) bss)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
          (ptsToUninit encPtr 0x190 ∗ Heap physAvail slotsAvail)) by
    cases enc.s with
    | points pts =>
      dsimp only
      rw [pointSliceOwn_eq_flatVecSliceOwn]
      have hp16 :
          ((ptsTo (encPtr + 4#64) .full pad0 ∗
            ptsToU32 (encPtr + 0x188#64) .full enc.idx ∗
            ptsTo (encPtr + 0x18c#64) .full pad1 ∗
            (⌜pts.length = 16⌝ ∗ ptsToU32 encPtr .full 0#32 ∗
              FlatVecSliceOwn Block 2 2 (encPtr + 8#64) (pts.map fun p => gf16ListLeBytes p.value))) ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail)) =
          (⌜pts.length = 16⌝ ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail ∗
              ptsTo (encPtr + 4#64) .full pad0 ∗
              ptsToU32 (encPtr + 0x188#64) .full enc.idx ∗
              ptsTo (encPtr + 0x18c#64) .full pad1 ∗
              ptsToU32 encPtr .full 0#32 ∗
              FlatVecSliceOwn Block 2 2 (encPtr + 8#64) (pts.map fun p => gf16ListLeBytes p.value))) := by
        sep_perm
      rw [hp16]
      exact Reaches.pure_left fun hl => hcommon 0#32 _ (by simp [hl])
    | polys polys =>
      dsimp only
      rw [polySliceOwn_eq_flatVecSliceOwn]
      have hp16 :
          ((ptsTo (encPtr + 4#64) .full pad0 ∗
            ptsToU32 (encPtr + 0x188#64) .full enc.idx ∗
            ptsTo (encPtr + 0x18c#64) .full pad1 ∗
            (⌜polys.length = 16⌝ ∗ ptsToU32 encPtr .full 1#32 ∗
              FlatVecSliceOwn Block 2 2 (encPtr + 8#64) (polys.map fun p => gf16ListLeBytes p.coefficients))) ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail)) =
          (⌜polys.length = 16⌝ ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail ∗
              ptsTo (encPtr + 4#64) .full pad0 ∗
              ptsToU32 (encPtr + 0x188#64) .full enc.idx ∗
              ptsTo (encPtr + 0x18c#64) .full pad1 ∗
              ptsToU32 encPtr .full 1#32 ∗
              FlatVecSliceOwn Block 2 2 (encPtr + 8#64) (polys.map fun p => gf16ListLeBytes p.coefficients))) := by
        sep_perm
      rw [hp16]
      exact Reaches.pure_left fun hl => hcommon 1#32 _ (by simp [hl])
  intro disc bss hbss16
  refine bupd_rest
    (StackBelow rb.sp (32 + deallocSN) ∗ Heap physAvail slotsAvail ∗
      ptsToUninit encPtr 8 ∗ ptsToUninit (encPtr + 0x188#64) 8 ∗
      FlatVecSliceOwn Block 2 2 (encPtr + 8#64) bss)
    (by
      have hlo := pair_u32_pad4_to_uninit8 encPtr disc pad0 hpad0 (by omega)
      have hhi := pair_u32_pad4_to_uninit8 (encPtr + 0x188#64) enc.idx pad1 hpad1 hhi_bnd
      rw [← h18c] at hhi
      sep_rw [hlo, hhi]
      sep_frame) ?_
  sym_step
  have hp16_ok := drop_glue_poly16_unified_atom_ok Heap Block (encPtr + 8#64) bss physAvail slotsAvail deallocSN
    hpl hcode_p16 hdealloc_ok
  sym_call hp16_ok
  have hmerge :
      (ptsToUninit encPtr 8 ∗
        (ptsToUninit (encPtr + 8#64) 384 ∗ ptsToUninit (encPtr + 0x188#64) 8)) =
      ptsToUninit encPtr 0x190 := by
    have ha392 : encPtr + 0x188#64 = (encPtr + 8#64) + BitVec.ofNat 64 384 := by
      rw [BitVec.add_assoc]; rfl
    have ha8 : encPtr + 8#64 = encPtr + BitVec.ofNat 64 8 := rfl
    rw [ha392, ← ptsToUninit_add (by decide : 384 + 8 ≤ 2 ^ 64),
      ha8, ← ptsToUninit_add (by decide : 8 + (384 + 8) ≤ 2 ^ 64)]
  rw [← hmerge]
  sep_frame

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<PolyEncoder>`
(`dropGluePolyEncoderAtom`). -/
theorem drop_glue_poly_encoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (encPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hctx : ctx ⊢ SpqrDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGluePolyEncoderSpec m encPtr enc physAvail slotsAvail deallocSN) :=
  drop_glue_poly_encoder_unified_atom_ok m.Heap m.Block encPtr enc physAvail slotsAvail deallocSN
    hpl hctx (dealloc_noRefund_of_mallocng m hdealloc_ok)

end LibsignalBinary.Proofs.Spqr.PolyDrop16
