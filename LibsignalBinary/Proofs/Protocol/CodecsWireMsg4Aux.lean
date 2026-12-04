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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# `SignalMessage::verify_mac_with_addresses` Tail & Epilogue Helpers (`Protocol.CodecsWireMsg4Aux`)

Shared stack reclamation, `+0x34c` epilogue, `+0x33c` dealloc tail, and `+0x174` constant-time
serialized-address comparison helpers for `Protocol.CodecsWireMsg4` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg4Aux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU8 ptsToU64
  ptsToUninit ptsTo_append sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore subtleBlackBoxHpkeSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word
  RustBoxSliceOwn OptBoxSliceOwn ResultNeg2AnyErrOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame ptsTo_demote_eq
  reachesAt_reg Simd8Eq simd_ch csp_of_keep)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  verifyMacAtom verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed
  list_beq_symm pack_result_bool ct_eq_loop_from_19c_ok)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

class HasRegsOwn (S : SepProp) (r : outParam MachineRegs) : Prop where
instance (r : MachineRegs) : HasRegsOwn (regsOwn r) r := ⟨⟩
instance (priority := 100) {A B : SepProp} {r : MachineRegs} [HasRegsOwn A r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩
instance (priority := 50) {A B : SepProp} {r : MachineRegs} [HasRegsOwn B r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩

theorem with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Q : SepProp} {r : MachineRegs} [HasRegsOwn Q r] {post : BitVec 64 → SepProp}
    (hk : let _ := r; Reaches onExit pc Q post) :
    Reaches onExit pc Q post := hk

private def freeNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

@[local simp] private theorem freeNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeNoRefundSpec heap block ptr req pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] private theorem freeNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeNoRefundSpec heap block ptr req pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem demote_u64_tail (p w : BitVec 64) (tail : List (BitVec 8)) (n : Nat)
    (htail : tail.length + 8 = n) (hn : n ≤ 2 ^ 64 := by decide) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p n := by
  unfold ptsToU64
  have hm : (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]; omega), Carbon.Pure.leBytes64_length]
  rw [hm]; exact ptsTo_demote_eq p _ (by simp [Carbon.Pure.leBytes64_length]; omega)

theorem pack_boxSlice (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : bs.length < 2 ^ 63)
    (h3 : bufPtr ≠ 0#64) (h4 : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo hdrPtr dq (leBytes64 bufPtr) ∗
      ptsTo (hdrPtr + 8#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then block bufPtr bs.length else emp) ⊢
    RustBoxSliceOwn block hdrPtr dq bs := by
  dsimp only [RustBoxSliceOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl

theorem pack_optBoxSlice_none (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (dq : Dfrac) (tail : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : tail.length = 8) :
    (ptsTo hdrPtr dq (leBytes64 0#64) ∗ ptsTo (hdrPtr + 8#64) dq tail) ⊢
    OptBoxSliceOwn block hdrPtr dq none := by
  dsimp only [OptBoxSliceOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl

theorem demote_u64_3 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hm16 : (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full (leBytes64 w2)) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length]
    rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]
  have hm24 : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length]
  rw [hm16, hm24]; exact ptsTo_demote_eq p _ (by simp [Carbon.Pure.leBytes64_length])

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
theorem verify_mac_epilogue_from_34c_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ok : Bool) (pa sa physAvail slotsAvail : Nat)
    (tail39 : List (BitVec 8)) (restPost : SepProp) (rb r34c : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (h288 : 288 ≤ rb.sp.toNat)
    (hsret48 : rb.x8.toNat + 48 ≤ 2 ^ 64) (htail39 : tail39.length = 39)
    (hpa : physAvail - verifyMacPhysNeed ≤ pa) (hsa : slotsAvail - verifyMacSlotsNeed ≤ sa)
    (h34c_sp : r34c.sp = rb.sp - 288#64) (hsimd34c : Simd8Eq r34c rb) :
    let sp := rb.sp - 288#64
    let cap := verifyMacStackNeed m - 288
    Reaches onExit (pl.atomAddr verifyMacAtom.id + 0x34c#64)
      (ctx ∗ regsOwn r34c ∗ StackBelow sp cap ∗
        ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 16 ∗ ptsToU64 (sp + 24#64) .full rb.x8 ∗
        ptsTo (sp + 32#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗ ptsToUninit (sp + 48#64) 32 ∗
        ptsToUninit (sp + 80#64) 24 ∗ ptsToUninit (sp + 104#64) 24 ∗ ptsToUninit (sp + 128#64) 64 ∗
        ptsTo (sp + 192#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp + 208#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (sp + 224#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp + 240#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp + 256#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp + 272#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU64 rb.x8 .full resultOkNeg2Word ∗
        ptsTo (rb.x8 + 8#64) .full [if ok then 1#8 else 0#8] ∗ ptsTo (rb.x8 + 9#64) .full tail39 ∗
        restPost ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (verifyMacStackNeed m) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - verifyMacPhysNeed ≤ pa' ∧ slotsAvail - verifyMacSlotsNeed ≤ sa'⌝ ∗
          ResultNeg2AnyErrOwn m.Block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
            rb.x8 .full (if ok then some true else some false) ∗
          restPost ∗ m.Heap pa' sa')) := by
  have hsp_lt := rb.sp.isLt
  have hsp16 : (rb.sp - 288#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h288)]
    change (rb.sp.toNat - 288) % 16 = 0; omega
  have hcap_le : 288 ≤ verifyMacStackNeed m := Nat.le_add_right 288 _
  dsimp only [ptsToU64]
  have hr34c : r34c = { r34c with sp := rb.sp - 288#64 } := by cases r34c; simp_all
  conv in (regsOwn r34c) => rw [hr34c]
  sym_block; stack_frame join (rb.sp - 288#64); sym_stack_free; apply reachesAt_reg
  · exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd34c
  · sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa); refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    sep_cancel; refine Entails.trans ?_ (pack_result_bool m.Block rb.x8 ok tail39 hsret48 htail39)
    dsimp only [ptsToU64]; sep_frame

set_option maxHeartbeats 400000 in
theorem verify_mac_dealloc_from_33c_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ok : Bool) (bufPtr : BitVec 64)
    (expAddrs : List (BitVec 8)) (pa2 sa2 physAvail slotsAvail : Nat)
    (tail39 : List (BitVec 8)) (restPost : SepProp) (rb r33c : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp : rb.sp.toNat % 16 = 0) (h288 : 288 ≤ rb.sp.toNat)
    (hsret48 : rb.x8.toNat + 48 ≤ 2 ^ 64) (htail39 : tail39.length = 39)
    (hexp36 : expAddrs.length = 36) (hbufNe : bufPtr ≠ 0#64)
    (hpa2 : physAvail - verifyMacPhysNeed ≤ pa2) (hsa2 : slotsAvail - verifyMacSlotsNeed ≤ sa2)
    (h33c_sp : r33c.sp = rb.sp - 288#64) (h33c_20 : r33c.x20 = bufPtr)
    (h33c_21 : r33c.x21 = 36#64) (hsimd33c : Simd8Eq r33c rb) :
    let sp := rb.sp - 288#64
    let cap := verifyMacStackNeed m - 288
    Reaches onExit (pl.atomAddr verifyMacAtom.id + 0x33c#64)
      (ctx ∗ regsOwn r33c ∗ StackBelow sp cap ∗ ptsTo bufPtr .full expAddrs ∗ m.Block bufPtr 36 ∗
        ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 16 ∗ ptsToU64 (sp + 24#64) .full rb.x8 ∗
        ptsTo (sp + 32#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗ ptsToUninit (sp + 48#64) 32 ∗
        ptsToUninit (sp + 80#64) 24 ∗ ptsToUninit (sp + 104#64) 24 ∗ ptsToUninit (sp + 128#64) 64 ∗
        ptsTo (sp + 192#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp + 208#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (sp + 224#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp + 240#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp + 256#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp + 272#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU64 rb.x8 .full resultOkNeg2Word ∗
        ptsTo (rb.x8 + 8#64) .full [if ok then 1#8 else 0#8] ∗ ptsTo (rb.x8 + 9#64) .full tail39 ∗
        restPost ∗ m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (verifyMacStackNeed m) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - verifyMacPhysNeed ≤ pa' ∧ slotsAvail - verifyMacSlotsNeed ≤ sa'⌝ ∗
          ResultNeg2AnyErrOwn m.Block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
            rb.x8 .full (if ok then some true else some false) ∗
          restPost ∗ m.Heap pa' sa')) := by
  have v348 := hpl.no_veneers verifyMacAtom.id 0x348
  have hsp16 : (rb.sp - 288#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h288)]
    change (rb.sp.toNat - 288) % 16 = 0; omega
  have hfree_cap : m.freeStackNeed ≤ verifyMacStackNeed m - 288 := by
    unfold verifyMacStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  dsimp only
  refine reaches_bupd_frame (ptsTo_demote_eq bufPtr expAddrs hexp36) (by sep_perm) ?_
  have hr33c : r33c = { r33c with sp := rb.sp - 288#64, x20 := bufPtr, x21 := 36#64 } := by
    cases r33c; simp_all
  conv in (regsOwn r33c) => rw [hr33c]
  sym_block to 0x348
  sym_call (dealloc_no_refund_ok m bufPtr 36 pa2 sa2 hpl hrt hm)
  have hsimd := simd_ch hcs hsimd33c
  refine with_regs ?_; intro r34c
  refine Reaches.mono_pre (by sep_perm)
    (verify_mac_epilogue_from_34c_ok m ok pa2 sa2 physAvail slotsAvail tail39 restPost rb r34c
      hcode hsp h288 hsret48 htail39 hpa2 hsa2 rfl hsimd)

abbrev savedRegs288 (sp : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (sp + 192#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp + 208#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (sp + 224#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp + 240#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp + 256#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp + 272#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem verify_mac_some_expAddrs_from_174_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqSm : Dfrac) (msgAddrPtr bufPtr : BitVec 64)
    (msgAddrs expAddrs tail39 : List (BitVec 8))
    (pa2 sa2 physAvail slotsAvail : Nat) (frameRest restPost : SepProp) (rb r174 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (_hlog_align : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat % 8 = 0)
    (_hlog_bnd : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat + 8 ≤ 2 ^ 64)
    (hlog_pts : ctx ⊢ ptsTo (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded (leBytes64 0#64))
    (hsp : rb.sp.toNat % 16 = 0) (h288 : 288 ≤ rb.sp.toNat)
    (hsret48 : rb.x8.toNat + 48 ≤ 2 ^ 64) (htail39 : tail39.length = 39)
    (hmaHdr : (rb.x0 + 88#64).toNat + 16 ≤ 2 ^ 64) (hma63 : msgAddrs.length < 2 ^ 63)
    (hmaNe : msgAddrPtr ≠ 0#64) (hmaBnd : msgAddrPtr.toNat + msgAddrs.length ≤ 2 ^ 64)
    (hexp36 : expAddrs.length = 36) (hbufNe : bufPtr ≠ 0#64)
    (hbufBnd : bufPtr.toNat + 36 ≤ 2 ^ 64)
    (hpa2 : physAvail - verifyMacPhysNeed ≤ pa2) (hsa2 : slotsAvail - verifyMacSlotsNeed ≤ sa2)
    (hpack : (OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm (some msgAddrs) ∗ frameRest) ⊢ restPost)
    (hr_sp : r174.sp = rb.sp - 288#64) (hr_fp : r174.x29 = (rb.sp - 288#64) + 192#64)
    (hr_19 : r174.x19 = rb.x8) (hr_20 : r174.x20 = rb.x0) (hr_23 : r174.x23 = msgAddrPtr)
    (hsimd174 : Simd8Eq r174 rb) :
    let sp := rb.sp - 288#64
    let cap := verifyMacStackNeed m - 288
    Reaches onExit (pl.atomAddr verifyMacAtom.id + 0x174#64)
      (ctx ∗ regsOwn r174 ∗ StackBelow sp cap ∗
        ptsToU64 (sp + 80#64) .full 36#64 ∗ ptsToU64 ((sp + 80#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((sp + 80#64) + 16#64) .full 36#64 ∗ ptsTo bufPtr .full expAddrs ∗ m.Block bufPtr 36 ∗
        ptsToU64 (rb.x0 + 88#64) dqSm msgAddrPtr ∗
        ptsToU64 ((rb.x0 + 88#64) + 8#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
        (if msgAddrs.length = 0 then emp else ptsTo msgAddrPtr dqSm msgAddrs ∗
          if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ∗
        ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 16 ∗ ptsToU64 (sp + 24#64) .full rb.x8 ∗
        ptsTo (sp + 32#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗ ptsToUninit (sp + 48#64) 32 ∗
        ptsToUninit (sp + 104#64) 24 ∗ ptsToUninit (sp + 128#64) 64 ∗ savedRegs288 sp rb ∗
        ptsToUninit rb.x8 8 ∗ ptsToUninit (rb.x8 + 8#64) 1 ∗ ptsTo (rb.x8 + 9#64) .full tail39 ∗
        frameRest ∗ m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (verifyMacStackNeed m) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - verifyMacPhysNeed ≤ pa' ∧ slotsAvail - verifyMacSlotsNeed ≤ sa'⌝ ∗
          ResultNeg2AnyErrOwn m.Block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
            rb.x8 .full (if (msgAddrs == expAddrs) then some true else some false) ∗
          restPost ∗ m.Heap pa' sa')) := by
  have v1ac := hpl.no_veneers verifyMacAtom.id 0x1ac
  have v1c0 := hpl.no_veneers verifyMacAtom.id 0x1c0
  have v2c0 := hpl.no_veneers verifyMacAtom.id 0x2c0
  have hsp_lt := rb.sp.isLt
  have hsp16 : (rb.sp - 288#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h288)]
    change (rb.sp.toNat - 288) % 16 = 0; omega
  have hcap16 : 16 ≤ verifyMacStackNeed m - 288 := by
    unfold verifyMacStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  let cap := verifyMacStackNeed m - 288
  have hr174 : r174 = { r174 with
      sp := rb.sp - 288#64, x29 := (rb.sp - 288#64) + 192#64, x19 := rb.x8, x20 := rb.x0, x23 := msgAddrPtr } := by
    cases r174; dsimp only at hr_sp hr_fp hr_19 hr_20 hr_23; rw [hr_sp, hr_fp, hr_19, hr_20, hr_23]
  dsimp only [ptsToU64, savedRegs288]; conv in (regsOwn r174) => rw [hr174]
  have hpBoxAll : (ptsTo (rb.x0 + 88#64) dqSm (leBytes64 msgAddrPtr) ∗
      ptsTo ((rb.x0 + 88#64) + 8#64) dqSm (leBytes64 (BitVec.ofNat 64 msgAddrs.length)) ∗
      if msgAddrs.length = 0 then emp else ptsTo msgAddrPtr dqSm msgAddrs ∗
        if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ⊢
      OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm (some msgAddrs) :=
    pack_boxSlice m.Block (rb.x0 + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
  sym_block to 0x17c; sym_branch
  rw [show (rb.x0 + 88#64) + 8#64 = rb.x0 + 96#64 by bv_omega,
      show ((rb.sp - 288#64) + 80#64) + 8#64 = (rb.sp - 288#64) + 88#64 by bv_omega,
      show ((rb.sp - 288#64) + 80#64) + 16#64 = (rb.sp - 288#64) + 96#64 by bv_omega]
  sym_block to 0x18c
  have hdem80 := demote_u64_3 ((rb.sp - 288#64) + 80#64) 36#64 bufPtr 36#64
  dsimp only [ptsToU64] at hdem80
  rw [show ((rb.sp - 288#64) + 80#64) + 8#64 = (rb.sp - 288#64) + 88#64 by bv_omega,
      show ((rb.sp - 288#64) + 80#64) + 16#64 = (rb.sp - 288#64) + 96#64 by bv_omega] at hdem80
  refine reaches_bupd_frame hdem80 (by sep_perm) ?_
  by_cases hlen36 : msgAddrs.length = 36
  · have hmaNeZero : msgAddrs.length ≠ 0 := by omega
    have hpBox := hpBoxAll; simp only [hmaNeZero, ↓reduceIte] at hpBox ⊢
    sym_branch hne36
    · exfalso; simp [hlen36] at hne36
    · sym_block to 0x194; sym_branch; sym_step
      let R19c : SepProp :=
        ptsToUninit (rb.sp - 288#64) 8 ∗ ptsToUninit ((rb.sp - 288#64) + 8#64) 16 ∗
        ptsTo ((rb.sp - 288#64) + 24#64) .full (leBytes64 rb.x8) ∗
        ptsTo ((rb.sp - 288#64) + 32#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗
        ptsToUninit ((rb.sp - 288#64) + 48#64) 32 ∗ ptsToUninit ((rb.sp - 288#64) + 80#64) 24 ∗
        ptsToUninit ((rb.sp - 288#64) + 104#64) 24 ∗ ptsToUninit ((rb.sp - 288#64) + 128#64) 64 ∗
        savedRegs288 (rb.sp - 288#64) rb ∗
        ptsToUninit rb.x8 8 ∗ ptsToUninit (rb.x8 + 8#64) 1 ∗ ptsTo (rb.x8 + 9#64) .full tail39 ∗
        m.Block bufPtr 36 ∗ ptsTo (rb.x0 + 88#64) dqSm (leBytes64 msgAddrPtr) ∗
        ptsTo (rb.x0 + 96#64) dqSm (leBytes64 (BitVec.ofNat 64 msgAddrs.length)) ∗
        (if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ∗ frameRest ∗ m.Heap pa2 sa2
      have hexpNeNil : expAddrs ≠ [] := by intro h; simp [h] at hexp36
      refine CryptoHmacInit.bind_reaches_frame' (pl.atomAddr verifyMacAtom.id + 0x1bc#64) emp
        (∃ₛ r1bc : MachineRegs,
          ⌜r1bc.sp = rb.sp - 288#64 ∧ r1bc.x29 = (rb.sp - 288#64) + 192#64 ∧
            r1bc.x19 = rb.x8 ∧ r1bc.x20 = bufPtr ∧ r1bc.x21 = 36#64 ∧
            r1bc.x22 = (if (expAddrs == msgAddrs) then 1#64 else 0#64) ∧ Simd8Eq r1bc rb⌝ ∗
          ctx ∗ regsOwn r1bc ∗ StackBelow (rb.sp - 288#64) cap ∗
          ptsTo bufPtr .full expAddrs ∗ ptsTo msgAddrPtr dqSm msgAddrs ∗ R19c)
        (Carbon.emp_sepConj _).symm
        (by refine with_regs ?_; intro r19c
            refine Reaches.mono_pre (by dsimp only [R19c, savedRegs288]; sep_perm)
              (Reaches.mono_post (fun _ => sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by
                simp only [Bool.true_and]; sep_perm))
                (ct_eq_loop_from_19c_ok dqSm expAddrs msgAddrs bufPtr msgAddrPtr true R19c rb r19c cap
                  hexpNeNil (by omega) (by rw [hexp36]; decide) (by rw [hexp36]; exact hbufBnd) hmaBnd
                  hcap16 hsp16 rfl rfl (by rw [hexp36]) rfl rfl rfl rfl hsimd174 hcode v1ac hbb))) ?_
      dsimp only [R19c, savedRegs288]
      refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
      refine Reaches.exists_left fun r1bc => ?_
      refine Reaches.pure_left fun ⟨h1bc_sp, h1bc_fp, h1bc_19, h1bc_20, h1bc_21, h1bc_22, hsimd1bc⟩ => ?_
      have hr1bc : r1bc = { r1bc with
          sp := rb.sp - 288#64, x29 := (rb.sp - 288#64) + 192#64, x19 := rb.x8, x20 := bufPtr, x21 := 36#64,
          x22 := (if (expAddrs == msgAddrs) then 1#64 else 0#64) } := by
        cases r1bc; dsimp only at h1bc_sp h1bc_fp h1bc_19 h1bc_20 h1bc_21 h1bc_22
        rw [h1bc_sp, h1bc_fp, h1bc_19, h1bc_20, h1bc_21, h1bc_22]
      conv in (regsOwn r1bc) => rw [hr1bc]
      sym_block to 0x1c0; sym_call hbb; sym_open_inv as ⟨hbb1c0⟩; have hsimd := simd_ch hcs hsimd1bc
      have hbb1c0' : rb_ret.x0 = if (msgAddrs == expAddrs) then 1#64 else 0#64 := by
        rw [hbb1c0, ← list_beq_symm expAddrs msgAddrs]; cases (expAddrs == msgAddrs) <;> rfl
      cases haddrMatch : (msgAddrs == expAddrs)
      · rw [haddrMatch] at hbb1c0'; sym_block to 0x1c8; sym_branch hbeq0
        · sym_step; apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts
          sym_step; apply Carbon.Reaches.drop_discarded_after_regs
          sym_block to 0x2d8; sym_branch; sym_block to 0x338; sym_branch
          rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
              show BitVec.truncate 8 0#64 = 0#8 from rfl]
          refine with_regs ?_; intro r33c
          refine Reaches.mono_pre ?_
            (verify_mac_dealloc_from_33c_ok m false bufPtr expAddrs pa2 sa2 physAvail slotsAvail
              tail39 restPost rb r33c hpl hcode hrt hm hsp h288 hsret48 htail39 hexp36 hbufNe
              hpa2 hsa2 rfl rfl rfl hsimd)
          rw [show rb.x0 + 96#64 = (rb.x0 + 88#64) + 8#64 by bv_omega]; sep_rw [hpBox, hpack]; sep_perm
        · exfalso; simp [hbb1c0'] at hbeq0
      · rw [haddrMatch] at hbb1c0'; sym_block to 0x1c8; sym_branch hbeq1
        · exfalso; simp [hbb1c0'] at hbeq1
        · sym_block to 0x1dc; sym_branch
          rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
          refine with_regs ?_; intro r33c
          refine Reaches.mono_pre ?_
            (verify_mac_dealloc_from_33c_ok m true bufPtr expAddrs pa2 sa2 physAvail slotsAvail
              tail39 restPost rb r33c hpl hcode hrt hm hsp h288 hsret48 htail39 hexp36 hbufNe
              hpa2 hsa2 rfl rfl rfl hsimd)
          rw [show rb.x0 + 96#64 = (rb.x0 + 88#64) + 8#64 by bv_omega]; sep_rw [hpBox, hpack]; sep_perm
  · have hne_bv : (36#64 : BitVec 64) ≠ BitVec.ofNat 64 msgAddrs.length := by
      intro heq; apply hlen36; have ht := congrArg BitVec.toNat heq
      rw [show (36#64 : BitVec 64).toNat = 36 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : msgAddrs.length < 2 ^ 64)] at ht; exact ht.symm
    have haddrNe : (msgAddrs == expAddrs) = false := beq_eq_false_iff_ne.mpr (fun heq => hlen36 (heq ▸ hexp36))
    rw [haddrNe]; sym_branch hbrLen
    · sym_block to 0x2c0; sym_call hbb; sym_open_inv as ⟨hbb2c0⟩; have hsimd := simd_ch hcs hsimd174
      sym_block to 0x2c8; sym_branch hne0
      · exfalso; simp [hbb2c0] at hne0
      · sym_step; apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts
        sym_step; apply Carbon.Reaches.drop_discarded_after_regs
        sym_block to 0x2d8; sym_branch; sym_block to 0x338; sym_branch
        rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
            show BitVec.truncate 8 0#64 = 0#8 from rfl]
        refine with_regs ?_; intro r33c
        refine Reaches.mono_pre ?_
          (verify_mac_dealloc_from_33c_ok m false bufPtr expAddrs pa2 sa2 physAvail slotsAvail
            tail39 restPost rb r33c hpl hcode hrt hm hsp h288 hsret48 htail39 hexp36 hbufNe
            hpa2 hsa2 rfl rfl rfl hsimd)
        rw [show rb.x0 + 96#64 = (rb.x0 + 88#64) + 8#64 by bv_omega]; sep_rw [hpBoxAll, hpack]; sep_perm
    · exfalso; rw [bne_eq_false_iff_eq] at hbrLen; exact hne_bv hbrLen

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg4Aux
