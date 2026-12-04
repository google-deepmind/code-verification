/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Post-Validation Boxed-Slice Conversions (`CodecsWireMsg7f`)

Proves `sm_ok_from_5a0` (`+0x5a0..+0x600`, `+0x6e4 -> +0x6e8`): converts `ciphertext` via
`Vec<u8>::into_boxed_slice`, `pqRatchet` via zero-allocation `unwrap_or_default`, and `addresses`
via `Option::map(Vec<u8>::into_boxed_slice)`, chaining into `sm_assemble_at_6e8` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7f

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches
  sepConj_assoc
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (PublicKey SignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolAllocDropCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (SignalMessageOwn RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  RdlReallocShrinkOk vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30
  vec_into_boxed_slice_budget_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  reallocPhysCost_le_stepPhys reallocSlotsCost_le_36
  smPostPhys smPostSlots
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom add_off_bd reaches_with_regs reaches_sep_pure
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  OptVecHeapOwn CleanupVecOwn repack_rustVecU8_from_heapOwn
  optVec_capW_add1_ne_zero_of_cap
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  sm_post_stack_bounds simd9To15_after_sym_call simd9To15_of_eq
  reaches_merge_uninit reaches_forget_u64
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e (
  PqReadyOwn AddrReadyOwn SmPkScratchOwn sm_assemble_at_6e8
)

attribute [local simp]
  vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

/-! ## 1. Helper Lemmas for `OptVecHeapOwn` Cap Peeking, Condition Flags, & Boxed-Slice Costs -/

theorem optVecHeap_some_peek (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (bs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some bs) ⊢
      ⌜∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap⌝ ∗
      OptVecHeapOwn block capW ptrW (some bs) := by
  unfold OptVecHeapOwn
  dsimp only
  refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  refine pure_sepConj_intro_left ⟨cap, hc63, hcw⟩ ?_
  let H : Nat → SepProp := fun c =>
    ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
    (if c = 0 then emp
     else ptsTo ptrW .full bs ∗
       ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗
       block ptrW c)
  exact Entails.trans (pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd⟩ Entails.rfl)
    (sepExists_intro H cap)

theorem add1_cond_of_cap {cap : Nat} (hc63 : cap < 2 ^ 63) :
    ConditionHolds .EQ (Carbon.addPState (BitVec.ofNat 64 cap) 1#64) = false ∧
    ConditionHolds .NE (Carbon.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
  have hne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 :=
    beq_eq_false_iff_ne.mp (optVec_capW_add1_ne_zero_of_cap hc63)
  simp [ConditionHolds, hne]

theorem vecIntoBoxed_cost_bounds {bs : List (BitVec 8)} {bsLen : Nat}
    (hle : bs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32) :
    bs.length ≤ MAX_MALLOC_REQ ∧
    vecIntoBoxedPhysCost bs ≤ bytesMergeStepPhys bsLen ∧
    vecIntoBoxedSlotsCost bs ≤ 36 := by
  refine ⟨by unfold MAX_MALLOC_REQ; omega, ?_, ?_⟩
  · unfold vecIntoBoxedPhysCost
    split
    · exact Nat.zero_le _
    · exact reallocPhysCost_le_stepPhys hle
  · unfold vecIntoBoxedSlotsCost
    split
    · exact Nat.zero_le _
    · exact reallocSlotsCost_le_36 bs.length

/-! ## 2. `sm_ok_from_5a0` (`+0x5a0..+0x600`, `+0x6e4 -> +0x6e8`) -/

set_option maxHeartbeats 400000 in
/-- Post-validation conversion stage (`+0x5a0..+0x600`, `+0x6e4 -> sm_assemble_at_6e8`). -/
theorem sm_ok_from_5a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr slicePtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW : BitVec 64)
    (dqSlice : Dfrac) (rkCap pa sa physOut slotsOut : Nat)
    (verByte : BitVec 8) (cnt prevCnt : BitVec 32) (pk : PublicKey)
    (ctBs bs : List (BitVec 8))
    (optPq optAddr : Option (List (BitVec 8)))
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hct_le : ctBs.length ≤ bs.length)
    (hpq_len : ∀ l, optPq = some l → pqLenW = BitVec.ofNat 64 l.length)
    (haddr_len : ∀ l, optAddr = some l → addrLenW = BitVec.ofNat 64 l.length ∧ l.length ≤ bs.length)
    (hpa : smPostPhys bs.length + physOut ≤ pa)
    (hsa : smPostSlots + slotsOut ≤ sa)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr)
    (hx20 : r.x20 = BitVec.ofNat 64 bs.length) (hx21 : r.x21 = slicePtr)
    (hx22 : r.x22 = addrCapW) (hx23 : r.x23 = rkPtrW)
    (hx25 : r.x25 = pqCapW) (hx26 : r.x26 = verByte.zeroExtend 64)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : ∀ pa3 sa3 : Nat, physOut ≤ pa3 → slotsOut ≤ sa3 →
      SignalMessageOwn m.Block sretPtr .full
        { messageVersion := verByte >>> 4
          senderRatchetKey := pk
          counter := cnt
          previousCounter := prevCnt
          ciphertext := ctBs
          pqRatchet := optPq.getD []
          addresses := optAddr
          serialized := bs } optAddr ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa3 sa3 ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x5a0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        SmPkScratchOwn spF rkCap pk.bytes.toList ∗
        ptsToU64 (spF + 0x08#64) .full addrLenW ∗
        ptsToUninit (spF + 0x10#64) 4 ∗
        ptsToU32 (spF + 0x14#64) .full cnt ∗
        ptsToU64 (spF + 0x18#64) .full (BitVec.ofNat 64 ctBs.length) ∗
        ptsToU64 (spF + 0x20#64) .full pqLenW ∗
        ptsToUninit (spF + 0x28#64) 4 ∗
        ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x70#64) 24 ∗
        ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToUninit (spF + 0x98#64) 24 ∗
        ptsToUninit (spF + 0xb0#64) 144 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        OptVecHeapOwn m.Block ctCapW ctPtrW (some ctBs) ∗
        OptVecHeapOwn m.Block pqCapW pqPtrW optPq ∗
        OptVecHeapOwn m.Block addrCapW addrPtrW optAddr ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven5b0 := hpl.no_veneers smTryFromAtom.id 0x5b0
  have hven5f4 := hpl.no_veneers smTryFromAtom.id 0x5f4
  have hsb_box := (sm_post_stack_bounds m).2.2.1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  unfold smPostPhys at hpa
  unfold smPostSlots at hsa
  obtain ⟨hct_max, hct_phys, hct_slots⟩ := vecIntoBoxed_cost_bounds hct_le hbs32
  have h70_bd : (spF + 0x70#64).toNat + 24 ≤ 2 ^ 64 := add_off_bd (off := 0x70) (by omega)
  have h98_bd : (spF + 0x98#64).toNat + 24 ≤ 2 ^ 64 := add_off_bd (off := 0x98) (by omega)
  have h70_split : ptsToUninit (spF + 0x70#64) 24 =
      (ptsToUninit (spF + 0x70#64) 16 ∗ ptsToUninit (spF + 0x80#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x70#64) (m := 16) (n := 8) (by decide),
      show (spF + 0x70#64) + 16#64 = spF + 0x80#64 by bv_omega]
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
               x22 := addrCapW, x23 := rkPtrW, x25 := pqCapW, x26 := verByte.zeroExtend 64,
               x27 := ctCapW, x28 := ctPtrW } := by
    cases r; dsimp at hr_sp hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27 hx28
    subst hr_sp hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27 hx28; rfl
  rw [h70_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
                       x21 := slicePtr, x22 := addrCapW, x23 := rkPtrW, x25 := pqCapW,
                       x26 := verByte.zeroExtend 64, x27 := ctCapW, x28 := ctPtrW } ∗
      ptsToU64 (spF + 0x18#64) .full (BitVec.ofNat 64 ctBs.length) ∗
      ptsToUninit (spF + 0x70#64) 16 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
      StackBelow spF (smSubStackNeed m) ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW (some ctBs) ∗ m.Heap pa sa ∗
      SmCalleeSavedArea spF rb0 ∗ SmPkScratchOwn spF rkCap pk.bytes.toList ∗
      ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
      ptsToU32 (spF + 0x14#64) .full cnt ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
      ptsToUninit (spF + 0x28#64) 4 ∗ ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 24 ∗
      ptsToUninit (spF + 0xb0#64) 144 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW optPq ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW optAddr ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x5b0
  have h70_u64 : ptsTo (spF + 0x70#64) .full (leBytes64 ctCapW ++ leBytes64 ctPtrW) =
      (ptsToU64 (spF + 0x70#64) .full ctCapW ∗ ptsToU64 ((spF + 0x70#64) + 8#64) .full ctPtrW) := by
    rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 ctCapW).length = 8 from rfl]
    rfl
  have h80_u64 : ptsTo (spF + 0x80#64) .full (leBytes64 (BitVec.ofNat 64 ctBs.length)) =
      ptsToU64 ((spF + 0x70#64) + 16#64) .full (BitVec.ofNat 64 ctBs.length) := by
    rw [show (spF + 0x70#64) + 16#64 = spF + 0x80#64 by bv_omega]; rfl
  have hct_repack := repack_rustVecU8_from_heapOwn m.Block (hdr := spF + 0x70#64)
    (capW := ctCapW) (ptrW := ctPtrW) (bs := ctBs) h70_bd
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
      RustVecU8Own m.Block (spF + 0x70#64) .full ctBs ∗ m.Heap pa sa ∗
      ptsToU64 (spF + 0x18#64) .full (BitVec.ofNat 64 ctBs.length) ∗
      SmCalleeSavedArea spF rb0 ∗ SmPkScratchOwn spF rkCap pk.bytes.toList ∗
      ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
      ptsToU32 (spF + 0x14#64) .full cnt ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
      ptsToUninit (spF + 0x28#64) 4 ∗ ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 24 ∗
      ptsToUninit (spF + 0xb0#64) 144 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW optPq ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW optAddr ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
      sep_rw [Entails.of_eq h70_u64]; sep_rw [Entails.of_eq h80_u64]
      sep_rw [hct_repack]; sep_frame) ?_
  have hpure_ct : spF + 0x70#64 = spF + 0x70#64 ∧ ctBs.length ≤ MAX_MALLOC_REQ ∧
      vecIntoBoxedPhysCost ctBs ≤ pa ∧ vecIntoBoxedSlotsCost ctBs ≤ sa :=
    ⟨rfl, hct_max, by omega, by omega⟩
  sym_call (vec_into_boxed_slice_budget_atom_ok m (spF + 0x70#64) ctBs pa sa hpl hadrop hrt hm hshrink)
  have hcs_ct : CalleeSavedPreserved _ _ := ‹_›
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun sa1 => ?_
  refine reaches_sep_pure (pa - vecIntoBoxedPhysCost ctBs ≤ pa1 ∧ sa - vecIntoBoxedSlotsCost ctBs ≤ sa1)
    (by sep_frame; exact Entails.rfl) fun ⟨hpa1_sub, hsa1_sub⟩ => ?_
  refine reaches_with_regs fun r1 hr1 => ?_
  let ctBoxPtr := r1.x0
  let ctBoxLen := r1.x1
  have hx0_eq : _ = ctBoxPtr := (congrArg MachineRegs.x0 hr1).symm; dsimp only at hx0_eq
  have hx1_eq : _ = ctBoxLen := (congrArg MachineRegs.x1 hr1).symm; dsimp only at hx1_eq
  rw [hx0_eq, hx1_eq]
  have hsimd1 : Simd9To15Eq rb0 r1 :=
    simd9To15_after_sym_call hsimd hcs_ct ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  -- Join at `+0x5d8` after converting `optPq` to `PqReadyOwn`:
  suffices h5d8 : ∀ (r2 : MachineRegs) (pqOutCap pqOutPtr pqOutLen : BitVec 64),
      r2.sp = spF → r2.x19 = sretPtr → r2.x20 = BitVec.ofNat 64 bs.length →
      r2.x21 = slicePtr → r2.x22 = addrCapW → r2.x23 = rkPtrW →
      r2.x24 = ctBoxPtr → r2.x25 = pqOutCap → r2.x26 = verByte.zeroExtend 64 →
      r2.x27 = ctBoxLen → r2.x28 = pqOutLen → Simd9To15Eq rb0 r2 →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x5d8#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ SmPkScratchOwn spF rkCap pk.bytes.toList ∗
          ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
          ptsToU32 (spF + 0x14#64) .full cnt ∗
          ptsToUninit (spF + 0x18#64) 20 ∗
          ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
          ptsToU64 (spF + 0x48#64) .full pqOutPtr ∗
          ptsToUninit (spF + 0x70#64) 24 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          ptsToUninit (spF + 0x98#64) 24 ∗ ptsToUninit (spF + 0xb0#64) 144 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗
          BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
          PqReadyOwn m.Block pqOutCap pqOutPtr pqOutLen (optPq.getD []) ∗
          OptVecHeapOwn m.Block addrCapW addrPtrW optAddr ∗
          CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa1 sa1 ∗ Rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) by
    have hr1_eq : r1 =
        { r1 with sp := spF, x0 := ctBoxPtr, x1 := ctBoxLen, x19 := sretPtr,
                  x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr, x22 := addrCapW,
                  x23 := rkPtrW, x25 := pqCapW, x26 := verByte.zeroExtend 64 } := by
      dsimp only [ctBoxPtr, ctBoxLen]; rw [hr1]
    cases optPq with
    | none =>
      have hnone_pq : OptVecHeapOwn m.Block pqCapW pqPtrW none =
          (⌜pqCapW = DefsLayout.vecNoneNicheWord⌝ ∗ emp) := rfl
      rw [hnone_pq]
      refine reaches_sep_pure (pqCapW = DefsLayout.vecNoneNicheWord)
        (by sep_frame; exact Entails.rfl) fun hpq_cw => ?_
      subst hpq_cw
      rw [hr1_eq]; sym_steps to 0x5d8
      refine reaches_with_regs fun r2 hr2 => ?_
      refine reaches_forget_u64 (spF + 0x18#64) (BitVec.ofNat 64 ctBs.length)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x20#64) pqLenW (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x18#64) 8 8 (by decide)
        (by rw [show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x18#64) 16 4 (by decide)
        (by rw [show (spF + 0x18#64) + 16#64 = spF + 0x28#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      have hpq_ready : emp ⊢ PqReadyOwn m.Block 0#64 1#64 0#64 [] := by
        unfold PqReadyOwn
        exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl⟩ Entails.rfl)
          (Carbon.sepOr_intro_left _ _)
      have hneq_none : (DefsLayout.vecNoneNicheWord + 1#64 != 0#64) = false := by decide
      have heq_none : (DefsLayout.vecNoneNicheWord + 1#64 == 0#64) = true := by decide
      have hx25_2 : r2.x25 = 0#64 := by rw [hr2]; dsimp only; simp [heq_none]
      have hx28_2 : r2.x28 = 0#64 := by rw [hr2]; dsimp only; simp [heq_none]
      have h48_1 :
          (if (DefsLayout.vecNoneNicheWord + 1#64 != 0#64) = true then pqPtrW else 1#64) = 1#64 := by
        simp [hneq_none]
      have hpq_ins : ptsToUninit sretPtr 120 ⊢
          PqReadyOwn m.Block 0#64 1#64 0#64 [] ∗ ptsToUninit sretPtr 120 :=
        Entails.trans (by sep_frame : ptsToUninit sretPtr 120 ⊢ emp ∗ ptsToUninit sretPtr 120)
          (Carbon.sepConj_mono_left (ptsToUninit sretPtr 120) hpq_ready)
      refine Reaches.mono_pre ?_
        (h5d8 r2 0#64 1#64 0#64
          (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
          (by rw [hr2]) hx25_2 (by rw [hr2]) (by rw [hr2]) hx28_2
          (simd9To15_of_eq hsimd1 (by rw [hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      rw [h48_1]; sep_rw [hpq_ins]; sep_frame
    | some pqBs =>
      have hpql := hpq_len pqBs rfl
      refine reaches_sep_pure (∃ cap : Nat, cap < 2 ^ 63 ∧ pqCapW = BitVec.ofNat 64 cap)
        (by sep_rw [optVecHeap_some_peek m.Block pqCapW pqPtrW pqBs]; sep_frame; exact Entails.rfl)
        fun ⟨pqCap, hpq63, hpq_cw⟩ => ?_
      have heq_b := optVec_capW_add1_ne_zero_of_cap hpq63
      have hne_b : (BitVec.ofNat 64 pqCap + 1#64 != 0#64) = true := by
        rw [bne_iff_ne]; exact beq_eq_false_iff_ne.mp heq_b
      rw [hr1_eq]; sym_steps to 0x5d8
      refine reaches_with_regs fun r2 hr2 => ?_
      refine reaches_forget_u64 (spF + 0x18#64) (BitVec.ofNat 64 ctBs.length)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x20#64) pqLenW (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x18#64) 8 8 (by decide)
        (by rw [show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x18#64) 16 4 (by decide)
        (by rw [show (spF + 0x18#64) + 16#64 = spF + 0x28#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      have hpq_ready : OptVecHeapOwn m.Block pqCapW pqPtrW (some pqBs) ⊢
          PqReadyOwn m.Block pqCapW pqPtrW pqLenW pqBs := by
        unfold PqReadyOwn
        exact Entails.trans (pure_sepConj_intro_left hpql Entails.rfl)
          (Carbon.sepOr_intro_right _ _)
      have hx25_2 : r2.x25 = pqCapW := by rw [hr2]; dsimp only; simp [hpq_cw, heq_b]
      have hx28_2 : r2.x28 = pqLenW := by rw [hr2]; dsimp only; simp [hpq_cw, heq_b]
      have h48_p :
          (if (pqCapW + 1#64 != 0#64) = true then pqPtrW else 1#64) = pqPtrW := by
        simp [hpq_cw, hne_b]
      refine Reaches.mono_pre ?_
        (h5d8 r2 pqCapW pqPtrW pqLenW
          (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
          (by rw [hr2]) hx25_2 (by rw [hr2]) (by rw [hr2]) hx28_2
          (simd9To15_of_eq hsimd1 (by rw [hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      rw [h48_p]; sep_rw [hpq_ready]; sep_frame
  -- `+0x5d8..+0x600 / +0x6e4 -> sm_assemble_at_6e8`:
  intro r2 pqOutCap pqOutPtr pqOutLen hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hsimd2
  have hr2_eq : r2 =
      { r2 with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
                x22 := addrCapW, x23 := rkPtrW, x24 := ctBoxPtr, x25 := pqOutCap,
                x26 := verByte.zeroExtend 64, x27 := ctBoxLen, x28 := pqOutLen } := by
    cases r2
    dsimp at hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2
    subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2; rfl
  cases optAddr with
  | none =>
    dsimp only [OptVecHeapOwn]
    refine reaches_sep_pure (addrCapW = DefsLayout.vecNoneNicheWord)
      (by sep_frame; exact Entails.rfl) fun haddr_cw => ?_
    subst haddr_cw
    rw [hr2_eq]; sym_steps to 0x6e8
    refine reaches_with_regs fun r3 hr3 => ?_
    refine reaches_forget_u64 (spF + 0x08#64) addrLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x08#64) 8 4 (by decide)
      (by rw [show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x70#64) 24 16 (by decide)
      (by rw [show (spF + 0x70#64) + 24#64 = spF + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x70#64) 40 24 (by decide)
      (by rw [show (spF + 0x70#64) + 40#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x70#64) 64 144 (by decide)
      (by rw [show (spF + 0x70#64) + 64#64 = spF + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    have haddr_ready : emp ⊢ AddrReadyOwn m.Block 0#64 addrPtrW none :=
      pure_sepConj_intro_left rfl Entails.rfl
    refine Reaches.mono_pre ?_
      (sm_assemble_at_6e8 m rb0 r3 spF sretPtr slicePtr rkPtrW ctBoxPtr ctBoxLen
        pqOutCap pqOutPtr pqOutLen 0#64 addrPtrW dqSlice rkCap pa1 sa1 physOut slotsOut
        verByte cnt prevCnt pk ctBs (optPq.getD []) bs none Rest Post
        hpl hcodecs hratchet hrt hm hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd
        hrk63 (by omega) (by omega)
        (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
        (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
        (simd9To15_of_eq hsimd2 (by rw [hr3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        hpost)
    sep_rw [haddr_ready]; sep_frame
  | some addrBs =>
    obtain ⟨haddr_l, haddr_le⟩ := haddr_len addrBs rfl
    obtain ⟨haddr_max, haddr_phys, haddr_slots⟩ := vecIntoBoxed_cost_bounds haddr_le hbs32
    refine reaches_sep_pure (∃ cap : Nat, cap < 2 ^ 63 ∧ addrCapW = BitVec.ofNat 64 cap)
      (by sep_rw [optVecHeap_some_peek m.Block addrCapW addrPtrW addrBs]; sep_frame; exact Entails.rfl)
      fun ⟨addrCap, haddr63, haddr_cw⟩ => ?_
    have h98_split : ptsToUninit (spF + 0x98#64) 24 =
        (ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0xa8#64) 8) := by
      rw [ptsToUninit_add (addr := spF + 0x98#64) (m := 16) (n := 8) (by decide),
        show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega]
    rw [h98_split, hr2_eq]; sym_steps; sym_branch heq
    · rw [haddr_cw, optVec_capW_add1_ne_zero_of_cap haddr63] at heq; cases heq
    · sym_steps to 0x5f4
      have h98_u64 : ptsTo (spF + 0x98#64) .full (leBytes64 addrCapW ++ leBytes64 addrPtrW) =
          (ptsToU64 (spF + 0x98#64) .full addrCapW ∗ ptsToU64 ((spF + 0x98#64) + 8#64) .full addrPtrW) := by
        rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 addrCapW).length = 8 from rfl]
        rfl
      have ha8_u64 : ptsTo (spF + 0xa8#64) .full (leBytes64 addrLenW) =
          ptsToU64 ((spF + 0x98#64) + 16#64) .full (BitVec.ofNat 64 addrBs.length) := by
        rw [haddr_l, show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega]; rfl
      have haddr_repack := repack_rustVecU8_from_heapOwn m.Block (hdr := spF + 0x98#64)
        (capW := addrCapW) (ptrW := addrPtrW) (bs := addrBs) h98_bd
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
          RustVecU8Own m.Block (spF + 0x98#64) .full addrBs ∗ m.Heap pa1 sa1 ∗
          ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
          SmCalleeSavedArea spF rb0 ∗ SmPkScratchOwn spF rkCap pk.bytes.toList ∗
          ptsToUninit (spF + 0x10#64) 4 ∗ ptsToU32 (spF + 0x14#64) .full cnt ∗
          ptsToUninit (spF + 0x18#64) 20 ∗ ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
          ptsToU64 (spF + 0x48#64) .full pqOutPtr ∗ ptsToUninit (spF + 0x70#64) 24 ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0xb0#64) 144 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗
          BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
          PqReadyOwn m.Block pqOutCap pqOutPtr pqOutLen (optPq.getD []) ∗
          CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
          sep_rw [Entails.of_eq h98_u64]; sep_rw [Entails.of_eq ha8_u64]
          sep_rw [haddr_repack]; sep_frame) ?_
      have hpure_addr : spF + 0x98#64 = spF + 0x98#64 ∧ addrBs.length ≤ MAX_MALLOC_REQ ∧
          vecIntoBoxedPhysCost addrBs ≤ pa1 ∧ vecIntoBoxedSlotsCost addrBs ≤ sa1 :=
        ⟨rfl, haddr_max, by omega, by omega⟩
      sym_call (vec_into_boxed_slice_budget_atom_ok m (spF + 0x98#64) addrBs pa1 sa1
        hpl hadrop hrt hm hshrink)
      have hcs_ad : CalleeSavedPreserved _ _ := ‹_›
      rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa2 => ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
      refine Reaches.exists_left fun sa2 => ?_
      refine reaches_sep_pure (pa1 - vecIntoBoxedPhysCost addrBs ≤ pa2 ∧ sa1 - vecIntoBoxedSlotsCost addrBs ≤ sa2)
        (by sep_frame; exact Entails.rfl) fun ⟨hpa2_sub, hsa2_sub⟩ => ?_
      sym_steps to 0x6e8
      refine reaches_with_regs fun r3 hr3 => ?_
      refine reaches_forget_u64 (spF + 0x08#64) addrLenW (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x08#64) 8 4 (by decide)
        (by rw [show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x70#64) 24 16 (by decide)
        (by rw [show (spF + 0x70#64) + 24#64 = spF + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x70#64) 40 24 (by decide)
        (by rw [show (spF + 0x70#64) + 40#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x70#64) 64 144 (by decide)
        (by rw [show (spF + 0x70#64) + 64#64 = spF + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      have hsimd3 : Simd9To15Eq rb0 r3 :=
        simd9To15_after_sym_call hsimd2 hcs_ad ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hr3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      refine Reaches.mono_pre ?_
        (sm_assemble_at_6e8 m rb0 r3 spF sretPtr slicePtr rkPtrW ctBoxPtr ctBoxLen
          pqOutCap pqOutPtr pqOutLen r3.x22 r3.x1 dqSlice rkCap pa2 sa2 physOut slotsOut
          verByte cnt prevCnt pk ctBs (optPq.getD []) bs (some addrBs) Rest Post
          hpl hcodecs hratchet hrt hm hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd
          hrk63 (by omega) (by omega)
          (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) rfl (by rw [hr3])
          (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
          hsimd3 hpost)
      dsimp only [AddrReadyOwn, ptsToU64]
      rw [hr3]; dsimp only
      sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7f
