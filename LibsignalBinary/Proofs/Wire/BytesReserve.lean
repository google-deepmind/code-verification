/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.BytesPromotableCow
import LibsignalBinary.Proofs.Wire.BytesSharedMut
import ProofLib
import ProofLib.VDec
import GeneratedLean.VDec.WireBytesFinishGrowDecomp
import GeneratedLean.VDec.WireBytesDoReserveDecomp
import GeneratedLean.VDec.WireBytesReserveInnerDecomp

/-!
# `BytesMut::reserve_inner` & `RawVecInner` Growth Proofs (`Wire.BytesReserve`)

Verifies `RawVecInner::finish_grow`, `RawVecInner::do_reserve_and_handle`, and all 4 operational
paths of `BytesMut::reserve_inner` via `ProofLib.VDec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesReserve

open Arm64 (USER_VA_LIMIT leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded emp
  ptsToUninit_add sepConj_mono_left pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_double rawVecGrowCap_gt_old
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
  rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesMutReserveInnerSym ldadd8RelSym WireBytesPlacement WireBytesLoadedCtx
  BytesMutValOwn BytesMutSharedHeaderOwn
  bytesMutReserveInnerInlineReclaimSpec bytesMutReserveInnerInlineGrowSpec
  bytesMutReserveInnerArcUniqueReclaimSpec bytesMutReserveInnerArcSharedCowSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  max_malloc_req_lt_pow63 getLsbD_63_false_of_lt ptsToU64_pair_eq ptsToU64_pair_at16_eq
  bytesSharedHeader_to_uninit24 add_sub_cancel_off bv_add_ofNat_eq add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (bv_sub_ofNat_eq)
open LibsignalBinary.Proofs.Wire.BytesSharedMut (shared_plus32_mod8)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeAbiEnvOn_1 calleeAbiEnvOn_3
  calleeAbiEnvOn_ofEntries calleeEntryOkOn_data
  calleeEntryOkOn_abi_atOffsets calleeEntryOkOn_abi_atom_atOffsets
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_on
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_deadBlocks
)
open GeneratedLean.VDec.WireBytesFinishGrowDecomp (
  wireBytesFinishGrowMachCFG wireBytesFinishGrowHints wireBytesFinishGrowIR wireBytesFinishGrow_decompiled
)
open GeneratedLean.VDec.WireBytesDoReserveDecomp (
  wireBytesDoReserveMachCFG wireBytesDoReserveHints wireBytesDoReserveIR wireBytesDoReserve_decompiled
)
open GeneratedLean.VDec.WireBytesReserveInnerDecomp (
  wireBytesReserveInnerMachCFG wireBytesReserveInnerHints wireBytesReserveInnerIR wireBytesReserveInner_decompiled
)

/-! ## 1. Pure Arithmetic & VDec Bridge Helpers -/

private theorem bv_max_csel_hi {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true
      then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (Nat.max a b) := by
  rw [AtomSep.conditionHolds_HI_subPState]
  have hlt : (BitVec.ofNat 64 b < BitVec.ofNat 64 a) ↔ b < a := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : b < a
  · rw [decide_eq_true (hlt.mpr h)]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)
  · rw [decide_eq_false (mt hlt.mp h)]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem rawVecGrowCap_csel_hi {oldCap reqCap : Nat} (hmax : rawVecGrowCap oldCap reqCap ≤ MAX_MALLOC_REQ) :
    let m1 := if Arm64.ConditionHolds Arm64.CondCode.HI
        (AtomSep.subPState (BitVec.ofNat 64 reqCap) (BitVec.ofNat 64 oldCap <<< 1)) = true
      then BitVec.ofNat 64 reqCap else BitVec.ofNat 64 oldCap <<< 1
    (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState m1 8#64) = true
      then m1 else BitVec.zeroExtend 64 8#32) = BitVec.ofNat 64 (rawVecGrowCap oldCap reqCap) := by
  have hm_lt := max_malloc_req_lt_pow63; have hreq_le := rawVecGrowCap_ge_req oldCap reqCap
  have hdbl_le := rawVecGrowCap_ge_double oldCap reqCap
  have hmax1 : Nat.max reqCap (2 * oldCap) ≤ MAX_MALLOC_REQ := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hshl : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  dsimp only; rw [hshl, bv_max_csel_hi (by omega) (by omega)]
  change (if Arm64.ConditionHolds Arm64.CondCode.HI
      (AtomSep.subPState (BitVec.ofNat 64 (Nat.max reqCap (2 * oldCap))) (BitVec.ofNat 64 8)) = true
    then BitVec.ofNat 64 (Nat.max reqCap (2 * oldCap)) else BitVec.ofNat 64 8) = _
  rw [bv_max_csel_hi (by omega) (by omega)]; rfl

private theorem word64_pair_0 (w0 w1 : BitVec 64) : word64OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 = w0 := by
  simpa [word64OfBytesLE, Arm64.word32OfBytesLE, Arm64.word16OfBytesLE, leBytes64, Arm64.leBytes32, Arm64.leBytes16]
    using AtomSep.Pure.word64OfBytesLE_leBytes64 w0

private theorem word64_pair_8 (w0 w1 : BitVec 64) : word64OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 8 = w1 := by
  simpa [word64OfBytesLE, Arm64.word32OfBytesLE, Arm64.word16OfBytesLE, leBytes64, Arm64.leBytes32, Arm64.leBytes16]
    using AtomSep.Pure.word64OfBytesLE_leBytes64 w1

private theorem addPState_c_false_nat {a b : Nat} (h : a + b < 2 ^ 64) :
    (AtomSep.addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).c = false := by
  rw [AtomSep.addPState_c, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)

private theorem shared_plus32_isAligned {sharedPtr : BitVec 64}
    (hshal : sharedPtr.toNat % 8 = 0) (hshbnd : sharedPtr.toNat + 40 ≤ 2 ^ 64) :
    Arm64.MemWidth.X64.isAligned (sharedPtr + 32#64) = true := by
  dsimp [Arm64.MemWidth.isAligned]; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl]
  exact shared_plus32_mod8 hshal hshbnd

private theorem not_subPState_c_false_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (!(AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).c) = false := by
  rw [AtomSep.subPState_c, decide_eq_true (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha]; exact hle)]; rfl

private theorem hi_subPState_true_nat {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    ((AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).c &&
      !(BitVec.ofNat 64 a == BitVec.ofNat 64 b)) = true := by
  have hle : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha]; omega
  have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)] at this; omega
  simp [AtomSep.subPState_c, hle, hne]

private theorem irFnOkAllocaBounds_abi3 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {s : AbiSpec} {retCount : Nat}
    (h : ∀ ab a0 a1 a2, VDec.IR.AllocaBaseBoundsOk fn.allocas ab →
      VDec.IR.IRReaches fn callees ab
        (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 a0, .i64 a1, .i64 a2] (s.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ VDec.IR.allocasUninit ab [] 0
          | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount)) :
    VDec.IR.IRFnOkAllocaBounds fn callees (abiCallSpec 3 retCount s) := by
  intro ab args hbd
  cases hp : VDec.Lift.packArgsAux {} 0 3 args with
  | none => change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 3 args) ⌜False⌝ _ ∗ _) _; rw [hp]; exact VDec.IR.IRReaches.pure_left False.elim
  | some _ =>
    rcases args with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v2 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r3 with _ | _; · exact h ab _ _ _ hbd
    simp [VDec.Lift.packArgsAux] at hp

private theorem irFnOkAllocaBounds_abi4 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {s : AbiSpec} {retCount : Nat}
    (h : ∀ ab a0 a1 a2 a3, VDec.IR.AllocaBaseBoundsOk fn.allocas ab →
      VDec.IR.IRReaches fn callees ab
        (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ VDec.IR.allocasUninit ab [] 0
          | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    VDec.IR.IRFnOkAllocaBounds fn callees (abiCallSpec 4 retCount s) := by
  intro ab args hbd
  cases hp : VDec.Lift.packArgsAux {} 0 4 args with
  | none => change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 4 args) ⌜False⌝ _ ∗ _) _; rw [hp]; exact VDec.IR.IRReaches.pure_left False.elim
  | some _ =>
    rcases args with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v2 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r3 with _ | ⟨v3, r4⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v3 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r4 with _ | _; · exact h ab _ _ _ _ hbd
    simp [VDec.Lift.packArgsAux] at hp

private theorem forget_u64_triple (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit p 24 :=
  bytesSharedHeader_to_uninit24 p w0 w1 w2

/-! ## 2. `finish_grow` & `do_reserve_and_handle` (`bytes` Realloc Specialization) -/

private def bytesFinishGrowReallocSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap newCap physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = origPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧ origPtr ≠ 0#64 ∧ 1 ≤ oldCap ∧ bs.length ≤ oldCap ∧
      oldCap ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo origPtr .full bs ∗
    ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block origPtr oldCap ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap) (slotsAvail - reallocSlotsCost newCap)

private theorem finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr origPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap newCap physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block origPtr bs oldCap physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id) ctx
      (bytesFinishGrowReallocSpec heap block outPtr origPtr bs oldCap newCap physAvail slotsAvail reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let callees := calleeEnvOfList pl wireBytesFinishGrowMachCFG.symSigs
    [fun _ => False, fun s => s = abiCallSpec 4 1 (rdlReallocGrowSpec heap block origPtr bs oldCap physAvail slotsAvail reallocStackNeed), fun _ => False]
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_on
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom
    wireBytesFinishGrowMachCFG wireBytesFinishGrowHints wireBytesFinishGrowIR callees
    (bytesFinishGrowReallocSpec heap block outPtr origPtr bs oldCap newCap physAvail slotsAvail reallocStackNeed)
    4 1 reallocStackNeed hcode wireBytesFinishGrow_decompiled (by decide) rfl (by decide) (by decide)
    (by dsimp [bytesFinishGrowReallocSpec, wireBytesFinishGrowHints]) ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_ ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  · refine calleeAbiEnvOn_3 calleeEntryOkOn_data (calleeEntryOkOn_abi_atOffsets [0x28] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_finish_grow_realloc)
        (fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlReallocGrowSpec]; omega, hrealloc⟩) (by decide))
      calleeEntryOkOn_data
  · refine irFnOkAllocaBounds_abi4 fun ab x0 x1 x2 x3 _hbd => ?_
    dsimp only [bytesFinishGrowReallocSpec, wireBytesFinishGrowIR]
    ir_pure_left ⟨hx0, hx1, hx2, hx3, hout24, horig_nz, hold1, hlen_le, hold_le, hnewMax, hphys, hslots⟩; subst x0 x1 x2 x3
    have hm_lt := max_malloc_req_lt_pow63
    have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_enter; ir_steps; ir_branch hbr63
    · exfalso; rw [getLsbD_63_false_of_lt (n := newCap) (by omega)] at hbr63; simp at hbr63
    ir_enter; ir_steps; ir_branch hbr_old0
    · exfalso; simp only [beq_iff_eq] at hbr_old0
      have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [hbr_old0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hz; omega
    ir_enter; ir_steps
    ir_call (rdlReallocGrowSpec heap block origPtr bs oldCap physAvail slotsAvail reallocStackNeed) with newPtr
    · rw [hnew_toNat]; ir_pure_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩; ir_steps; ir_branch hbr_nz
      rotate_left; · exfalso; exact hnew_nz (by simpa using hbr_nz)
      have hout_sp : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
        rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide), show outPtr + 8#64 + 8#64 = outPtr + 16#64 by bv_solve]
      ir_enter; ir_sep_rw [hout_sp]; ir_steps
      dsimp only [abiCallPost, bytesFinishGrowReallocSpec, VDec.IR.allocasUninit]; simp only [AtomSep.sepConj_emp]
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      exact pure_sepConj_intro_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ (by sep_perm)
    · rfl
    · rw [hnew_toNat]; exact ⟨rfl, horig_nz, by decide, by change 1 ≤ newCap; omega, hlen_le, hold_le, by omega, hnewMax, hphys, hslots⟩

private def bytesDoReserveReallocSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rvPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let len := bs.length; let newCap := rawVecGrowCap cap (len + additional)
    ⌜rb.x0 = rvPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2 = BitVec.ofNat 64 additional ∧
      rvPtr.toNat + 16 ≤ 2 ^ 64 ∧ origPtr ≠ 0#64 ∧ 1 ≤ cap ∧ len ≤ cap ∧ newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 rvPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rvPtr + 8#64) .full origPtr ∗
    ptsTo origPtr .full bs ∗ ptsToUninit (origPtr + BitVec.ofNat 64 len) (cap - len) ∗
    block origPtr cap ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let len := bs.length; let newCap := rawVecGrowCap cap (len + additional)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 rvPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (rvPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 len) (newCap - len) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund cap) (slotsAvail - reallocSlotsCost newCap)

private theorem do_reserve_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rvPtr origPtr : BitVec 64) (bs : List (BitVec 8)) (cap additional physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block origPtr bs cap physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom.id) ctx
      (bytesDoReserveReallocSpec heap block rvPtr origPtr bs cap additional physAvail slotsAvail reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let newCap := rawVecGrowCap cap (bs.length + additional)
  let callees := calleeEnvOfList pl wireBytesDoReserveMachCFG.symSigs
    [fun s => ∃ outPtr, s = abiCallSpec 4 1 (bytesFinishGrowReallocSpec heap block outPtr origPtr bs cap newCap physAvail slotsAvail reallocStackNeed)]
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_on
    rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
    wireBytesDoReserveMachCFG wireBytesDoReserveHints wireBytesDoReserveIR callees
    (bytesDoReserveReallocSpec heap block rvPtr origPtr bs cap additional physAvail slotsAvail reallocStackNeed)
    3 1 (32 + reallocStackNeed) hcode wireBytesDoReserve_decompiled (by decide) rfl (by decide) (by decide)
    (by dsimp [bytesDoReserveReallocSpec, wireBytesDoReserveHints]; omega) ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_ ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  · refine calleeAbiEnvOn_1 (calleeEntryOkOn_abi_atom_atOffsets [0x40] (by rfl)
      (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_do_reserve_fg)
      (fun _ ⟨outPtr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [bytesFinishGrowReallocSpec]; omega,
        finish_grow_realloc_atom_ok heap block outPtr origPtr bs cap newCap physAvail slotsAvail reallocStackNeed hpl hctx hrealloc⟩) (by decide))
  · refine irFnOkAllocaBounds_abi3 fun ab x0 x1 x2 hbd => ?_
    dsimp only [bytesDoReserveReallocSpec, wireBytesDoReserveIR]
    have hab24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := Nat.le_trans (hbd 0 24 rfl).2 (by unfold USER_VA_LIMIT; omega)
    rw [show VDec.IR.allocasUninit ab [24] 0 = ptsToUninit (ab 0) 24 from AtomSep.sepConj_emp _]
    ir_pure_left ⟨hx0, hx1, hx2, hrv16, horig_nz, hcap1, hlen_le, hnewMax, hphys, hslots⟩; subst x0 x1 x2
    have hm_lt := max_malloc_req_lt_pow63; have hreq_le := rawVecGrowCap_ge_req cap (bs.length + additional)
    have hgt_old := rawVecGrowCap_gt_old cap (bs.length + additional)
    ir_enter; ir_steps; ir_branch hbr_cs
    · exfalso; rw [addPState_c_false_nat (by omega)] at hbr_cs; exact Bool.false_ne_true hbr_cs
    ir_enter; ir_sep_rw [(ptsToU64_pair_eq rvPtr (BitVec.ofNat 64 cap) origPtr).symm]; ir_steps
    rw [word64_pair_0, word64_pair_8, bv_add_ofNat_eq additional bs.length, Nat.add_comm additional bs.length, rawVecGrowCap_csel_hi hnewMax]
    ir_call (bytesFinishGrowReallocSpec heap block (ab 0) origPtr bs cap newCap physAvail slotsAvail reallocStackNeed) with _rvFg
    · ir_exists newPtr; ir_pure_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩; ir_steps; ir_branch hbr_err
      · exfalso; revert hbr_err; decide
      ir_enter; repeat ir_step_mem
      ir_sep_apply (forget_u64_triple (ab 0) 0#64 newPtr (BitVec.ofNat 64 newCap)); ir_steps
      dsimp only [abiCallPost, bytesDoReserveReallocSpec]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newPtr))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ Entails.rfl))
    · exact ⟨ab 0, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, hab24, horig_nz, hcap1, hlen_le, by omega, hnewMax, hphys, hslots⟩

/-! ## 3. `BytesMut::reserve_inner` (All 4 Operational Paths) -/

private theorem reserve_inner_vdec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dead : List Nat) (mcs : Nat) (calleeSpecs : List (VDec.IR.IRCallSpec → Prop)) (spec : AbiSpec)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hstack : spec.stackNeed = wireBytesReserveInnerHints.layout.frameSize + mcs)
    (hcallees : VDec.Lift.CalleeAbiEnvOn onExit rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl ctx mcs
      wireBytesReserveInnerMachCFG.symSigs (calleeEnvOfList pl wireBytesReserveInnerMachCFG.symSigs calleeSpecs)
      (· ∈ (wireBytesReserveInnerMachCFG.markDeadBlocks dead).liveCallOffsets) wireBytesReserveInnerMachCFG.sretSyms)
    (hbody : ∀ ab a0 a1 a2, VDec.IR.AllocaBaseBoundsOk [24] ab →
      VDec.IR.IRReaches (wireBytesReserveInnerIR.markDeadBlocks dead)
        (calleeEnvOfList pl wireBytesReserveInnerMachCFG.symSigs calleeSpecs) ab
        (fun rv => abiCallPost spec [.i64 a0, .i64 a1, .i64 a2] 1 rv ∗ ptsToUninit (ab 0) 24)
        wireBytesReserveInnerIR.entry [.i64 a0, .i64 a1, .i64 a2]
        (spec.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ ptsToUninit (ab 0) 24)
        (tailPost := abiCallPost spec [.i64 a0, .i64 a1, .i64 a2] 1))
    (honly : VDec.Lift.OnlyArgsRets 3 1 spec := by exact ⟨fun _ => rfl, fun _ _ => rfl⟩) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx spec := by
  rw [hpl.sym_reserve_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_deadBlocks
    rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
    wireBytesReserveInnerMachCFG wireBytesReserveInnerHints wireBytesReserveInnerIR dead
    (calleeEnvOfList pl wireBytesReserveInnerMachCFG.symSigs calleeSpecs) spec
    3 1 mcs hcode wireBytesReserveInner_decompiled (by decide) rfl (by decide) (by decide)
    hstack honly hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  refine irFnOkAllocaBounds_abi3 fun ab a0 a1 a2 hbd => ?_
  dsimp only [VDec.IR.IRFn.markDeadBlocks, wireBytesReserveInnerIR] at hbd ⊢
  rw [show VDec.IR.allocasUninit ab [24] 0 = ptsToUninit (ab 0) 24 from AtomSep.sepConj_emp _]
  exact hbody ab a0 a1 a2 hbd

theorem reserve_inner_inline_reclaim_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr origPtr ptr data : BitVec 64) (bs : List (BitVec 8)) (off cap additional : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full bs)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerInlineReclaimSpec selfPtr origPtr ptr data bs off cap additional) := by
  refine reserve_inner_vdec [7, 30] 0
    [fun _ => False, fun _ => False, fun _ => False, fun _ => False,
     fun s => s = abiCallSpec 3 1 (memcpyUninitSpec .full bs), fun _ => False] _ hpl hctx
    (by dsimp [bytesMutReserveInnerInlineReclaimSpec, wireBytesReserveInnerHints])
    (calleeAbiEnvOn_ofEntries ⟨calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data,
      calleeEntryOkOn_abi_atOffsets [0xbc] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_reserve_inner_memcpy_inline)
        (fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega, hmemcpy⟩) (by decide),
      calleeEntryOkOn_data, trivial⟩) fun ab x0 x1 x2 _hbd => ?_
  dsimp only [bytesMutReserveInnerInlineReclaimSpec, BytesMutValOwn]
  ir_pure_left ⟨hx0, hx1, hself32, hbit0, hshr5, hptr, hlen_off, hlen_cap, hadd_le, horig_bnd, hcap_off64⟩; subst x0 x1 hptr
  have hlen_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_enter; ir_steps; ir_branch hbr_d; rotate_left; · exfalso; rw [hbit0] at hbr_d; exact absurd hbr_d (by decide)
  ir_enter; ir_steps; ir_branch hbr_lo1; · exfalso; rw [not_subPState_c_false_nat hlen_cap (by omega)] at hbr_lo1; exact Bool.false_ne_true hbr_lo1
  ir_enter; rw [bv_sub_ofNat_eq hlen_cap (by omega), hshr5]; ir_steps; ir_branch hbr_cs1
  · exfalso; rw [addPState_c_false_nat (by omega)] at hbr_cs1; exact Bool.false_ne_true hbr_cs1
  ir_enter; rw [bv_add_ofNat_eq (cap - bs.length) off]; ir_steps; ir_branch hbr_lo2
  · exfalso; rw [not_subPState_c_false_nat hlen_off (by omega)] at hbr_lo2; exact Bool.false_ne_true hbr_lo2
  ir_enter; ir_steps; ir_branch hbr_lo3; · exfalso; rw [not_subPState_c_false_nat hadd_le (by omega)] at hbr_lo3; exact Bool.false_ne_true hbr_lo3
  ir_enter; ir_steps; rw [show origPtr + BitVec.ofNat 64 off - BitVec.ofNat 64 off = origPtr by bv_solve]
  ir_sep_rw [show ptsToUninit origPtr bs.length = ptsToUninit origPtr (BitVec.ofNat 64 bs.length).toNat by rw [hlen_tn]]
  ir_call (memcpyUninitSpec .full bs) with _rvC
  · ir_pure_left _hcpy; ir_steps; ir_branch hbr_cc; rotate_left
    · exfalso; rw [addPState_c_false_nat hcap_off64] at hbr_cc; exact absurd hbr_cc (by decide)
    ir_enter; rw [bv_add_ofNat_eq cap off]; ir_steps; ir_enter; ir_steps
    dsimp only [abiCallPost, bytesMutReserveInnerInlineReclaimSpec, BytesMutValOwn]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
  · rw [hlen_tn]; refine ⟨rfl, by omega, ?_⟩
    by_cases h0 : bs.length = 0
    · have := (origPtr + BitVec.ofNat 64 off).isLt; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem reserve_inner_inline_grow_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr origPtr data : BitVec 64) (bs : List (BitVec 8)) (cap additional physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec heap block origPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs cap additional physAvail slotsAvail reallocStackNeed) := by
  let calleeSpecs : List (VDec.IR.IRCallSpec → Prop) :=
    [fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
     fun s => ∃ rvPtr, s = abiCallSpec 3 1 (bytesDoReserveReallocSpec heap block rvPtr origPtr bs cap additional physAvail slotsAvail reallocStackNeed)]
  refine reserve_inner_vdec [45, 52] (112 + reallocStackNeed) calleeSpecs _ hpl hctx
    (by dsimp [bytesMutReserveInnerInlineGrowSpec, wireBytesReserveInnerHints]; omega)
    (calleeAbiEnvOn_ofEntries ⟨calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data,
      calleeEntryOkOn_abi_atom_atOffsets [0x304] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_reserve_inner_do_reserve_inline)
        (fun _ ⟨rvPtr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [bytesDoReserveReallocSpec]; omega,
          do_reserve_realloc_atom_ok heap block rvPtr origPtr bs cap additional physAvail slotsAvail reallocStackNeed hpl hctx (hrealloc cap)⟩)
        (by decide), trivial⟩) fun ab x0 x1 x2 hbd => ?_
  dsimp only [bytesMutReserveInnerInlineGrowSpec, BytesMutValOwn]
  have hab24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := Nat.le_trans (hbd 0 24 rfl).2 (by unfold USER_VA_LIMIT; omega)
  ir_pure_left ⟨hx0, hx1, halloc_flag, hself32, hbit0, hshr5, horig_nz, hcap1, hlen_cap, hneed, hnewMax, hphys, hslots⟩; subst x0 x1
  have hm_lt := max_malloc_req_lt_pow63; have hreq_le := rawVecGrowCap_ge_req cap (bs.length + additional)
  let tpost := abiCallPost (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs
      cap additional physAvail slotsAvail reallocStackNeed) [.i64 selfPtr, .i64 (BitVec.ofNat 64 additional), .i64 x2] 1
  have hB14 : VDec.IR.IRReaches (wireBytesReserveInnerIR.markDeadBlocks [45, 52])
      (calleeEnvOfList pl wireBytesReserveInnerMachCFG.symSigs calleeSpecs) ab
      (fun rv => tpost rv ∗ ptsToUninit (ab 0) 24)
      14 [.i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x2)), .i64 0#64, .i64 (BitVec.ofNat 64 bs.length),
          .i64 (BitVec.ofNat 64 cap), .i64 selfPtr, .i64 (BitVec.ofNat 64 additional), .i64 (BitVec.ofNat 64 (cap - bs.length))]
      (ptsToU64 selfPtr .full origPtr ∗ ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 24#64) .full data ∗
       ptsTo origPtr .full bs ∗ ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block origPtr cap ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 24) (tailPost := tpost) := by
    ir_enter; ir_branch hbr_alloc
    · exfalso; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, halloc_flag] at hbr_alloc
      exact absurd hbr_alloc (by decide)
    ir_enter; ir_steps; ir_branch hbr_ovf1
    · exfalso; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addPState_c_false_nat (by omega)] at hbr_ovf1; exact Bool.false_ne_true hbr_ovf1
    ir_enter; ir_steps; ir_branch hbr_ovf2
    · exfalso; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addPState_c_false_nat (by omega)] at hbr_ovf2; exact Bool.false_ne_true hbr_ovf2
    ir_enter; ir_sep_rw [ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by decide)]; ir_steps
    simp only [BitVec.zero_add]; ir_branch hbr_hi; rotate_left
    · exfalso; rw [hi_subPState_true_nat hneed (by omega)] at hbr_hi; exact absurd hbr_hi (by decide)
    ir_enter; ir_steps
    ir_call (bytesDoReserveReallocSpec heap block (ab 0) origPtr bs cap additional physAvail slotsAvail reallocStackNeed) with _rvDr
    · ir_exists newPtr; ir_pure_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
      let newCap := rawVecGrowCap cap (bs.length + additional)
      ir_sep_rw [(ptsToU64_pair_eq (ab 0) (BitVec.ofNat 64 newCap) newPtr).symm]; ir_steps
      rw [word64_pair_0, word64_pair_8]; ir_branch hbr_cs_ret; rotate_left; · exfalso; ir_bv at hbr_cs_ret; simp at hbr_cs_ret
      ir_enter; ir_sep_rw [ptsToU64_pair_eq (ab 0) (BitVec.ofNat 64 newCap) newPtr]
      ir_sep_apply (forget_u64_triple (ab 0) (BitVec.ofNat 64 newCap) newPtr (BitVec.ofNat 64 bs.length))
      ir_steps; ir_enter; ir_steps
      dsimp only [tpost, abiCallPost, bytesMutReserveInnerInlineGrowSpec, BytesMutValOwn]
      rw [(Nat.sub_add_comm hphys).symm]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newPtr))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hnew_nz, hnew_al, hnew_va, hnew_64⟩ Entails.rfl))
    · exact ⟨ab 0, rfl⟩
    · exact ⟨rfl, rfl, rfl, by omega, horig_nz, hcap1, hlen_cap, hnewMax, hphys, hslots⟩
  ir_enter; ir_steps; ir_branch hbr_d; rotate_left; · exfalso; rw [hbit0] at hbr_d; exact absurd hbr_d (by decide)
  ir_enter; ir_steps; ir_branch hbr_lo1; · exfalso; rw [not_subPState_c_false_nat hlen_cap (by omega)] at hbr_lo1; exact Bool.false_ne_true hbr_lo1
  ir_enter; rw [bv_sub_ofNat_eq hlen_cap (by omega), hshr5]; ir_steps; ir_branch hbr_cs1
  · exfalso; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addPState_c_false_nat (by omega)] at hbr_cs1; exact Bool.false_ne_true hbr_cs1
  ir_enter; ir_steps; ir_branch hbr_lo2; · exact VDec.IR.IRReaches.conseq (by sep_perm) hB14
  ir_enter; ir_steps; ir_branch hbr_lo3; · exact VDec.IR.IRReaches.conseq (by sep_perm) hB14
  · exfalso; rw [AtomSep.subPState_c, decide_eq_false (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)] at hbr_lo3; exact absurd hbr_lo3 (by decide)

theorem reserve_inner_arc_unique_reclaim_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr sharedPtr vecPtr ptr vecLen origRepr : BitVec 64) (off len cap additional vecCap : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerArcUniqueReclaimSpec selfPtr sharedPtr vecPtr ptr vecLen origRepr off len cap additional vecCap) := by
  refine reserve_inner_vdec [] 0
    [fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False] _ hpl hctx
    (by dsimp [bytesMutReserveInnerArcUniqueReclaimSpec, wireBytesReserveInnerHints])
    (calleeAbiEnvOn_ofEntries ⟨calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data,
      calleeEntryOkOn_data, calleeEntryOkOn_data, calleeEntryOkOn_data, trivial⟩) fun ab x0 x1 x2 _hbd => ?_
  dsimp only [bytesMutReserveInnerArcUniqueReclaimSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  ir_pure_left ⟨hx0, hx1, hself32, hbit0, hshal, hshbnd, hptr, hfit, hvec_bnd, hcap64⟩; subst x0 x1 hptr
  ir_enter; ir_steps; ir_branch hbr_d; · exfalso; rw [hbit0] at hbr_d; exact Bool.false_ne_true hbr_d
  ir_enter; ir_steps; ir_branch hbr_ovf1; · exfalso; rw [addPState_c_false_nat (by omega)] at hbr_ovf1; exact Bool.false_ne_true hbr_ovf1
  ir_enter; rw [bv_add_ofNat_eq len additional]; ir_steps
  refine VDec.IR.wpOps.step (K := _) ?_ (fun _ _ h => h); dsimp only [VDec.IR.wpOpStep]
  refine ⟨shared_plus32_isAligned hshal hshbnd, .full, leBytes64 1#64, _, by simp,
    by sep_rw [show ptsToU64 (sharedPtr + 32#64) .full 1#64 = ptsTo (sharedPtr + 32#64) .full (leBytes64 1#64) from rfl]; sep_perm, ?_⟩
  dsimp only [VDec.IR.decodeLoadVal]; rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
  ir_sep_rw [show ptsTo (sharedPtr + 32#64) .full (leBytes64 1#64) = ptsToU64 (sharedPtr + 32#64) .full 1#64 from rfl]
  ir_steps; ir_branch hbr_ne1; · exfalso; exact absurd hbr_ne1 (by decide)
  ir_enter; ir_steps; rw [add_sub_cancel_off vecPtr off]; ir_steps; ir_branch hbr_ovf2
  · exfalso; rw [addPState_c_false_nat (by omega)] at hbr_ovf2; exact Bool.false_ne_true hbr_ovf2
  ir_enter; rw [bv_add_ofNat_eq off (len + additional)]; ir_steps; ir_branch hbr_cs; rotate_left
  · exfalso; rw [AtomSep.subPState_c, decide_eq_true (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64]; omega)] at hbr_cs; exact absurd hbr_cs (by decide)
  ir_enter; ir_steps; ir_enter; ir_steps
  dsimp only [abiCallPost, bytesMutReserveInnerArcUniqueReclaimSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))

private def ldaddCleanSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (refCnt : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x1.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 rb.x1 .full refCnt
  post := fun rb rb' => ⌜rb'.x0 = refCnt⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 rb.x1 .full (refCnt + rb.x0)

theorem reserve_inner_arc_shared_cow_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8)) (cap additional physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerArcSharedCowSpec heap block lseAddr dqLse lseFlag
        selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt dqSrc bs cap additional physAvail slotsAvail allocStackNeed) := by
  have hldadd_clean : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx (ldaddCleanSpec lseAddr dqLse lseFlag refCnt) :=
    AbiCallOk.conseq (spec := aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) (Nat.le_refl _) (fun _ => Entails.rfl)
      (fun _ _ => AtomSep.pure_sepConj_elim_left fun ⟨h0, _⟩ => pure_sepConj_intro_left h0 Entails.rfl) hldadd
  refine reserve_inner_vdec [7, 12] allocStackNeed
    [fun s => s = abiCallSpec 2 1 (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed), fun _ => False,
     fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec, fun s => s = abiCallSpec 2 1 (ldaddCleanSpec lseAddr dqLse lseFlag refCnt),
     fun s => s = abiCallSpec 3 1 (memcpyUninitSpec dqSrc bs), fun _ => False] _ hpl hctx
    (by dsimp [bytesMutReserveInnerArcSharedCowSpec, wireBytesReserveInnerHints])
    (calleeAbiEnvOn_ofEntries
      ⟨calleeEntryOkOn_abi_atOffsets [0x16c] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_reserve_inner_alloc)
        (fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec]; omega, halloc⟩) (by decide),
       calleeEntryOkOn_data,
       calleeEntryOkOn_abi_atOffsets [0x15c] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_reserve_inner_shim)
        (fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec]; omega, hshim⟩) (by decide),
       calleeEntryOkOn_abi_atOffsets [0x1b8] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_reserve_inner_ldadd)
        (fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [ldaddCleanSpec]; omega, hldadd_clean⟩) (by decide),
       calleeEntryOkOn_abi_atOffsets [0x19c] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hpl.ven_reserve_inner_memcpy_cow)
        (fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega, hmemcpy⟩) (by decide),
       calleeEntryOkOn_data, trivial⟩) fun ab x0 x1 x2 _hbd => ?_
  dsimp only [bytesMutReserveInnerArcSharedCowSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  ir_pure_left ⟨hx0, hx1, halloc_flag, hself32, hbit0, hshal, hshbnd, hrc_ne, hlen1, hnewMax, hsrc, hcap64, hphys, hslots⟩; subst x0 x1
  have hm_lt := max_malloc_req_lt_pow63
  have hnew_tn : (BitVec.ofNat 64 (bs.length + additional)).toNat = bs.length + additional := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_enter; ir_steps; ir_branch hbr_d; · exfalso; rw [hbit0] at hbr_d; exact Bool.false_ne_true hbr_d
  ir_enter; ir_steps; ir_branch hbr_ovf1; · exfalso; rw [addPState_c_false_nat (by omega)] at hbr_ovf1; exact Bool.false_ne_true hbr_ovf1
  ir_enter; rw [bv_add_ofNat_eq bs.length additional]; ir_steps
  refine VDec.IR.wpOps.step (K := _) ?_ (fun _ _ h => h); dsimp only [VDec.IR.wpOpStep]
  refine ⟨shared_plus32_isAligned hshal hshbnd, .full, leBytes64 refCnt, _, by simp,
    by sep_rw [show ptsToU64 (sharedPtr + 32#64) .full refCnt = ptsTo (sharedPtr + 32#64) .full (leBytes64 refCnt) from rfl]; sep_perm, ?_⟩
  dsimp only [VDec.IR.decodeLoadVal]; rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
  ir_sep_rw [show ptsTo (sharedPtr + 32#64) .full (leBytes64 refCnt) = ptsToU64 (sharedPtr + 32#64) .full refCnt from rfl]
  ir_steps; ir_branch hbr_ne1; rotate_left; · exfalso; exact hrc_ne (by simpa using hbr_ne1)
  ir_enter; ir_branch hbr_al
  · exfalso; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, halloc_flag] at hbr_al
    exact absurd hbr_al (by decide)
  ir_enter; ir_steps; ir_branch hbr_repr; rotate_left; · exfalso; simp at hbr_repr
  ir_enter; ir_branch hbr63; · exfalso; rw [getLsbD_63_false_of_lt (n := bs.length + additional) (by omega)] at hbr63; simp at hbr63
  ir_enter; ir_branch hbr_znew
  · exfalso; simp only [beq_iff_eq] at hbr_znew; have hz : (BitVec.ofNat 64 (bs.length + additional)).toNat = 0 := by rw [hbr_znew]; rfl
    omega
  ir_enter; ir_call rustNoAllocShimSpec
  · ir_steps; ir_call (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) with newPtr
    · rw [hnew_tn]; ir_pure_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩; ir_steps; ir_branch hbr_null
      · exfalso; exact hnew_nz (by simpa using hbr_null)
      ir_enter; ir_sep_rw [ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by decide)]
      ir_sep_rw [(ptsToU64_pair_eq selfPtr ptr (BitVec.ofNat 64 bs.length)).symm]; ir_steps
      rw [word64_pair_0, word64_pair_8]; ir_branch hbr_hi
      · exfalso; simp only [AtomSep.subPState_c, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          beq_eq_false_iff_ne, BitVec.le_def, hnew_tn, hlen_tn] at hbr_hi; exact hbr_hi.2 (by congr 1; omega)
      ir_enter; ir_steps; ir_branch hbr_zlen
      · exfalso; simp only [beq_iff_eq] at hbr_zlen; have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_zlen]; rfl
        omega
      ir_enter; ir_steps
      ir_sep_rw [show ptsToUninit newPtr (bs.length + additional) = (ptsToUninit newPtr (BitVec.ofNat 64 bs.length).toNat ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) additional) by rw [hlen_tn]; exact ptsToUninit_add (by omega)]
      ir_call (memcpyUninitSpec dqSrc bs) with _rvC
      · ir_pure_left _hcpy; ir_steps; ir_enter; ir_steps
        ir_call (ldaddCleanSpec lseAddr dqLse lseFlag refCnt) with rvLd
        · ir_pure_left hrvLd; subst rvLd; ir_steps; ir_branch hbr_rc; rotate_left; · exfalso; exact hrc_ne (by simpa using hbr_rc)
          ir_enter; ir_sep_rw [(ptsToU64_pair_at16_eq selfPtr (BitVec.ofNat 64 cap) sharedPtr).symm]; repeat ir_step_mem
          ir_sep_apply (forget_u64_triple (ab 0) (BitVec.ofNat 64 (bs.length + additional)) newPtr (0#64 + BitVec.ofNat 64 bs.length)); ir_steps
          rw [show refCnt + OfNat.ofNat 18446744073709551615 = refCnt - 1#64 from add_neg_one_eq_sub_one refCnt,
              show List.drop 8 (leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length)) = leBytes64 (BitVec.ofNat 64 bs.length) by
                rw [List.drop_append_of_le_length (by simp)]; simp,
              show BitVec.zeroExtend 64 1#32 ||| (OfNat.ofNat 0 : BitVec 64) <<< 2 = 1#64 from rfl,
              show selfPtr + OfNat.ofNat 16 + OfNat.ofNat 8 = selfPtr + 24#64 by bv_solve,
              show ptsTo selfPtr .full (leBytes64 newPtr) = ptsToU64 selfPtr .full newPtr from rfl,
              show ptsTo (selfPtr + OfNat.ofNat 8) .full (leBytes64 (BitVec.ofNat 64 bs.length)) =
                ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 bs.length) from rfl]
          dsimp only [abiCallPost, bytesMutReserveInnerArcSharedCowSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newPtr))
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hnew_nz, hnew_al, hnew_va, hnew_64⟩ Entails.rfl))
        · exact shared_plus32_mod8 hshal hshbnd
    · rw [hnew_tn]; exact ⟨by omega, hnewMax, by decide, by change 1 ≤ bs.length + additional; omega, hphys, hslots⟩

end LibsignalBinary.Proofs.Wire.BytesReserve
