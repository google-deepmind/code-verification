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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrEncodeVarintDecomp

/-!
# SPQR v1.6.0 `spqr::encode_varint` Verification (`LibsignalBinary.Proofs.Spqr.MsgVarint`)

Proves `0-sorry` `AbiCallOk` contracts for `spqr::encode_varint` (`rNvCs9vWyNfiRYgx_4spqr13encode_varintAtom`) in
`LibsignalBinary`:
`spqr_encode_varint_reserve_atom_ok` (zero-alloc pre-reserved) and `spqr_encode_varint_atom_ok` (dynamic growth),
via a single unified `LowIR` proof over `GeneratedLean.VDec.SpqrEncodeVarintDecomp.spqrEncodeVarintIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgVarint

open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepExists_intro bupd_intro emp_sepConj pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsToUninit_add sepConj_mono)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop encodeVarint)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOneU8Cap rawVecGrowOneU8FreshSpec rawVecGrowOneU8ReallocSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extGrowOneU8Sym SpqrByteVecOwn)
open LibsignalBinary.Generated.Spqr (rNvCs9vWyNfiRYgx_4spqr13encode_varintAtom)
open VDec.IR (CalleeEnv IRReaches Val wpOps wpOps_call1)
open VDec.Lift (abiCallSpec abiRetRegs calleeAbiEnv_1 calleeAbiEnv_empty calleeEntryOk_abi calleeEnvEmpty
  calleeEnvOfList irFnOk_abi2 irReaches_noAllocas liftFnAtom_abi_sound liftFnAtom_abi_sound_withMaxCalleeStack sepPure_frame_intro)
open GeneratedLean.VDec.SpqrEncodeVarintDecomp (spqrEncodeVarintIR spqrEncodeVarintMachCFG spqrEncodeVarintHints
  spqrEncodeVarint_decompiled spqrEncodeVarint_all64 spqrEncodeVarint_ir_0 spqrEncodeVarint_ir_1 spqrEncodeVarint_ir_2
  spqrEncodeVarint_ir_3 spqrEncodeVarint_ir_4 spqrEncodeVarint_ir_5 spqrEncodeVarint_ir_6 spqrEncodeVarint_ir_7
  spqrEncodeVarint_ir_8 spqrEncodeVarint_ir_9 spqrEncodeVarint_ir_10 spqrEncodeVarint_ir_11 spqrEncodeVarint_ir_12
  spqrEncodeVarint_ir_13 spqrEncodeVarint_ir_14 spqrEncodeVarint_ir_15 spqrEncodeVarint_ir_16 spqrEncodeVarint_ir_17
  spqrEncodeVarint_ir_18 spqrEncodeVarint_ir_19 spqrEncodeVarint_ir_20 spqrEncodeVarint_ir_21 spqrEncodeVarint_ir_22
  spqrEncodeVarint_ir_23 spqrEncodeVarint_ir_24 spqrEncodeVarint_ir_25 spqrEncodeVarint_ir_26 spqrEncodeVarint_ir_27
  spqrEncodeVarint_ir_28 spqrEncodeVarint_ir_29 spqrEncodeVarint_ir_30 spqrEncodeVarint_ir_31 spqrEncodeVarint_ir_32
  spqrEncodeVarint_ir_33 spqrEncodeVarint_ir_34 spqrEncodeVarint_ir_35 spqrEncodeVarint_ir_36 spqrEncodeVarint_ir_37
  spqrEncodeVarint_ir_38 spqrEncodeVarint_ir_39 spqrEncodeVarint_ir_40 spqrEncodeVarint_ir_41)

abbrev spqrEncodeVarintAtom := rNvCs9vWyNfiRYgx_4spqr13encode_varintAtom

/-! ## 1. Veneer Placement, Public Predicates & Contracts -/

structure SpqrMsgVarintPlacement (pl : LinkPlacement) : Prop where
  ven_ev_54 : pl.veneerAt spqrEncodeVarintAtom.id 0x54 = none := by decide
  ven_ev_9c : pl.veneerAt spqrEncodeVarintAtom.id 0x9c = none := by decide
  ven_ev_e4 : pl.veneerAt spqrEncodeVarintAtom.id 0xe4 = none := by decide
  ven_ev_12c : pl.veneerAt spqrEncodeVarintAtom.id 0x12c = none := by decide
  ven_ev_170 : pl.veneerAt spqrEncodeVarintAtom.id 0x170 = none := by decide
  ven_ev_1a0 : pl.veneerAt spqrEncodeVarintAtom.id 0x1a0 = none := by decide
  ven_ev_1e0 : pl.veneerAt spqrEncodeVarintAtom.id 0x1e0 = none := by decide
  ven_ev_210 : pl.veneerAt spqrEncodeVarintAtom.id 0x210 = none := by decide
  ven_ev_240 : pl.veneerAt spqrEncodeVarintAtom.id 0x240 = none := by decide
  ven_ev_268 : pl.veneerAt spqrEncodeVarintAtom.id 0x268 = none := by decide

theorem encodeVarintLoop_len_bounds : ∀ (fuel : Nat) (a : BitVec 64),
    1 ≤ fuel → 1 ≤ (encodeVarintLoop fuel a).length ∧ (encodeVarintLoop fuel a).length ≤ fuel
  | 0, _, h => by omega
  | 1, a, _ => by unfold encodeVarintLoop; dsimp only; split <;> simp [encodeVarintLoop]
  | fuel + 2, a, _ => by
    have ih := encodeVarintLoop_len_bounds (fuel + 1) (a >>> 7) (by omega)
    unfold encodeVarintLoop; dsimp only; split <;> [simp; (simp only [List.length_cons]; omega)]

theorem encodeVarint_len_bounds (val : BitVec 64) (bs : List (BitVec 8)) :
    bs.length + 1 ≤ (encodeVarint val bs).length ∧ (encodeVarint val bs).length ≤ bs.length + 10 := by
  have hb := encodeVarintLoop_len_bounds 10 val (by decide)
  simp only [encodeVarint, CryptoVerification.LibsignalSpqrV1.encode_varint, MAX_VARINT_BYTES_LEN, List.length_append]; omega

theorem encodeVarint_len_le_add10 (val : BitVec 64) (bs : List (BitVec 8)) :
    (encodeVarint val bs).length ≤ bs.length + 10 := (encodeVarint_len_bounds val bs).2

/-- Pre-reserved `Vec<u8>` header + buffer slice (no `block` or `heap`, exact `cap` preserved). -/
@[expose] def SpqrMsgVecCapOwn (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))

/-- `Vec<u8>` header + buffer slice + `block` with explicit `cap` (entails `SpqrByteVecOwn`). -/
@[expose] def SpqrMsgVecOwn (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

theorem spqrMsgVecCapOwn_to_byteVecOwn (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hpos : 0 < cap) :
    (SpqrMsgVecCapOwn hdrPtr bufPtr cap bs ∗ block bufPtr cap) ⊢ SpqrByteVecOwn block hdrPtr .full bs := by
  have hne : cap ≠ 0 := by omega
  unfold SpqrMsgVecCapOwn SpqrByteVecOwn; simp only [hne, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (ptsTo bufPtr .full bs ∗ (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)))) ?_
  apply pure_sepConj_elim_left; intro hp
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hne, ↓reduceIte]; exact pure_sepConj_intro_left hp Entails.rfl

/-- Monotone upper bound on `mallocPhysCost req` / `reallocPhysCost req` for all `req ≤ maxReq`. -/
@[expose] def varintStepPhys (maxReq : Nat) : Nat := Nat.max 1081344 (Arm64.Process.pageAlignUp (maxReq + 20) + 16384)

/-- Zero-allocation `spqr::encode_varint` contract when `(encodeVarint val bs).length ≤ cap`. -/
@[expose] def spqrEncodeVarintReserveSpec (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb => ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ (encodeVarint val bs).length ≤ cap⌝ ∗ SpqrMsgVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => SpqrMsgVecCapOwn vecPtr bufPtr cap (encodeVarint val bs)

theorem spqrEncodeVarintReserveSpec_frameX16 (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (spqrEncodeVarintReserveSpec val vecPtr bufPtr cap bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqrEncodeVarintReserveSpec_frameX30 (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (spqrEncodeVarintReserveSpec val vecPtr bufPtr cap bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- General `spqr::encode_varint` contract appending `encodeVarint val` to `Vec<u8>` via at most 2 `grow_one` calls. -/
@[expose] def spqrEncodeVarintSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (val vecPtr bufPtr : BitVec 64) (oldCap maxReq : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail growStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + growStackNeed
  pre := fun rb => ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧
      4 * oldCap ≤ maxReq ∧ 16 ≤ maxReq ∧ maxReq ≤ MAX_MALLOC_REQ ∧ 2 * varintStepPhys maxReq ≤ physAvail ∧ 72 ≤ slotsAvail⌝ ∗
    SpqrMsgVecOwn block vecPtr bufPtr oldCap bs ∗ heap physAvail slotsAvail
  post := fun _ _ => SpqrByteVecOwn block vecPtr .full (encodeVarint val bs) ∗
    ∃ₛ pa' sa' : Nat, ⌜physAvail - 2 * varintStepPhys maxReq ≤ pa' ∧ slotsAvail - 72 ≤ sa'⌝ ∗ heap pa' sa'

/-! ## 2. Pure LEB128, BitVec & Heap-Budget Helpers -/

private theorem bv_shr_shr (v : BitVec 64) (a b : Nat) : (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
private theorem term_byte_eq (a : BitVec 64) (hlt : a < 0x80#64) : a.truncate 8 = ((a &&& 0x7f#64).truncate 8) := by
  have ha : a.toNat < 128 := by rw [BitVec.lt_def] at hlt; exact hlt
  have hb7 : a[7] = false := by simp [BitVec.getElem_eq_testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
  ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hb7]
private theorem cont_byte_eq (v : BitVec 64) :
    ((v.truncate 32 ||| 0xffffff80#32).zeroExtend 64).truncate 8 = (0x80#8 ||| ((v &&& 0x7f#64).truncate 8)) := by
  ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
private theorem cont_shr32_eq (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    (((v.truncate 32 >>> k) ||| 0xffffff80#32).zeroExtend 64).truncate 8 = (0x80#8 ||| (((v >>> k) &&& 0x7f#64).truncate 8)) := by
  ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [BitVec.getElem_ushiftRight]; try (cases v.getLsbD _ <;> simp; omega))
private theorem byte9_msb_true_eq (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    (v >>> 56).truncate 8 = (0x80#8 ||| (((v >>> 56) &&& 0x7f#64).truncate 8)) := by
  ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp; simpa using hmsb
private theorem shr7_lt_80_iff (v : BitVec 64) : (v >>> 7) < 0x80#64 ↔ v.toNat < 16384 := by
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change v.toNat / 128 < 128 ↔ v.toNat < 16384; omega
private theorem shr14_lt_80_iff (v : BitVec 64) : (v >>> 14) < 0x80#64 ↔ v.toNat < 2097152 := by
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change v.toNat / 16384 < 128 ↔ v.toNat < 2097152; omega
private theorem shr_lt_80_iff_next_zero (v : BitVec 64) (k : Nat) : (v >>> k) < 0x80#64 ↔ (v >>> (k + 7)) = 0#64 := by
  have h128 : (0x80#64 : BitVec 64).toNat = 128 := rfl
  have hdiv : (v >>> (k + 7)).toNat = (v >>> k).toNat / 128 := by simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.div_div_eq_div_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.lt_def, h128] at h; rw [hdiv]; exact Nat.div_eq_of_lt h
  · have ht := congrArg BitVec.toNat h; rw [hdiv] at ht; rw [BitVec.lt_def, h128]; generalize (v >>> k).toNat = q at ht ⊢; change q / 128 = 0 at ht; omega
private theorem shr56_lt_80_iff_msb_false (v : BitVec 64) : (v >>> 56) < 0x80#64 ↔ v.getLsbD 63 = false := by
  have hv := v.isLt; have h128 : (0x80#64 : BitVec 64).toNat = 128 := rfl
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h128, BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat]
  change v.toNat / 2 ^ 56 < 128 ↔ v.toNat.testBit 63 = false
  by_cases hlt : v.toNat < 2 ^ 63
  · rw [Nat.testBit_lt_two_pow hlt]; simp; omega
  · have hdiv : v.toNat / 2 ^ 63 = 1 := by omega
    have htb : v.toNat.testBit 63 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    rw [htb]; simp; omega
private theorem shr63_of_msb_true (v : BitVec 64) (hmsb : v.getLsbD 63 = true) : v >>> 63 = 1#64 := by
  have hv := v.isLt
  have hge : 2 ^ 63 ≤ v.toNat := by
    by_contra hlt; have hf : v.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat] at hmsb; rw [hmsb] at hf; cases hf
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change v.toNat / 2 ^ 63 = 1; omega
private theorem loop_term {f : Nat} {a : BitVec 64} (h : a < 0x80#64) : encodeVarintLoop (f + 1) a = [(a &&& 0x7f#64).truncate 8] := by simp [encodeVarintLoop, h]
private theorem loop_step {f : Nat} {a : BitVec 64} (h : ¬ a < 0x80#64) :
    encodeVarintLoop (f + 1) a = (0x80#8 ||| ((a &&& 0x7f#64).truncate 8)) :: encodeVarintLoop f (a >>> 7) := by simp [encodeVarintLoop, h]
private theorem mallocPhys_le_step {req maxReq : Nat} (hle : req ≤ maxReq) : mallocPhysCost req ≤ varintStepPhys maxReq := by
  unfold mallocPhysCost varintStepPhys; by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · simp only [hlt, ↓reduceIte]; refine Nat.le_trans ?_ (Nat.le_max_right _ _); unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
private theorem mallocSlots_le_36 (req : Nat) : mallocSlotsCost req ≤ 36 := by unfold mallocSlotsCost; split <;> omega
private theorem reallocSlots_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by unfold reallocSlotsCost mallocSlotsCost; split <;> omega
private theorem bv_add_ofNat_eq {n k : Nat} (_h : n + k < 2 ^ 64) : BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
private theorem uninit_split_1 (bufPtr : BitVec 64) (used cap : Nat) (hlt : used < cap) (hcap : cap < 2 ^ 63) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) 1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (used + 1)) (cap - (used + 1))) := by
  have hsub : cap - used = 1 + (cap - (used + 1)) := by omega
  rw [hsub, ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_ofNat_eq (by omega)]
private theorem store_byte_merge (bufPtr : BitVec 64) (cur : List (BitVec 8)) (b : BitVec 8)
    (hbd : bufPtr.toNat + (cur.length + 1) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full cur ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 cur.length) .full b) = ptsTo bufPtr .full (cur ++ [b]) :=
  (ptsTo_append (by simp; omega : cur.length + [b].length ≤ 2 ^ 64)).symm
private theorem bv64_ne_true_lt {n cap : Nat} (hle : n ≤ cap) (ht : (BitVec.ofNat 64 n == BitVec.ofNat 64 cap) = false) : n < cap := by
  by_contra hge; have heq : n = cap := by omega
  subst heq; simp at ht
private theorem bv64_ne_false_eq {n cap : Nat} (hle : n ≤ cap) (hcap : cap < 2 ^ 63) (hf : (BitVec.ofNat 64 n == BitVec.ofNat 64 cap) = true) : n = cap := by
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp hf)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht

/-! ## 3. Unified `EncodeMode` & Single `LowIR` Proof for `spqrEncodeVarintIR` -/

private structure EncodeMode (callees : CalleeEnv) (vecPtr val : BitVec 64) (bs : List (BitVec 8)) (post : List Val → SepProp) where
  Extra : BitVec 64 → Nat → Type
  extraProp : (bufPtr : BitVec 64) → (cap : Nat) → Extra bufPtr cap → SepProp
  inv : (bufPtr : BitVec 64) → (cap : Nat) → Extra bufPtr cap → List (BitVec 8) → Prop
  inv_le : ∀ {bp cap e cur}, inv bp cap e cur → cur.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64
  inv_push : ∀ {bp cap e cur b}, inv bp cap e cur → cur.length < cap → inv bp cap e (cur ++ [b])
  finish : ∀ {bp cap e cur r0}, inv bp cap e cur → cur = encodeVarint val bs → 0 < cap →
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
      ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 cur.length) (cap - cur.length) ∗ extraProp bp cap e) ⊢
    post [.i64 r0]
  grow : ∀ {bp cap e cur ab} {vs : List Val} {k : List Val → SepProp → Prop},
    inv bp cap e cur → cur.length = cap → cur.length < (encodeVarint val bs).length →
    (∀ bp' cap' e' r0, inv bp' cap' e' cur → cur.length < cap' →
      k (.i64 r0 :: .i64 vecPtr :: vs)
        (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap') ∗ ptsToU64 (vecPtr + 8#64) .full bp' ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
          (if cap' = 0 then emp else ptsTo bp' .full cur ∗ ptsToUninit (bp' + BitVec.ofNat 64 cur.length) (cap' - cur.length)) ∗
          extraProp bp' cap' e')) →
    wpOps callees ab [.call 0 [0] 1] (.i64 vecPtr :: vs)
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
        (if cap = 0 then emp else ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 cur.length) (cap - cur.length)) ∗
        extraProp bp cap e) k

private def EncodeMode.vecMem {callees vecPtr val bs post} (M : EncodeMode callees vecPtr val bs post)
    (bp : BitVec 64) (cap : Nat) (e : M.Extra bp cap) (cur : List (BitVec 8)) : SepProp :=
  ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
  ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
  (if cap = 0 then emp else ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 cur.length) (cap - cur.length)) ∗
  M.extraProp bp cap e

private theorem vecMem_push {callees vecPtr val bs post} (M : EncodeMode callees vecPtr val bs post)
    {bp : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {b : BitVec 8}
    (hinv : M.inv bp cap e cur) (hlt : cur.length < cap) :
    (ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (cur.length + 1)) ∗
      ptsToU8 (bp + BitVec.ofNat 64 cur.length) .full b ∗
      ptsToU64 (vecPtr + 8#64) .full bp ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 (cur.length + 1)) (cap - (cur.length + 1)) ∗
      M.extraProp bp cap e) ⊢ M.vecMem bp cap e (cur ++ [b]) := by
  obtain ⟨_, _, _, hbd⟩ := M.inv_le hinv
  unfold EncodeMode.vecMem; simp only [show cap ≠ 0 by omega, ↓reduceIte, List.length_append, List.length_singleton]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (cur.length + 1)) ∗
    ((ptsTo bp .full cur ∗ ptsToU8 (bp + BitVec.ofNat 64 cur.length) .full b) ∗
      ptsToUninit (bp + BitVec.ofNat 64 (cur.length + 1)) (cap - (cur.length + 1))) ∗
    M.extraProp bp cap e) ?_
  rw [store_byte_merge bp cur b (by omega)]; exact Entails.rfl

local macro "ir_blk" : tactic =>
  `(tactic| (
    refine IRReaches.step rfl ?_
    dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append,
      spqrEncodeVarint_ir_0, spqrEncodeVarint_ir_1, spqrEncodeVarint_ir_2, spqrEncodeVarint_ir_3,
      spqrEncodeVarint_ir_4, spqrEncodeVarint_ir_5, spqrEncodeVarint_ir_6, spqrEncodeVarint_ir_7,
      spqrEncodeVarint_ir_8, spqrEncodeVarint_ir_9, spqrEncodeVarint_ir_10, spqrEncodeVarint_ir_11,
      spqrEncodeVarint_ir_12, spqrEncodeVarint_ir_13, spqrEncodeVarint_ir_14, spqrEncodeVarint_ir_15,
      spqrEncodeVarint_ir_16, spqrEncodeVarint_ir_17, spqrEncodeVarint_ir_18, spqrEncodeVarint_ir_19,
      spqrEncodeVarint_ir_20, spqrEncodeVarint_ir_21, spqrEncodeVarint_ir_22, spqrEncodeVarint_ir_23,
      spqrEncodeVarint_ir_24, spqrEncodeVarint_ir_25, spqrEncodeVarint_ir_26, spqrEncodeVarint_ir_27,
      spqrEncodeVarint_ir_28, spqrEncodeVarint_ir_29, spqrEncodeVarint_ir_30, spqrEncodeVarint_ir_31,
      spqrEncodeVarint_ir_32, spqrEncodeVarint_ir_33, spqrEncodeVarint_ir_34, spqrEncodeVarint_ir_35,
      spqrEncodeVarint_ir_36, spqrEncodeVarint_ir_37, spqrEncodeVarint_ir_38, spqrEncodeVarint_ir_39,
      spqrEncodeVarint_ir_40, spqrEncodeVarint_ir_41]
    ir_pure))

private theorem enc_blk28 {callees vecPtr val bs post ab} (M : EncodeMode callees vecPtr val bs post)
    {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (hlt : cur.length < cap)
    (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    IRReaches spqrEncodeVarintIR callees ab post 28
      [.i64 vecPtr, .i64 (BitVec.ofNat 64 cur.length), .i64 byteVal, .i64 dummy] (M.vecMem bp cap e cur) := by
  obtain ⟨_, hcap63, _, hbd⟩ := M.inv_le hinv
  have hinv' := M.inv_push (b := bLast) hinv hlt
  have hlen' : (cur ++ [bLast]).length = cur.length + 1 := by simp
  unfold EncodeMode.vecMem; simp only [show cap ≠ 0 by omega, ↓reduceIte]
  rw [uninit_split_1 bp cur.length cap hlt hcap63]
  ir_blk; ir_steps; ir_ret; rw [hb, bv_add_ofNat_eq (by omega)]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (cur.length + 1)) ∗
    (ptsTo bp .full cur ∗ ptsToU8 (bp + BitVec.ofNat 64 cur.length) .full bLast) ∗
    ptsToUninit (bp + BitVec.ofNat 64 (cur.length + 1)) (cap - (cur.length + 1)) ∗ M.extraProp bp cap e) ?_
  rw [store_byte_merge bp cur bLast (by omega), ← hlen']; exact M.finish hinv' henc.symm (by omega)

private theorem enc_blk27 {callees vecPtr val bs post ab} (M : EncodeMode callees vecPtr val bs post)
    {bp byteVal : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (heq : cur.length = cap)
    (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    IRReaches spqrEncodeVarintIR callees ab post 27
      [.i64 vecPtr, .i64 (BitVec.ofNat 64 cur.length), .i64 byteVal] (M.vecMem bp cap e cur) := by
  unfold EncodeMode.vecMem; ir_blk
  exact M.grow hinv heq (by rw [henc]; simp) fun bp' cap' e' r0 hinv' hlt' => by
    dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet]; exact enc_blk28 M hinv' hlt' hb henc

private theorem enc_blk21 {callees vecPtr val bs post ab} (M : EncodeMode callees vecPtr val bs post)
    {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    IRReaches spqrEncodeVarintIR callees ab post 21
      [.i64 byteVal, .i64 vecPtr, .i64 (BitVec.ofNat 64 cur.length), .i64 dummy] (M.vecMem bp cap e cur) := by
  obtain ⟨hle, hcap63, _, _⟩ := M.inv_le hinv
  have hb' : ((byteVal.truncate 32).zeroExtend 64).truncate 8 = bLast := by simpa using hb
  unfold EncodeMode.vecMem; ir_blk; ir_steps; ir_branch_bv hne
  · exact enc_blk28 M hinv (bv64_ne_true_lt hle (by simpa using hne)) hb' henc
  · ir_blk; exact enc_blk27 M hinv (bv64_ne_false_eq hle hcap63 (by simpa using hne)) hb' henc

private theorem enc_blk26 {callees vecPtr val bs post ab} (M : EncodeMode callees vecPtr val bs post)
    {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    IRReaches spqrEncodeVarintIR callees ab post 26
      [.i64 byteVal, .i64 vecPtr, .i64 (BitVec.ofNat 64 cur.length), .i64 dummy] (M.vecMem bp cap e cur) := by
  obtain ⟨hle, hcap63, _, _⟩ := M.inv_le hinv
  have hb' : ((byteVal.truncate 32).zeroExtend 64).truncate 8 = bLast := by simpa using hb
  unfold EncodeMode.vecMem; ir_blk; ir_steps; ir_branch_bv hne
  · exact enc_blk28 M hinv (bv64_ne_true_lt hle (by simpa using hne)) hb' henc
  · exact enc_blk27 M hinv (bv64_ne_false_eq hle hcap63 (by simpa using hne)) hb' henc

set_option hygiene false in
local macro "enc_term_check" hinv:ident hb:term "," henc:term : tactic =>
  `(tactic| (
    obtain ⟨hle_t, hcap63_t, _, _⟩ := M.inv_le $hinv
    ir_blk; ir_steps; ir_branch_bv hne_t
    · exact IRReaches.conseq (by unfold EncodeMode.vecMem; sep_perm) (enc_blk28 M $hinv (bv64_ne_true_lt hle_t (by simpa using hne_t)) $hb $henc)
    · ir_blk; exact IRReaches.conseq (by unfold EncodeMode.vecMem; sep_perm) (enc_blk27 M $hinv (bv64_ne_false_eq hle_t hcap63_t (by simpa using hne_t)) $hb $henc)))

set_option hygiene false in
local macro "enc_cont_grow" hinv:ident hlt_enc:term : tactic =>
  `(tactic| (
    obtain ⟨hle_g, hcap63_g, _, _⟩ := M.inv_le $hinv
    try unfold EncodeMode.vecMem
    ir_blk; ir_steps; ir_branch_bv hne_g
    · exact IRReaches.conseq (by unfold EncodeMode.vecMem; sep_perm) (hstore _ _ _ _ $hinv (bv64_ne_true_lt hle_g (by simpa using hne_g)))
    · ir_blk; exact VDec.IR.wpOps.conseq (by sep_perm)
        (M.grow $hinv (bv64_ne_false_eq hle_g hcap63_g (by simpa using hne_g)) $hlt_enc fun bp' cap' e' r0 hinv' hlt' => by
          dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet]; exact hstore bp' cap' e' r0 hinv' hlt')))

set_option hygiene false in
local macro "enc_do_store" cPrev:term:max hinv:ident hlt:ident bTerm:term "," rwByte:term "," kOff:term "," cNext:ident hcNext:ident hinvNext:ident hmemNext:ident : tactic =>
  `(tactic| (
    obtain ⟨_, hcap63_s, _, _⟩ := M.inv_le $hinv
    let $cNext := $cPrev ++ [$bTerm]
    have $hcNext : ($cNext).length = bs.length + $kOff := by change ($cPrev ++ [$bTerm]).length = _; rw [List.length_append, List.length_singleton]; try omega
    have $hinvNext : M.inv bp cap e $cNext := M.inv_push (b := $bTerm) $hinv $hlt
    unfold EncodeMode.vecMem; simp only [show cap ≠ 0 by omega, ↓reduceIte]
    rw [uninit_split_1 bp ($cPrev).length cap $hlt hcap63_s]
    ir_blk; ir_steps; rw [$rwByte:term, bv_add_ofNat_eq (by omega)]
    try rw [show bs.length + $kOff = ($cPrev).length + 1 by omega]
    have $hmemNext := vecMem_push M (b := $bTerm) $hinv $hlt))

private theorem encode_varint_blk23 {callees vecPtr val bs post ab} (M : EncodeMode callees vecPtr val bs post)
    {bp xD0 : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)}
    (hinv : M.inv bp cap e cur) (hcurLen : cur.length = bs.length + 4)
    (henc5 : encodeVarint val bs = cur ++ ((0x80#8 ||| (((val >>> 28) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 5 (val >>> 35))) :
    IRReaches spqrEncodeVarintIR callees ab post 23
      [.i64 vecPtr, .i64 (val >>> 28), .i64 (BitVec.ofNat 64 (bs.length + 4)),
       .i64 val, .i64 (BitVec.ofNat 64 bs.length), .i64 (val >>> 35), .i64 xD0] (M.vecMem bp cap e cur) := by
  have hlt_e5 : cur.length < (encodeVarint val bs).length := by rw [henc5, List.length_append, List.length_cons]; omega
  suffices hstore : ∀ bp cap e xD, M.inv bp cap e cur → cur.length < cap →
      IRReaches spqrEncodeVarintIR callees ab post 25 [.i64 vecPtr, .i64 val, .i64 (BitVec.ofNat 64 cur.length),
        .i64 (((val >>> 28).truncate 32 ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 (val >>> 35), .i64 xD] (M.vecMem bp cap e cur) by
    rw [← hcurLen]; enc_cont_grow hinv hlt_e5
  intro bp cap e xD hinv hlt
  enc_do_store cur hinv hlt (0x80#8 ||| (((val >>> 28) &&& 0x7f#64).truncate 8)), (cont_byte_eq (val >>> 28)), 5, c5 hc5 hinv5 hmem5
  ir_branch_bv hbr5
  · have hnlt5 : ¬ (val >>> 35) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 35).mp (by simpa using hbr5)
    have henc6 : encodeVarint val bs = c5 ++ ((0x80#8 ||| (((val >>> 35) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 4 (val >>> 42)) := by
      rw [henc5, loop_step hnlt5, bv_shr_shr val 35 7]; simp [c5]
    have hlt_e6 : c5.length < (encodeVarint val bs).length := by rw [henc6]; simp only [List.length_append, List.length_cons]; omega
    refine IRReaches.conseq (Entails.trans (by sep_perm) hmem5) ?_; rw [show cur.length + 1 = c5.length by simp [c5]]
    suffices hstore : ∀ bp cap e xD, M.inv bp cap e c5 → c5.length < cap →
        IRReaches spqrEncodeVarintIR callees ab post 31 [.i64 vecPtr, .i64 val, .i64 (BitVec.ofNat 64 c5.length),
          .i64 (((val >>> 35).truncate 32 ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 (val >>> 42), .i64 xD] (M.vecMem bp cap e c5) by
      enc_cont_grow hinv5 hlt_e6
    intro bp cap e xD hinv5 hlt5
    enc_do_store c5 hinv5 hlt5 (0x80#8 ||| (((val >>> 35) &&& 0x7f#64).truncate 8)), (cont_byte_eq (val >>> 35)), 6, c6 hc6 hinv6 hmem6
    ir_branch_bv hbr6
    · have hlt6 : (val >>> 42) < 0x80#64 := (shr_lt_80_iff_next_zero val 42).mpr (by simpa using hbr6)
      refine IRReaches.conseq (Entails.trans (by sep_perm) hmem6) ?_; rw [show c5.length + 1 = c6.length by simp [c6]]
      exact enc_blk21 M hinv6 (term_byte_eq _ hlt6) (by rw [henc6, loop_term hlt6]; simp [c6])
    · have hnlt6 : ¬ (val >>> 42) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 42).mp (by simpa using hbr6)
      have henc7 : encodeVarint val bs = c6 ++ ((0x80#8 ||| (((val >>> 42) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 3 (val >>> 49)) := by
        rw [henc6, loop_step hnlt6, bv_shr_shr val 42 7]; simp [c6]
      have hlt_e7 : c6.length < (encodeVarint val bs).length := by rw [henc7]; simp only [List.length_append, List.length_cons]; omega
      refine IRReaches.conseq (Entails.trans (by sep_perm) hmem6) ?_; rw [show c5.length + 1 = c6.length by simp [c6]]
      suffices hstore : ∀ bp cap e xD, M.inv bp cap e c6 → c6.length < cap →
          IRReaches spqrEncodeVarintIR callees ab post 34 [.i64 vecPtr, .i64 val, .i64 (BitVec.ofNat 64 c6.length),
            .i64 (((val >>> 42).truncate 32 ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 (val >>> 49), .i64 xD] (M.vecMem bp cap e c6) by
        enc_cont_grow hinv6 hlt_e7
      intro bp cap e xD hinv6 hlt6
      enc_do_store c6 hinv6 hlt6 (0x80#8 ||| (((val >>> 42) &&& 0x7f#64).truncate 8)), (cont_byte_eq (val >>> 42)), 7, c7 hc7 hinv7 hmem7
      ir_branch_bv hbr7
      · have hlt7 : (val >>> 49) < 0x80#64 := (shr_lt_80_iff_next_zero val 49).mpr (by simpa using hbr7)
        refine IRReaches.conseq (Entails.trans (by sep_perm) hmem7) ?_; rw [show c6.length + 1 = c7.length by simp [c7]]
        exact enc_blk26 M hinv7 (term_byte_eq _ hlt7) (by rw [henc7, loop_term hlt7]; simp [c7])
      · have hnlt7 : ¬ (val >>> 49) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 49).mp (by simpa using hbr7)
        have henc8 : encodeVarint val bs = c7 ++ ((0x80#8 ||| (((val >>> 49) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 2 (val >>> 56)) := by
          rw [henc7, loop_step hnlt7, bv_shr_shr val 49 7]; simp [c7]
        have hlt_e8 : c7.length < (encodeVarint val bs).length := by rw [henc8]; simp only [List.length_append, List.length_cons]; omega
        refine IRReaches.conseq (Entails.trans (by sep_perm) hmem7) ?_; rw [show c6.length + 1 = c7.length by simp [c7]]
        suffices hstore : ∀ bp cap e xD, M.inv bp cap e c7 → c7.length < cap →
            IRReaches spqrEncodeVarintIR callees ab post 37 [.i64 vecPtr, .i64 (BitVec.ofNat 64 c7.length),
              .i64 (((val >>> 49).truncate 32 ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 val, .i64 (val >>> 56), .i64 xD] (M.vecMem bp cap e c7) by
          enc_cont_grow hinv7 hlt_e8
        intro bp cap e xD hinv7 hlt7
        enc_do_store c7 hinv7 hlt7 (0x80#8 ||| (((val >>> 49) &&& 0x7f#64).truncate 8)), (cont_byte_eq (val >>> 49)), 8, c8 hc8 hinv8 hmem8
        ir_branch_bv hbr8
        · have hlt8 : (val >>> 56) < 0x80#64 := (shr56_lt_80_iff_msb_false val).mpr (by simpa using hbr8)
          refine IRReaches.conseq (Entails.trans (by sep_perm) hmem8) ?_; rw [show c7.length + 1 = c8.length by simp [c8]]
          exact enc_blk21 M hinv8 (term_byte_eq _ hlt8) (by rw [henc8, loop_term hlt8]; simp [c8])
        · have hmsb : val.getLsbD 63 = true := by simpa using hbr8
          have hnlt8 : ¬ (val >>> 56) < 0x80#64 := by intro h; have hf := (shr56_lt_80_iff_msb_false val).mp h; rw [hmsb] at hf; cases hf
          have henc9 : encodeVarint val bs = c8 ++ [0x80#8 ||| (((val >>> 56) &&& 0x7f#64).truncate 8), 1#8] := by
            rw [henc8, loop_step hnlt8, bv_shr_shr val 56 7, shr63_of_msb_true val hmsb, loop_term (by decide : (1#64 : BitVec 64) < 0x80#64)]; simp [c8]
          refine IRReaches.conseq (Entails.trans (by sep_perm) hmem8) ?_; rw [show c7.length + 1 = c8.length by simp [c8]]
          suffices hstore : ∀ bp cap e xD, M.inv bp cap e c8 → c8.length < cap →
              IRReaches spqrEncodeVarintIR callees ab post 40 [.i64 vecPtr, .i64 (BitVec.ofNat 64 c8.length), .i64 (val >>> 56),
                .i64 (BitVec.ofNat 64 bs.length), .i64 xD] (M.vecMem bp cap e c8) by
            enc_cont_grow hinv8 (by rw [henc9]; simp only [List.length_append, List.length_cons]; omega)
          intro bp cap e xD hinv8 hlt8
          enc_do_store c8 hinv8 hlt8 (0x80#8 ||| (((val >>> 56) &&& 0x7f#64).truncate 8)), (byte9_msb_true_eq val hmsb), 9, c9 hc9 hinv9 hmem9
          have henc9' : encodeVarint val bs = c9 ++ [1#8] := by rw [henc9]; simp [c9]
          ir_branch_bv hne9
          · refine IRReaches.conseq (Entails.trans (by sep_perm) hmem9) ?_; rw [show c8.length + 1 = c9.length by simp [c9]] at hne9 ⊢
            exact enc_blk28 M hinv9 (bv64_ne_true_lt (by omega) (by simpa using hne9)) (by decide) henc9'
          · refine IRReaches.conseq (Entails.trans (by sep_perm) hmem9) ?_; rw [show c8.length + 1 = c9.length by simp [c9]] at hne9 ⊢; ir_blk
            exact enc_blk27 M hinv9 (bv64_ne_false_eq (by omega) hcap63_s (by simpa using hne9)) (by decide) henc9'
  · have hlt5 : (val >>> 35) < 0x80#64 := (shr_lt_80_iff_next_zero val 35).mpr (by simpa using hbr5)
    refine IRReaches.conseq (Entails.trans (by sep_perm) hmem5) ?_; rw [show cur.length + 1 = c5.length by simp [c5]]
    exact enc_blk26 M hinv5 (term_byte_eq _ hlt5) (by rw [henc5, loop_term hlt5]; simp [c5])

private theorem encode_varint_ir_main {callees vecPtr val bs post ab} (M : EncodeMode callees vecPtr val bs post)
    {bp : BitVec 64} {cap : Nat} {e : M.Extra bp cap} (hinv : M.inv bp cap e bs) :
    IRReaches spqrEncodeVarintIR callees ab post 0 [.i64 val, .i64 vecPtr] (M.vecMem bp cap e bs) := by
  have henc0_def : encodeVarint val bs = bs ++ encodeVarintLoop 10 val := rfl
  unfold EncodeMode.vecMem; ir_blk; ir_steps; ir_branch_bv hbr0
  · have hnlt0 : ¬ val < 0x80#64 := by
      have h := of_decide_eq_true hbr0; rw [show (128#64 : BitVec 64).toNat = 128 from rfl] at h; rw [BitVec.lt_def]; change ¬ val.toNat < 128; omega
    have henc1 : encodeVarint val bs = bs ++ ((0x80#8 ||| ((val &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 9 (val >>> 7)) := by rw [henc0_def, loop_step hnlt0]
    have hlt_e1 : bs.length < (encodeVarint val bs).length := by rw [henc1, List.length_append, List.length_cons]; omega
    suffices hstore : ∀ bp cap e xD, M.inv bp cap e bs → bs.length < cap →
        IRReaches spqrEncodeVarintIR callees ab post 5 [.i64 vecPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 val,
          .i64 ((val.truncate 32 ||| 0xffffff80#32).zeroExtend 64), .i64 xD] (M.vecMem bp cap e bs) by
      enc_cont_grow hinv hlt_e1
    intro bp cap e xD hinv hlt
    enc_do_store bs hinv hlt (0x80#8 ||| ((val &&& 0x7f#64).truncate 8)), (cont_byte_eq val), 1, c1 hc1 hinv1 hmem1
    ir_branch_bv hbr1
    · have hnlt1 : ¬ (val >>> 7) < 0x80#64 := mt (shr7_lt_80_iff val).mp (by
        have h := of_decide_eq_true hbr1; rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl] at h; omega)
      have henc2 : encodeVarint val bs = c1 ++ ((0x80#8 ||| (((val >>> 7) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 8 (val >>> 14)) := by
        rw [henc1, loop_step hnlt1, bv_shr_shr val 7 7]; simp [c1]
      have hlt_e2 : c1.length < (encodeVarint val bs).length := by rw [henc2]; simp only [List.length_append, List.length_cons]; omega
      refine IRReaches.conseq (Entails.trans (by sep_perm) hmem1) ?_; rw [← hc1]
      suffices hstore : ∀ bp cap e xD, M.inv bp cap e c1 → c1.length < cap →
          IRReaches spqrEncodeVarintIR callees ab post 10 [.i64 vecPtr, .i64 val, .i64 (BitVec.ofNat 64 c1.length),
            .i64 (((val.truncate 32 >>> 7) ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 xD] (M.vecMem bp cap e c1) by
        enc_cont_grow hinv1 hlt_e2
      intro bp cap e xD hinv1 hlt1
      enc_do_store c1 hinv1 hlt1 (0x80#8 ||| (((val >>> 7) &&& 0x7f#64).truncate 8)), (cont_shr32_eq val 7 (by decide)), 2, c2 hc2 hinv2 hmem2
      ir_branch_bv hbr2
      · have hnlt2 : ¬ (val >>> 14) < 0x80#64 := mt (shr14_lt_80_iff val).mp (by
          have h := of_decide_eq_true hbr2; rw [show (2097152#64 : BitVec 64).toNat = 2097152 from rfl] at h; omega)
        have henc3 : encodeVarint val bs = c2 ++ ((0x80#8 ||| (((val >>> 14) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 7 (val >>> 21)) := by
          rw [henc2, loop_step hnlt2, bv_shr_shr val 14 7]; simp [c2]
        have hlt_e3 : c2.length < (encodeVarint val bs).length := by rw [henc3]; simp only [List.length_append, List.length_cons]; omega
        refine IRReaches.conseq (Entails.trans (by sep_perm) hmem2) ?_; rw [show c1.length + 1 = c2.length by simp [c2]]
        suffices hstore : ∀ bp cap e xD, M.inv bp cap e c2 → c2.length < cap →
            IRReaches spqrEncodeVarintIR callees ab post 15 [.i64 vecPtr, .i64 val, .i64 (BitVec.ofNat 64 c2.length),
              .i64 (((val.truncate 32 >>> 14) ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 xD] (M.vecMem bp cap e c2) by
          enc_cont_grow hinv2 hlt_e3
        intro bp cap e xD hinv2 hlt2
        enc_do_store c2 hinv2 hlt2 (0x80#8 ||| (((val >>> 14) &&& 0x7f#64).truncate 8)), (cont_shr32_eq val 14 (by decide)), 3, c3 hc3 hinv3 hmem3
        ir_branch_bv hbr3
        · have hnlt3 : ¬ (val >>> 21) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 21).mp (by simpa using hbr3)
          have henc4 : encodeVarint val bs = c3 ++ ((0x80#8 ||| (((val >>> 21) &&& 0x7f#64).truncate 8)) :: encodeVarintLoop 6 (val >>> 28)) := by
            rw [henc3, loop_step hnlt3, bv_shr_shr val 21 7]; simp [c3]
          have hlt_e4 : c3.length < (encodeVarint val bs).length := by rw [henc4]; simp only [List.length_append, List.length_cons]; omega
          refine IRReaches.conseq (Entails.trans (by sep_perm) hmem3) ?_; rw [show c2.length + 1 = c3.length by simp [c3]]
          suffices hstore : ∀ bp cap e xD, M.inv bp cap e c3 → c3.length < cap →
              IRReaches spqrEncodeVarintIR callees ab post 20 [.i64 vecPtr, .i64 val, .i64 (BitVec.ofNat 64 c3.length),
                .i64 (((val.truncate 32 >>> 21) ||| 0xffffff80#32).zeroExtend 64), .i64 (BitVec.ofNat 64 bs.length), .i64 (val >>> 28), .i64 xD] (M.vecMem bp cap e c3) by
            enc_cont_grow hinv3 hlt_e4
          intro bp cap e xD hinv3 hlt3
          enc_do_store c3 hinv3 hlt3 (0x80#8 ||| (((val >>> 21) &&& 0x7f#64).truncate 8)), (cont_shr32_eq val 21 (by decide)), 4, c4 hc4 hinv4 hmem4
          ir_branch_bv hbr4
          · have hnlt4 : ¬ (val >>> 28) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 28).mp (by simpa using hbr4)
            refine IRReaches.conseq (Entails.trans (by sep_perm) hmem4) ?_; rw [show c3.length + 1 = bs.length + 4 by omega]
            exact encode_varint_blk23 M hinv4 hc4 (by rw [henc4, loop_step hnlt4, bv_shr_shr val 28 7]; simp)
          · have hlt4 : (val >>> 28) < 0x80#64 := (shr_lt_80_iff_next_zero val 28).mpr (by simpa using hbr4)
            refine IRReaches.conseq (Entails.trans (by sep_perm) hmem4) ?_; rw [show c3.length + 1 = c4.length by simp [c4]]
            exact enc_blk21 M hinv4 (term_byte_eq _ hlt4) (by rw [henc4, loop_term hlt4]; simp [c4])
        · have hlt3 : (val >>> 21) < 0x80#64 := (shr_lt_80_iff_next_zero val 21).mpr (by simpa using hbr3)
          refine IRReaches.conseq (Entails.trans (by sep_perm) hmem3) ?_; rw [show c2.length + 1 = c3.length by simp [c3]]; unfold EncodeMode.vecMem
          enc_term_check hinv3 (term_byte_eq _ hlt3), (by rw [henc3, loop_term hlt3]; simp [c3])
      · have hlt2 : (val >>> 14) < 0x80#64 := (shr14_lt_80_iff val).mpr (by
          have h := of_decide_eq_false hbr2; rw [show (2097152#64 : BitVec 64).toNat = 2097152 from rfl] at h; omega)
        refine IRReaches.conseq (Entails.trans (by sep_perm) hmem2) ?_; rw [show c1.length + 1 = c2.length by simp [c2]]; unfold EncodeMode.vecMem
        enc_term_check hinv2 (term_byte_eq _ hlt2), (by rw [henc2, loop_term hlt2]; simp [c2])
    · have hlt1 : (val >>> 7) < 0x80#64 := (shr7_lt_80_iff val).mpr (by
        have h := of_decide_eq_false hbr1; rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl] at h; omega)
      refine IRReaches.conseq (Entails.trans (by sep_perm) hmem1) ?_; rw [← hc1]; unfold EncodeMode.vecMem
      enc_term_check hinv1 (term_byte_eq _ hlt1), (by rw [henc1, loop_term hlt1]; simp [c1])
  · have hlt0 : val < 0x80#64 := by
      have h := of_decide_eq_false hbr0; rw [show (128#64 : BitVec 64).toNat = 128 from rfl] at h; rw [BitVec.lt_def]; change val.toNat < 128; omega
    enc_term_check hinv (term_byte_eq val hlt0), (by rw [henc0_def, loop_term hlt0])

/-! ## 4. Contract 1: Pre-Reserved Fast Path (`spqr_encode_varint_reserve_atom_ok`) -/

private theorem spqrEncodeVarint_frameSize : spqrEncodeVarintHints.layout.frameSize = 80 := rfl
private theorem spqrEncodeVarint_maxCalleeStack : spqrEncodeVarintHints.layout.maxCalleeStack = 0 := rfl
private theorem spqrEncodeVarint_retRegs : spqrEncodeVarintHints.retRegs = abiRetRegs 1 := rfl

/-- Verification of `spqr::encode_varint` (`spqrEncodeVarintReserveSpec`) on a pre-reserved buffer. -/
theorem spqr_encode_varint_reserve_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr spqrEncodeVarintAtom.id) ctx (spqrEncodeVarintReserveSpec val vecPtr bufPtr cap bs) := by
  refine liftFnAtom_abi_sound spqrEncodeVarintAtom spqrEncodeVarintMachCFG spqrEncodeVarintHints spqrEncodeVarintIR
    (calleeEnvEmpty pl spqrEncodeVarintMachCFG.symSigs) (spqrEncodeVarintReserveSpec val vecPtr bufPtr cap bs) 2 1
    hcode spqrEncodeVarint_decompiled spqrEncodeVarint_all64 rfl rfl spqrEncodeVarint_retRegs
    (by dsimp [spqrEncodeVarintReserveSpec]; rw [spqrEncodeVarint_frameSize, spqrEncodeVarint_maxCalleeStack])
    { pre_eq := fun _ => rfl, post_eq := fun _ _ => rfl } calleeAbiEnv_empty ?_
  apply irFnOk_abi2; intro ab a0 a1; apply irReaches_noAllocas rfl; dsimp only [spqrEncodeVarintReserveSpec, SpqrMsgVecCapOwn]
  refine IRReaches.conseq (by sep_perm : _ ⊢
    ⌜a0 = val ∧ a1 = vecPtr ∧ (encodeVarint val bs).length ≤ cap⌝ ∗
    (⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))))) ?_
  refine IRReaches.pure_left fun ⟨ha0, ha1, hfit⟩ => IRReaches.pure_left fun ⟨hvec24, hle0, hcap63, hbufNe, hbufBd⟩ => ?_
  subst a0; subst a1
  let M : EncodeMode (calleeEnvEmpty pl spqrEncodeVarintMachCFG.symSigs) vecPtr val bs
      (fun rv => VDec.Lift.abiCallPost (spqrEncodeVarintReserveSpec val vecPtr bufPtr cap bs) [.i64 val, .i64 vecPtr] 1 rv) :=
    { Extra := fun _ _ => Unit, extraProp := fun _ _ _ => emp
      inv := fun bp c _ cur => bp = bufPtr ∧ c = cap ∧ cur.length ≤ cap
      inv_le := fun ⟨rfl, rfl, hle⟩ => ⟨hle, hcap63, hbufNe, hbufBd⟩
      inv_push := fun ⟨rfl, rfl, _⟩ hlt => ⟨rfl, rfl, by simp; omega⟩
      finish := fun {bp c _ cur _} ⟨rfl, rfl, hle⟩ henc hpos => by
        dsimp only [VDec.Lift.abiCallPost, spqrEncodeVarintReserveSpec, SpqrMsgVecCapOwn]
        rw [← henc]; simp only [show c ≠ 0 by omega, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hvec24, hle, hcap63, hbufNe, hbufBd⟩ (by sep_perm)
      grow := fun ⟨_, rfl, _⟩ heq hlt _ => False.elim (by omega) }
  exact IRReaches.conseq (by unfold EncodeMode.vecMem; dsimp [M]; sep_perm) (encode_varint_ir_main M (e := ()) ⟨rfl, rfl, hle0⟩)

/-! ## 5. Contract 2: General Dynamic-Growth `spqr::encode_varint` (`spqr_encode_varint_atom_ok`) -/

private def VarintGrowInv (oldCap n maxReq pa0 sa0 cap pa sa : Nat) : Prop :=
  let c1 := rawVecGrowOneU8Cap oldCap; let c2 := rawVecGrowOneU8Cap c1
  cap < 2 ^ 63 ∧ ((cap = oldCap ∧ pa0 = pa ∧ sa0 = sa) ∨
   (cap = c1 ∧ 1 ≤ cap ∧ varintStepPhys maxReq ≤ pa ∧ 36 ≤ sa ∧ pa0 - varintStepPhys maxReq ≤ pa ∧ sa0 - 36 ≤ sa) ∨
   (cap = c2 ∧ n + 10 ≤ cap ∧ pa0 - 2 * varintStepPhys maxReq ≤ pa ∧ sa0 - 72 ≤ sa))

private theorem grow_inv_final_bounds {oldCap n maxReq pa0 sa0 cap pa sa : Nat}
    (hinv : VarintGrowInv oldCap n maxReq pa0 sa0 cap pa sa) : pa0 - 2 * varintStepPhys maxReq ≤ pa ∧ sa0 - 72 ≤ sa := by
  rcases hinv.2 with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, hpa, hsa⟩ | ⟨_, _, hpa, hsa⟩ <;> omega

private theorem grow_inv_fresh {oldCap n maxReq pa0 sa0 pa sa : Nat} (_h4 : 4 * oldCap ≤ maxReq) (_h16 : 16 ≤ maxReq)
    (_hmax : maxReq ≤ MAX_MALLOC_REQ) (hp0 : 2 * varintStepPhys maxReq ≤ pa0) (hs0 : 72 ≤ sa0) (hn : n = 0)
    (hinv : VarintGrowInv oldCap n maxReq pa0 sa0 0 pa sa) :
    mallocPhysCost 8 ≤ pa ∧ mallocSlotsCost 8 ≤ sa ∧ VarintGrowInv oldCap n maxReq pa0 sa0 8 (pa - mallocPhysCost 8) (sa - mallocSlotsCost 8) := by
  have hm_p := mallocPhys_le_step (req := 8) (maxReq := maxReq) (by omega); have hm_s := mallocSlots_le_36 8; have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  rcases hinv.2 with ⟨h0, rfl, rfl⟩ | ⟨_, h1, _⟩ | ⟨_, h2, _⟩
  · subst h0; have hc1 : rawVecGrowOneU8Cap 0 = 8 := rfl; exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨hc1.symm, by omega, by omega, by omega, by omega, by omega⟩)⟩
  · omega
  · omega

private theorem grow_inv_realloc {oldCap n maxReq pa0 sa0 cap pa sa : Nat} (h4 : 4 * oldCap ≤ maxReq) (h16 : 16 ≤ maxReq)
    (hmax : maxReq ≤ MAX_MALLOC_REQ) (hp0 : 2 * varintStepPhys maxReq ≤ pa0) (hs0 : 72 ≤ sa0) (hle0 : n ≤ oldCap)
    (hc_pos : 0 < cap) (hlt_k : cap < n + 10) (hinv : VarintGrowInv oldCap n maxReq pa0 sa0 cap pa sa) :
    let newCap := rawVecGrowOneU8Cap cap
    newCap ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newCap ≤ pa ∧ reallocSlotsCost newCap ≤ sa ∧ cap < newCap ∧
    VarintGrowInv oldCap n maxReq pa0 sa0 newCap (pa - reallocPhysCost newCap + freePhysRefund cap) (sa - reallocSlotsCost newCap) := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  rcases hinv.2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, hpa, hsa, hpa_lo, hsa_lo⟩ | ⟨_, h10, _⟩
  · dsimp only [rawVecGrowOneU8Cap]; have hnew_le : Nat.max (2 * cap) 8 ≤ maxReq := by simp only [Nat.max_def]; split <;> omega
    have hrp : reallocPhysCost (Nat.max (2 * cap) 8) ≤ varintStepPhys maxReq := mallocPhys_le_step hnew_le
    have hrs := reallocSlots_le_36 (Nat.max (2 * cap) 8)
    exact ⟨by omega, by omega, by omega, by simp only [Nat.max_def]; split <;> omega, by omega, Or.inr (Or.inl ⟨rfl, by simp only [Nat.max_def]; split <;> omega, by omega, by omega, by omega, by omega⟩)⟩
  · dsimp only [rawVecGrowOneU8Cap] at *
    have hc1_cases : (Nat.max (2 * oldCap) 8 = 8 ∧ 2 * oldCap ≤ 8) ∨ (Nat.max (2 * oldCap) 8 = 2 * oldCap ∧ 8 < 2 * oldCap) := by simp only [Nat.max_def]; split <;> omega
    have hnew_le : Nat.max (2 * Nat.max (2 * oldCap) 8) 8 ≤ maxReq := by rcases hc1_cases with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> (rw [hc1]; simp only [Nat.max_def]; split <;> omega)
    have hrp : reallocPhysCost (Nat.max (2 * Nat.max (2 * oldCap) 8) 8) ≤ varintStepPhys maxReq := mallocPhys_le_step hnew_le
    have hrs := reallocSlots_le_36 (Nat.max (2 * Nat.max (2 * oldCap) 8) 8)
    have hgt : Nat.max (2 * oldCap) 8 < Nat.max (2 * Nat.max (2 * oldCap) 8) 8 := by rcases hc1_cases with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> (rw [hc1]; simp only [Nat.max_def]; split <;> omega)
    have h10' : n + 10 ≤ Nat.max (2 * Nat.max (2 * oldCap) 8) 8 := by rcases hc1_cases with ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> (rw [hc1]; simp only [Nat.max_def]; split <;> omega)
    exact ⟨by omega, by omega, by omega, hgt, by omega, Or.inr (Or.inr ⟨rfl, h10', by omega, by omega⟩)⟩
  · omega

private def encodeVarintCallees (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (growStackNeed : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrEncodeVarintMachCFG.symSigs [
    fun s =>
      (∃ oldPtr phys slots, s = abiCallSpec 1 1 (rawVecGrowOneU8FreshSpec heap block vecPtr oldPtr phys slots growStackNeed)) ∨
      (∃ oldPtr oldCap0 curBs phys slots, s = abiCallSpec 1 1 (rawVecGrowOneU8ReallocSpec heap block vecPtr oldPtr oldCap0 curBs phys slots growStackNeed))
  ]

private theorem spqrEncodeVarintAtom_reloc_offs :
    ∀ r ∈ spqrEncodeVarintAtom.relocs,
      r.offset = 0x54 ∨ r.offset = 0x9c ∨ r.offset = 0xe4 ∨ r.offset = 0x12c ∨ r.offset = 0x170 ∨
      r.offset = 0x1a0 ∨ r.offset = 0x1e0 ∨ r.offset = 0x210 ∨ r.offset = 0x240 ∨ r.offset = 0x268 := by decide

/-- Verification of `spqr::encode_varint` (`spqrEncodeVarintSpec`) with dynamic `RawVec<u8>::grow_one`. -/
theorem spqr_encode_varint_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (val vecPtr bufPtr0 : BitVec 64) (oldCap maxReq : Nat) (bs : List (BitVec 8)) (pa0 sa0 growStackNeed : Nat)
    (hpl : SpqrMsgVarintPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hgrow_fresh : ∀ oldPtr phys slots, AbiCallOk onExit (pl.symAddr extGrowOneU8Sym) ctx (rawVecGrowOneU8FreshSpec m.Heap m.Block vecPtr oldPtr phys slots growStackNeed))
    (hgrow_realloc : ∀ oldPtr oldCap0 curBs phys slots, AbiCallOk onExit (pl.symAddr extGrowOneU8Sym) ctx (rawVecGrowOneU8ReallocSpec m.Heap m.Block vecPtr oldPtr oldCap0 curBs phys slots growStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrEncodeVarintAtom.id) ctx (spqrEncodeVarintSpec m.Heap m.Block val vecPtr bufPtr0 oldCap maxReq bs pa0 sa0 growStackNeed) := by
  let callees := encodeVarintCallees pl m.Heap m.Block vecPtr growStackNeed
  refine liftFnAtom_abi_sound_withMaxCalleeStack spqrEncodeVarintAtom spqrEncodeVarintMachCFG spqrEncodeVarintHints spqrEncodeVarintIR
    callees (spqrEncodeVarintSpec m.Heap m.Block val vecPtr bufPtr0 oldCap maxReq bs pa0 sa0 growStackNeed) 2 1 (96 + growStackNeed)
    hcode spqrEncodeVarint_decompiled spqrEncodeVarint_all64 rfl rfl spqrEncodeVarint_retRegs
    (by dsimp [spqrEncodeVarintSpec]; rw [spqrEncodeVarint_frameSize]; omega)
    { pre_eq := fun _ => rfl, post_eq := fun _ _ => rfl } ?_ ?_
  · refine calleeAbiEnv_1 (calleeEntryOk_abi (symName := extGrowOneU8Sym) (argCount := 1) (retCount := 1) rfl ?_ ?_)
    · intro r hr _ _
      rcases spqrEncodeVarintAtom_reloc_offs r hr with h | h | h | h | h | h | h | h | h | h <;> rw [h]
      · exact hpl.ven_ev_54
      · exact hpl.ven_ev_9c
      · exact hpl.ven_ev_e4
      · exact hpl.ven_ev_12c
      · exact hpl.ven_ev_170
      · exact hpl.ven_ev_1a0
      · exact hpl.ven_ev_1e0
      · exact hpl.ven_ev_210
      · exact hpl.ven_ev_240
      · exact hpl.ven_ev_268
    · rintro s (⟨oldPtr, phys, slots, rfl⟩ | ⟨oldPtr, oldCap0, curBs, phys, slots, rfl⟩)
      · exact ⟨_, rfl, { pre_eq := fun _ => rfl, post_eq := fun _ _ => rfl }, Nat.le_refl _, hgrow_fresh oldPtr phys slots⟩
      · exact ⟨_, rfl, { pre_eq := fun _ => rfl, post_eq := fun _ _ => rfl }, Nat.le_refl _, hgrow_realloc oldPtr oldCap0 curBs phys slots⟩
  · apply irFnOk_abi2; intro ab a0 a1; apply irReaches_noAllocas rfl; dsimp only [spqrEncodeVarintSpec, SpqrMsgVecOwn]
    refine IRReaches.conseq (by sep_perm : _ ⊢
      ⌜a0 = val ∧ a1 = vecPtr ∧ vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧
        4 * oldCap ≤ maxReq ∧ 16 ≤ maxReq ∧ maxReq ≤ MAX_MALLOC_REQ ∧ 2 * varintStepPhys maxReq ≤ pa0 ∧ 72 ≤ sa0⌝ ∗
      (⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ oldCap ∧ oldCap < 2 ^ 63 ∧ bufPtr0 ≠ 0#64 ∧ bufPtr0.toNat + oldCap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr0 ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if oldCap = 0 then emp else ptsTo bufPtr0 .full bs ∗ ptsToUninit (bufPtr0 + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗ m.Block bufPtr0 oldCap) ∗
          m.Heap pa0 sa0))) ?_
    refine IRReaches.pure_left fun ⟨ha0, ha1, hvecNe, hvecAl, h4, h16, hmax, hp0, hs0⟩ =>
      IRReaches.pure_left fun ⟨hvec24, hle0, holdCap63, hbufNe0, hbufBd0⟩ => ?_
    subst a0; subst a1; have hvec16 : vecPtr.toNat + 16 ≤ 2 ^ 64 := (by omega); have henc_le10 := encodeVarint_len_le_add10 val bs
    let M : EncodeMode callees vecPtr val bs
        (fun rv => VDec.Lift.abiCallPost (spqrEncodeVarintSpec m.Heap m.Block val vecPtr bufPtr0 oldCap maxReq bs pa0 sa0 growStackNeed) [.i64 val, .i64 vecPtr] 1 rv) :=
      { Extra := fun _ _ => Nat × Nat
        extraProp := fun bp c e => (if c = 0 then emp else m.Block bp c) ∗ m.Heap e.1 e.2
        inv := fun bp c e cur => cur.length ≤ c ∧ bp ≠ 0#64 ∧ bp.toNat + c ≤ 2 ^ 64 ∧ VarintGrowInv oldCap bs.length maxReq pa0 sa0 c e.1 e.2
        inv_le := fun ⟨hle, hne, hbd, hgi⟩ => ⟨hle, hgi.1, hne, hbd⟩
        inv_push := fun ⟨_, hne, hbd, hgi⟩ hlt => ⟨by simp; omega, hne, hbd, hgi⟩
        finish := fun {bp c e cur _} ⟨hle, hne, hbd, hgi⟩ henc hpos => by
          obtain ⟨hpa_f, hsa_f⟩ := grow_inv_final_bounds hgi
          dsimp only [VDec.Lift.abiCallPost, spqrEncodeVarintSpec]; rw [← henc]
          have hown : (ptsToU64 vecPtr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗ ptsTo bp .full cur ∗
              ptsToUninit (bp + BitVec.ofNat 64 cur.length) (c - cur.length) ∗ m.Block bp c) ⊢ SpqrByteVecOwn m.Block vecPtr .full cur := by
            unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ bp)
            simp only [show c ≠ 0 by omega, ↓reduceIte]; exact pure_sepConj_intro_left ⟨hvec24, hle, hgi.1, hne, hbd⟩ (by sep_perm)
          have hheap : m.Heap e.1 e.2 ⊢ (∃ₛ pa' sa' : Nat, ⌜pa0 - 2 * varintStepPhys maxReq ≤ pa' ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap pa' sa') :=
            Entails.trans (pure_sepConj_intro_left ⟨hpa_f, hsa_f⟩ Entails.rfl)
              (Entails.trans (sepExists_intro (fun sa' => ⌜pa0 - 2 * varintStepPhys maxReq ≤ e.1 ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap e.1 sa') e.2)
                (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - 2 * varintStepPhys maxReq ≤ pa' ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap pa' sa') e.1))
          simp only [show c ≠ 0 by omega, ↓reduceIte]; exact Entails.trans (by sep_perm) (sepConj_mono hown hheap)
        grow := fun {bp c e cur ab vs k} ⟨hle, hne, hbd, hgi⟩ heq hlt_enc hk => by
          rcases e with ⟨pa, sa⟩
          by_cases hc0 : c = 0
          · subst hc0
            have hn0 : bs.length = 0 := by rcases hgi.2 with ⟨h0, _⟩ | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ <;> omega
            have hnil : cur = [] := List.eq_nil_of_length_eq_zero heq
            have ⟨hmp, hms, hgi1⟩ := grow_inv_fresh h4 h16 hmax hp0 hs0 hn0 hgi; simp only [↓reduceIte]
            refine wpOps_call1 (spec := abiCallSpec 1 1 (rawVecGrowOneU8FreshSpec m.Heap m.Block vecPtr bp pa sa growStackNeed))
              (R := ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length))
              (by dsimp [callees, encodeVarintCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact Or.inl ⟨bp, pa, sa, rfl⟩) ?_ fun r0 => ?_
            · ir_abi_simp; dsimp only [rawVecGrowOneU8FreshSpec]; exact sepPure_frame_intro ⟨rfl, hvecNe, hvecAl, hvec16, hmp, hms⟩ (by sep_perm)
            · ir_abi_simp; dsimp only [rawVecGrowOneU8FreshSpec]
              refine VDec.IR.wpOps.conseq (by simp only [Carbon.sepExists_sepConj_left]; exact Entails.rfl) ?_
              ir_exists newPtr; refine VDec.IR.wpOps.conseq (by simp only [Carbon.sepConj_assoc]; exact Entails.rfl) ?_; ir_pure_left hnp; rcases hnp with ⟨hne1, _, _, hbd1⟩
              refine VDec.IR.wpOps.conseq ?_ (VDec.IR.wpOps.nil (hk newPtr 8 (pa - mallocPhysCost 8, sa - mallocSlotsCost 8) r0 ⟨by omega, hne1, hbd1, hgi1⟩ (by omega)))
              simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte, hnil, List.length_nil]
              rw [ptsTo_nil newPtr .full, emp_sepConj]; simp only [BitVec.add_zero, Nat.sub_zero]; sep_perm
          · have hc_pos : 0 < c := by omega
            have ⟨hnewMax, hrp, hrs, hc_lt_new, hgi1⟩ := grow_inv_realloc h4 h16 hmax hp0 hs0 hle0 hc_pos (by omega) hgi; simp only [hc0, ↓reduceIte]
            refine wpOps_call1 (spec := abiCallSpec 1 1 (rawVecGrowOneU8ReallocSpec m.Heap m.Block vecPtr bp c cur pa sa growStackNeed))
              (R := ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length))
              (by dsimp [callees, encodeVarintCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact Or.inr ⟨bp, c, cur, pa, sa, rfl⟩) ?_ fun r0 => ?_
            · ir_abi_simp; dsimp only [rawVecGrowOneU8ReallocSpec]; exact sepPure_frame_intro ⟨rfl, hvecNe, hvecAl, hvec16, hc_pos, hne, hle, hnewMax, hrp, hrs⟩ (by sep_perm)
            · ir_abi_simp; dsimp only [rawVecGrowOneU8ReallocSpec]
              refine VDec.IR.wpOps.conseq (by simp only [Carbon.sepExists_sepConj_left]; exact Entails.rfl) ?_
              ir_exists newPtr; refine VDec.IR.wpOps.conseq (by simp only [Carbon.sepConj_assoc]; exact Entails.rfl) ?_; ir_pure_left hnp; rcases hnp with ⟨hne1, _, _, hbd1⟩
              refine VDec.IR.wpOps.conseq ?_ (VDec.IR.wpOps.nil (hk newPtr (rawVecGrowOneU8Cap c)
                (pa - reallocPhysCost (rawVecGrowOneU8Cap c) + freePhysRefund c, sa - reallocSlotsCost (rawVecGrowOneU8Cap c)) r0 ⟨by omega, hne1, hbd1, hgi1⟩ (by omega)))
              simp only [show rawVecGrowOneU8Cap c ≠ 0 by omega, ↓reduceIte]; sep_perm }
    refine IRReaches.conseq ?_ (encode_varint_ir_main M (e := (pa0, sa0)) ⟨hle0, hbufNe0, hbufBd0, holdCap63, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    unfold EncodeMode.vecMem; dsimp [M]; by_cases h0 : oldCap = 0 <;> simp only [h0, ↓reduceIte] <;> sep_perm

end LibsignalBinary.Proofs.Spqr.MsgVarint
