/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5EncodeVarintDecomp

/-!
# SPQR v1.6.0 `spqr::encode_varint` Verification (`LibsignalBinary.Proofs.Spqr.MsgVarint`)

Proves `0-sorry` `AbiCallOk` contracts for `spqr::encode_varint` (`rNvCs9vWyNfiRYgx_4spqr13encode_varintAtom`) in
`LibsignalBinary`:
`spqr_encode_varint_reserve_atom_ok` (zero-alloc pre-reserved) and `spqr_encode_varint_atom_ok` (dynamic growth),
via a unified ProofLib V5 Tier-0 `MidProg` proof over `GeneratedLean.VDec.SpqrV5EncodeVarintDecomp.spqrEncodeVarint_l1`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.MsgVarint

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepExists_intro emp_sepConj pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsToUninit_add sepConj_mono affine_elim)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop encodeVarint)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOneU8Cap rawVecGrowOneU8FreshSpec rawVecGrowOneU8ReallocSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extGrowOneU8Sym SpqrByteVecOwn)
open LibsignalBinary.Generated.Spqr (rNvCs9vWyNfiRYgx_4spqr13encode_varintAtom)
open ProofLib.V4 (BlockId CallConv CallConvId Op SymId Term Val V4Block V4CallSpec V4Fn
  envGet envGetList evalCorePureOp wpBlockTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (Arm64AtomHints Arm64EnvCtx Arm64Loc Arm64AbiLowerSoundTermNoTpidr
  AtomLiveVeneersLoaded isLiveAtomOffset aapcs64CallConv arm64V4Arch
  arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers arm64AtomBridge_abiLowerSoundTermNoTpidrWith
  atomLiveVeneersLoaded_of_relocs fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch wpBlockTerm_enter_erased_eq wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked abiCallOk_of_wpProgCall_gpr
  arm64ExtSound_empty arm64ProgLinked_single fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1)
open GeneratedLean.VDec.SpqrV5EncodeVarintDecomp (spqrEncodeVarint_cc spqrEncodeVarint_ccTable
  spqrEncodeVarint_hints spqrEncodeVarint_l1 spqrEncodeVarint_atom_ok spqrEncodeVarint_no_tpidr)

public section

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

#derive_abi_frames spqrEncodeVarintReserveSpec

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

end

section PrivateImpl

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
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hi, show i < 64 by omega, show k + i < 32 by omega, decide_true, Bool.true_and]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
private theorem byte9_msb_true_eq (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    (v >>> 56).truncate 8 = (0x80#8 ||| (((v >>> 56) &&& 0x7f#64).truncate 8)) := by
  ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp; simpa using hmsb
private theorem shr_lt_80_iff_next_zero (v : BitVec 64) (k : Nat) : (v >>> k) < 0x80#64 ↔ (v >>> (k + 7)) = 0#64 := by
  have hdiv : (v >>> (k + 7)).toNat = (v >>> k).toNat / 128 := by simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.div_div_eq_div_mul]
  refine ⟨fun h => BitVec.eq_of_toNat_eq (by rw [BitVec.lt_def] at h; rw [hdiv]; exact Nat.div_eq_of_lt h), fun h => ?_⟩
  have ht := congrArg BitVec.toNat h; rw [hdiv] at ht; rw [BitVec.lt_def]; change (v >>> k).toNat < 128; change (v >>> k).toNat / 128 = 0 at ht; omega
private theorem shr_lt_80_iff_ule (v c : BitVec 64) (k : Nat) (hc : c.toNat = 128 * 2 ^ k) :
    (v >>> k) < 0x80#64 ↔ ¬ c.ule v = true := by
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.ule, decide_eq_true_eq, hc]
  change v.toNat / 2 ^ k < 128 ↔ ¬ 128 * 2 ^ k ≤ v.toNat
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.div_lt_iff_lt_mul hpos]; omega
private theorem shr56_lt_80_iff_msb_false (v : BitVec 64) : (v >>> 56) < 0x80#64 ↔ v.getLsbD 63 = false := by
  have hv := v.isLt
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat]
  change v.toNat / 2 ^ 56 < 128 ↔ v.toNat.testBit 63 = false
  by_cases hlt : v.toNat < 2 ^ 63
  · rw [Nat.testBit_lt_two_pow hlt]; simp; omega
  · have htb : v.toNat.testBit 63 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, show v.toNat / 2 ^ 63 = 1 by omega]; decide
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
  rw [show cap - used = 1 + (cap - (used + 1)) by omega, ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_ofNat_eq (by omega)]
private theorem store_byte_merge (bufPtr : BitVec 64) (cur : List (BitVec 8)) (b : BitVec 8)
    (hbd : bufPtr.toNat + (cur.length + 1) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full cur ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 cur.length) .full b) = ptsTo bufPtr .full (cur ++ [b]) :=
  (ptsTo_append (by simp; omega : cur.length + [b].length ≤ 2 ^ 64)).symm
private theorem bv64_sub_ne_lt {n cap : Nat} (hle : n ≤ cap)
    (ht : (!(BitVec.ofNat 64 n - BitVec.ofNat 64 cap == 0#64)) = true) : n < cap := by
  by_contra hge
  have heq : n = cap := by omega
  subst heq; simp at ht
private theorem bv64_sub_eq_eq {n cap : Nat} (hle : n ≤ cap) (hcap : cap < 2 ^ 63)
    (hf : ¬ ((!(BitVec.ofNat 64 n - BitVec.ofNat 64 cap == 0#64)) = true)) : n = cap := by
  have hz : BitVec.ofNat 64 n - BitVec.ofNat 64 cap = 0#64 := by
    cases h : (BitVec.ofNat 64 n - BitVec.ofNat 64 cap == 0#64) <;> simp_all [beq_iff_eq]
  have heq : BitVec.ofNat 64 n = BitVec.ofNat 64 cap := by
    rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 n) (BitVec.ofNat 64 cap), hz, BitVec.zero_add]
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht
private theorem bv64_msb_and_zero_iff (v : BitVec 64) :
    ((v &&& 9223372036854775808#64) == 0#64) = true ↔ v.getLsbD 63 = false := by
  simp only [beq_iff_eq]; refine ⟨fun h => by simpa using congrArg (fun x : BitVec 64 => x.getLsbD 63) h, fun hf => ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · subst h63; rw [hf]; rfl
  · have hb : (9223372036854775808#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      change (2 ^ 63 : Nat).testBit i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h63)
    rw [hb, Bool.and_false]

/-! ## 3. Placement-Generic Reserve Certificate & Unified V5 Tier-0 `MidProg` Proof -/

private def spqrReserveCallBlks : List BlockId := [4, 9, 14, 19, 24, 27, 30, 33, 36, 39]
private def spqrReserveHints : Arm64AtomHints :=
  { spqrEncodeVarint_hints with
    callees := []
    blocks := spqrEncodeVarint_hints.blocks.mapIdx fun i b => if i ∈ spqrReserveCallBlks then { b with dead := true } else b }
private def spqrReserveL1 : V4Fn :=
  { spqrEncodeVarint_l1 with
    blocks := spqrEncodeVarint_l1.blocks.mapIdx fun i blk => if i ∈ spqrReserveCallBlks then { blk with ops := [], term := .unreachable } else blk }
private theorem spqrReserve_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom spqrEncodeVarintAtom spqrEncodeVarint_ccTable spqrReserveHints spqrReserveL1 = true := by decide +kernel
private theorem spqrReserve_noTls : fnUsesTlsBase spqrReserveL1 = false := by decide
private theorem spqrEncodeVarintAtom_reloc_offs :
    ∀ r ∈ spqrEncodeVarintAtom.relocs,
      r.offset = 0x54 ∨ r.offset = 0x9c ∨ r.offset = 0xe4 ∨ r.offset = 0x12c ∨ r.offset = 0x170 ∨
      r.offset = 0x1a0 ∨ r.offset = 0x1e0 ∨ r.offset = 0x210 ∨ r.offset = 0x240 ∨ r.offset = 0x268 := by decide
private theorem spqrReserve_noLiveReloc : ∀ r ∈ spqrEncodeVarintAtom.relocs, ¬ isLiveAtomOffset spqrReserveHints r.offset := by
  intro r hr hlive
  rcases spqrEncodeVarintAtom_reloc_offs r hr with h | h | h | h | h | h | h | h | h | h <;>
    (rw [h] at hlive; unfold isLiveAtomOffset at hlive; revert hlive; decide)
private theorem spqrReserveL1_blocks_agree :
    ∀ b, b ∉ spqrReserveCallBlks → spqrReserveL1.blocks[b]? = spqrEncodeVarint_l1.blocks[b]? := by
  intro b hb; simp only [spqrReserveL1, List.getElem?_mapIdx]; cases h : spqrEncodeVarint_l1.blocks[b]? <;> simp [hb]
private theorem spqrReserve_lowerSound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (hCode : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr spqrEncodeVarintAtom.id) ctx envCtx
      spqrEncodeVarint_cc spqrEncodeVarint_hints.frameSize .sysv spqrReserveL1 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded spqrEncodeVarintAtom spqrReserveHints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => False.elim (spqrReserve_noLiveReloc r hr hlive))
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit spqrEncodeVarintAtom pl ctx
    spqrEncodeVarint_ccTable spqrEncodeVarint_cc spqrReserveHints spqrReserveL1 envCtx
    rfl (fun _ h => h) spqrReserve_noTls hCode hVen spqrReserve_atom_ok (fun _ _ _ _ hmem => by cases hmem)

private abbrev SpqrArch (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop) :=
  progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } onExit
private abbrev spqrWpBlk (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (fn : V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) (b : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (SpqrArch P ext onExit) .erased ext { tlsBase := 0#64 } fn ab post post onExit b args
private theorem enter_noncall_blk {P ext onExit fn ab post b args revArgs blk Pre}
    (hAgree : ∀ b, b ∉ spqrReserveCallBlks → fn.blocks[b]? = spqrEncodeVarint_l1.blocks[b]?)
    (hNotCall : b ∉ spqrReserveCallBlks) (hGet : spqrEncodeVarint_l1.blocks[b]? = some blk) (hRev : args.reverse = revArgs)
    (hNext : Pre ⊢ wpOps (SpqrArch P ext onExit) .erased ext { tlsBase := 0#64 } ab onExit blk.ops revArgs
      (fun env' => wpTerm (SpqrArch P ext onExit) .erased ext b (spqrWpBlk P ext onExit fn ab post) post post blk.term env')) :
    Pre ⊢ spqrWpBlk P ext onExit fn ab post b args :=
  wpBlockTerm_enter_erased_eq (A := SpqrArch P ext onExit) ((hAgree b hNotCall).trans hGet) hRev hNext
private def varintBufMem (bp : BitVec 64) (cap : Nat) (cur : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 cur.length) (cap - cur.length)

private structure EncodeMode (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (fn : V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64) (vecPtr val : BitVec 64) (bs : List (BitVec 8)) (post : List Val → SepProp) where
  hAgree : ∀ b, b ∉ spqrReserveCallBlks → fn.blocks[b]? = spqrEncodeVarint_l1.blocks[b]?
  Extra : BitVec 64 → Nat → Type
  extraProp : (bufPtr : BitVec 64) → (cap : Nat) → Extra bufPtr cap → SepProp
  inv : (bufPtr : BitVec 64) → (cap : Nat) → Extra bufPtr cap → List (BitVec 8) → Prop
  inv_le : ∀ {bp cap e cur}, inv bp cap e cur → cur.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64
  inv_push : ∀ {bp cap e cur b}, inv bp cap e cur → cur.length < cap → inv bp cap e (cur ++ [b])
  finish : ∀ {bp cap e cur r0}, inv bp cap e cur → cur = encodeVarint val bs → 0 < cap →
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗ ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
      ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 cur.length) (cap - cur.length) ∗ extraProp bp cap e) ⊢ post [.int .w64 r0]
  grow : ∀ {b bp cap e cur} {rest : List Val}, b ∈ spqrReserveCallBlks →
    (spqrEncodeVarint_l1.blocks[b]?.map fun blk => blk.params.length) = some (rest.length + 1) →
    inv bp cap e cur → cur.length = cap → cur.length < (encodeVarint val bs).length →
    (∀ bp' cap' e' r0, inv bp' cap' e' cur → cur.length < cap' →
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap') ∗ ptsToU64 (vecPtr + 8#64) .full bp' ∗ ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
        varintBufMem bp' cap' cur ∗ extraProp bp' cap' e') ⊢ spqrWpBlk P ext onExit fn ab post (b + 1) (.int .w64 r0 :: .int .w64 vecPtr :: rest)) →
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗ ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
      varintBufMem bp cap cur ∗ extraProp bp cap e) ⊢ spqrWpBlk P ext onExit fn ab post b (.int .w64 vecPtr :: rest)

private def EncodeMode.vecMem {P ext onExit fn ab vecPtr val bs post} (M : EncodeMode P ext onExit fn ab vecPtr val bs post)
    (bp : BitVec 64) (cap : Nat) (e : M.Extra bp cap) (cur : List (BitVec 8)) : SepProp :=
  ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
  ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗ varintBufMem bp cap cur ∗ M.extraProp bp cap e

section EncodeHelpers
variable {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
  {fn : V4Fn} {ab : ProofLib.V4.AllocaId → BitVec 64} {vecPtr val : BitVec 64} {bs : List (BitVec 8)} {post : List Val → SepProp}
  (M : EncodeMode P ext onExit fn ab vecPtr val bs post)

private theorem vecMem_push_v5 {bp newLen : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bExpr b : BitVec 8}
    (hinv : M.inv bp cap e cur) (hlt : cur.length < cap) (hb : bExpr = b) (hlen : newLen = BitVec.ofNat 64 (cur.length + 1)) :
    (ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 newLen)) ∗ ptsTo (bp + BitVec.ofNat 64 cur.length) .full (Val.encodeLE .w8 (.int .w8 bExpr)) ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
      (ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 (cur.length + 1)) (cap - (cur.length + 1))) ∗ M.extraProp bp cap e) ⊢ M.vecMem bp cap e (cur ++ [b]) := by
  obtain ⟨_, _, _, hbd⟩ := M.inv_le hinv
  change (ptsToU64 (vecPtr + 16#64) .full newLen ∗ ptsToU8 (bp + BitVec.ofNat 64 cur.length) .full bExpr ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
    (ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 (cur.length + 1)) (cap - (cur.length + 1))) ∗ M.extraProp bp cap e) ⊢ _
  rw [hb, hlen]; unfold EncodeMode.vecMem varintBufMem; simp only [show cap ≠ 0 by omega, ↓reduceIte, List.length_append, List.length_singleton]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (cur.length + 1)) ∗
    ((ptsTo bp .full cur ∗ ptsToU8 (bp + BitVec.ofNat 64 cur.length) .full b) ∗ ptsToUninit (bp + BitVec.ofNat 64 (cur.length + 1)) (cap - (cur.length + 1))) ∗
    M.extraProp bp cap e) ?_
  rw [store_byte_merge bp cur b (by omega)]; exact Entails.rfl

private theorem enc_blk28 {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (hlt : cur.length < cap) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    M.vecMem bp cap e cur ⊢ spqrWpBlk P ext onExit fn ab post 28 [.int .w64 dummy, .int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)] := by
  obtain ⟨_, hcap63, _, hbd⟩ := M.inv_le hinv; have hinv' := M.inv_push (b := bLast) hinv hlt
  unfold EncodeMode.vecMem varintBufMem; simp only [show cap ≠ 0 by omega, ↓reduceIte]
  rw [uninit_split_1 bp cur.length cap hlt hcap63]; refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
  refine Entails.trans (vecMem_push_v5 M hinv hlt hb (bv_add_ofNat_eq (by omega))) ?_
  unfold EncodeMode.vecMem varintBufMem; simp only [show cap ≠ 0 by omega, ↓reduceIte]; exact Entails.trans (by sep_perm) (M.finish hinv' henc.symm (by omega))

private theorem enc_blk27 {bp byteVal : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (heq : cur.length = cap) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    M.vecMem bp cap e cur ⊢ spqrWpBlk P ext onExit fn ab post 27 [.int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)] :=
  M.grow (by decide) rfl hinv heq (by rw [henc]; simp) fun _ _ _ _ hinv' hlt' => enc_blk28 M hinv' hlt' hb henc

private theorem enc_tramp {b : BlockId} {bp byteVal : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hNotCall : b ∉ spqrReserveCallBlks) (hGet : spqrEncodeVarint_l1.blocks[b]? = some { params := [.int .w64, .int .w64, .int .w64], ops := [], term := .br 27 [2, 1, 0] })
    (hinv : M.inv bp cap e cur) (heq : cur.length = cap) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    M.vecMem bp cap e cur ⊢ spqrWpBlk P ext onExit fn ab post b [.int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)] := by
  refine enter_noncall_blk M.hAgree hNotCall hGet rfl ?_; prog_steps_block; exact enc_blk27 M hinv heq hb henc

private theorem enc_term_split {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8} {bElse : BlockId}
    (hinv : M.inv bp cap e cur) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast])
    (hElse : cur.length = cap → M.vecMem bp cap e cur ⊢ spqrWpBlk P ext onExit fn ab post bElse [.int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)]) :
    M.vecMem bp cap e cur ⊢ (if (!(BitVec.ofNat 64 cur.length - BitVec.ofNat 64 cap == 0#64)) = true then
      spqrWpBlk P ext onExit fn ab post 28 [.int .w64 dummy, .int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)]
    else spqrWpBlk P ext onExit fn ab post bElse [.int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)]) := by
  obtain ⟨hle, hcap63, _, _⟩ := M.inv_le hinv; split
  · rename_i hne; exact enc_blk28 M hinv (bv64_sub_ne_lt hle hne) hb henc
  · rename_i heq; exact hElse (bv64_sub_eq_eq hle hcap63 heq)

private theorem enc_blk21 {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    M.vecMem bp cap e cur ⊢ spqrWpBlk P ext onExit fn ab post 21 [.int .w64 dummy, .int .w64 vecPtr, .int .w64 byteVal, .int .w64 (BitVec.ofNat 64 cur.length)] := by
  have hb' : ((byteVal.truncate 32).zeroExtend 64).truncate 8 = bLast := by simpa using hb
  unfold EncodeMode.vecMem; refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
  exact enc_term_split M hinv hb' henc fun heq => enc_tramp M (by decide) rfl hinv heq hb' henc

private theorem enc_blk26 {bp byteVal dummy : BitVec 64} {cap : Nat} {e : M.Extra bp cap} {cur : List (BitVec 8)} {bLast : BitVec 8}
    (hinv : M.inv bp cap e cur) (hb : byteVal.truncate 8 = bLast) (henc : encodeVarint val bs = cur ++ [bLast]) :
    M.vecMem bp cap e cur ⊢ spqrWpBlk P ext onExit fn ab post 26 [.int .w64 dummy, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cur.length), .int .w64 byteVal] := by
  have hb' : ((byteVal.truncate 32).zeroExtend 64).truncate 8 = bLast := by simpa using hb
  unfold EncodeMode.vecMem; refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
  exact enc_term_split M hinv hb' henc fun heq => enc_blk27 M hinv heq hb' henc

private theorem enc_join_grow {bGrow : BlockId} {bp cap e cur} {xD : BitVec 64} {rest : List Val}
    (hb : bGrow ∈ spqrReserveCallBlks) (hLen : (spqrEncodeVarint_l1.blocks[bGrow]?.map fun blk => blk.params.length) = some (rest.length + 1))
    (hinv : M.inv bp cap e cur) (hlt_enc : cur.length < (encodeVarint val bs).length)
    (hstore : ∀ bp' cap' e' r0, M.inv bp' cap' e' cur → cur.length < cap' →
      M.vecMem bp' cap' e' cur ⊢ spqrWpBlk P ext onExit fn ab post (bGrow + 1) (.int .w64 r0 :: .int .w64 vecPtr :: rest)) :
    M.vecMem bp cap e cur ⊢ (if (!(BitVec.ofNat 64 cur.length - BitVec.ofNat 64 cap == 0#64)) = true then
      spqrWpBlk P ext onExit fn ab post (bGrow + 1) (.int .w64 xD :: .int .w64 vecPtr :: rest)
    else spqrWpBlk P ext onExit fn ab post bGrow (.int .w64 vecPtr :: rest)) := by
  obtain ⟨hle, hcap63, _, _⟩ := M.inv_le hinv; split
  · rename_i hne; exact hstore bp cap e xD hinv (bv64_sub_ne_lt hle hne)
  · rename_i heq; exact M.grow hb hLen hinv (bv64_sub_eq_eq hle hcap63 heq) hlt_enc hstore

end EncodeHelpers

set_option hygiene false in
local macro "enc_do_store" cPrev:ident hinv:ident hlt:ident bTerm:term "," rwByte:term "," kOff:term "," cNext:ident hcNext:ident hinvNext:ident : tactic =>
  `(tactic| (
    obtain ⟨_, hcap63_s, _, _⟩ := M.inv_le $hinv
    let $cNext := $cPrev ++ [$bTerm]
    have $hcNext : ($cNext).length = bs.length + $kOff := by
      change ($cPrev ++ [$bTerm]).length = _; rw [List.length_append, List.length_singleton]; try omega
    have $hinvNext : M.inv bp cap e $cNext := M.inv_push (b := $bTerm) $hinv $hlt
    unfold EncodeMode.vecMem varintBufMem; simp only [show cap ≠ 0 by omega, ↓reduceIte]
    rw [uninit_split_1 bp ($cPrev).length cap $hlt hcap63_s]
    refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
    refine Entails.trans (vecMem_push_v5 M $hinv $hlt $rwByte (by rw [bv_add_ofNat_eq (by omega)]; try (congr 1; omega))) ?_
    try rw [show BitVec.ofNat 64 bs.length + BitVec.ofNat 64 $kOff = BitVec.ofNat 64 ($cNext).length by
      rw [bv_add_ofNat_eq (by omega), ← $hcNext]]))

set_option hygiene false in
local macro "enc_cont_step" cPrev:ident hinv:ident hencPrev:ident hnlt:ident vCur:term "," vNext:term "," fuelNext:term "," rwByte:term "," kOff:term "," cNext:ident hcNext:ident hinvNext:ident hencNext:ident : tactic =>
  `(tactic| (
    have $hencNext : encodeVarint val bs = $cPrev ++ ((0x80#8 ||| (($vCur &&& 0x7f#64).truncate 8)) :: encodeVarintLoop $fuelNext $vNext) := by
      rw [$hencPrev:term, loop_step $hnlt]; try rw [bv_shr_shr]; try simp [$cPrev:term]
    (try unfold EncodeMode.vecMem)
    refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
    refine enc_join_grow M (by decide) rfl $hinv (by change ($cPrev).length < _; rw [$hencNext:term]; simp only [List.length_append, List.length_cons]; omega)
      fun bp cap e xD $hinv hlt => ?_
    enc_do_store $cPrev $hinv hlt (0x80#8 ||| (($vCur &&& 0x7f#64).truncate 8)), $rwByte, $kOff, $cNext $hcNext $hinvNext))

set_option hygiene false in
local macro "enc_term_check" hinv:ident hb:term "," henc:term : tactic =>
  `(tactic| (
    (try unfold EncodeMode.vecMem)
    refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
    exact enc_term_split M $hinv $hb $henc fun heq => enc_tramp M (by decide) rfl $hinv heq $hb $henc))

private theorem encode_varint_v5_main {P ext onExit fn ab vecPtr val bs post}
    (M : EncodeMode P ext onExit fn ab vecPtr val bs post)
    {bp : BitVec 64} {cap : Nat} {e : M.Extra bp cap} (hinv : M.inv bp cap e bs) :
    M.vecMem bp cap e bs ⊢ spqrWpBlk P ext onExit fn ab post 0 [.int .w64 val, .int .w64 vecPtr] := by
  have henc0 : encodeVarint val bs = bs ++ encodeVarintLoop 10 val := rfl
  unfold EncodeMode.vecMem; refine enter_noncall_blk M.hAgree (by decide) rfl rfl ?_; prog_steps_block
  split
  · rename_i hbr0
    have hnlt0 : ¬ val < 0x80#64 := by simpa using mt (shr_lt_80_iff_ule val 128#64 0 rfl).mp (not_not.mpr hbr0)
    enc_cont_step bs hinv henc0 hnlt0 val, (val >>> 7), 9, (cont_byte_eq val), 1, c1 hc1 hinv1 henc1
    split
    · rename_i hbr1
      have hnlt1 : ¬ (val >>> 7) < 0x80#64 := mt (shr_lt_80_iff_ule val 16384#64 7 rfl).mp (not_not.mpr hbr1)
      enc_cont_step c1 hinv1 henc1 hnlt1 (val >>> 7), (val >>> 14), 8, (cont_shr32_eq val 7 (by decide)), 2, c2 hc2 hinv2 henc2
      split
      · rename_i hbr2
        have hnlt2 : ¬ (val >>> 14) < 0x80#64 := mt (shr_lt_80_iff_ule val 2097152#64 14 rfl).mp (not_not.mpr hbr2)
        enc_cont_step c2 hinv2 henc2 hnlt2 (val >>> 14), (val >>> 21), 7, (cont_shr32_eq val 14 (by decide)), 3, c3 hc3 hinv3 henc3
        split
        · rename_i hbr3
          have hnlt3 : ¬ (val >>> 21) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 21).mp (by simpa [bne_iff_ne] using hbr3)
          enc_cont_step c3 hinv3 henc3 hnlt3 (val >>> 21), (val >>> 28), 6, (cont_shr32_eq val 21 (by decide)), 4, c4 hc4 hinv4 henc4
          split
          · rename_i hbr4
            have hnlt4 : ¬ (val >>> 28) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 28).mp (by simpa [bne_iff_ne] using hbr4)
            enc_cont_step c4 hinv4 henc4 hnlt4 (val >>> 28), (val >>> 35), 5, (cont_byte_eq (val >>> 28)), 5, c5 hc5 hinv5 henc5
            split
            · rename_i hbr5
              have hnlt5 : ¬ (val >>> 35) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 35).mp (by simpa [bne_iff_ne] using hbr5)
              enc_cont_step c5 hinv5 henc5 hnlt5 (val >>> 35), (val >>> 42), 4, (cont_byte_eq (val >>> 35)), 6, c6 hc6 hinv6 henc6
              split
              · rename_i hbr6; have hlt6 := (shr_lt_80_iff_next_zero val 42).mpr (by simpa [beq_iff_eq] using hbr6)
                exact enc_blk21 M hinv6 (term_byte_eq _ hlt6) (by rw [henc6, loop_term hlt6]; simp)
              · rename_i hbr6
                have hnlt6 : ¬ (val >>> 42) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 42).mp (by simpa [beq_iff_eq] using hbr6)
                enc_cont_step c6 hinv6 henc6 hnlt6 (val >>> 42), (val >>> 49), 3, (cont_byte_eq (val >>> 42)), 7, c7 hc7 hinv7 henc7
                split
                · rename_i hbr7; have hlt7 := (shr_lt_80_iff_next_zero val 49).mpr (by simpa [beq_iff_eq] using hbr7)
                  exact enc_blk26 M hinv7 (term_byte_eq _ hlt7) (by rw [henc7, loop_term hlt7]; simp)
                · rename_i hbr7
                  have hnlt7 : ¬ (val >>> 49) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 49).mp (by simpa [beq_iff_eq] using hbr7)
                  enc_cont_step c7 hinv7 henc7 hnlt7 (val >>> 49), (val >>> 56), 2, (cont_byte_eq (val >>> 49)), 8, c8 hc8 hinv8 henc8
                  split
                  · rename_i hbr8; have hlt8 := (shr56_lt_80_iff_msb_false val).mpr ((bv64_msb_and_zero_iff val).mp hbr8)
                    exact enc_blk21 M hinv8 (term_byte_eq _ hlt8) (by rw [henc8, loop_term hlt8]; simp)
                  · rename_i hbr8
                    have hmsb : val.getLsbD 63 = true := by
                      cases hm : val.getLsbD 63 with | false => exact False.elim (hbr8 ((bv64_msb_and_zero_iff val).mpr hm)) | true => rfl
                    have hnlt8 : ¬ (val >>> 56) < 0x80#64 := by intro h; have hf := (shr56_lt_80_iff_msb_false val).mp h; rw [hmsb] at hf; cases hf
                    enc_cont_step c8 hinv8 henc8 hnlt8 (val >>> 56), (val >>> 63), 1, (byte9_msb_true_eq val hmsb), 9, c9 hc9 hinv9 henc9
                    have henc9' : encodeVarint val bs = c9 ++ [1#8] := by
                      rw [henc9, shr63_of_msb_true val hmsb, loop_term (by decide : (1#64 : BitVec 64) < 0x80#64)]; simp [c9]
                    exact enc_term_split M hinv9 (by decide) henc9' fun heq => enc_tramp M (by decide) rfl hinv9 heq (by decide) henc9'
            · rename_i hbr5; have hlt5 := (shr_lt_80_iff_next_zero val 35).mpr (by simpa [bne_iff_ne] using hbr5)
              exact enc_blk26 M hinv5 (term_byte_eq _ hlt5) (by rw [henc5, loop_term hlt5]; simp)
          · rename_i hbr4; have hlt4 := (shr_lt_80_iff_next_zero val 28).mpr (by simpa [bne_iff_ne] using hbr4)
            exact enc_blk21 M hinv4 (term_byte_eq _ hlt4) (by rw [henc4, loop_term hlt4]; simp)
        · rename_i hbr3; have hlt3 := (shr_lt_80_iff_next_zero val 21).mpr (by simpa [bne_iff_ne] using hbr3)
          enc_term_check hinv3 (term_byte_eq _ hlt3), (by rw [henc3, loop_term hlt3]; simp)
      · rename_i hbr2; have hlt2 := (shr_lt_80_iff_ule val 2097152#64 14 rfl).mpr hbr2
        enc_term_check hinv2 (term_byte_eq _ hlt2), (by rw [henc2, loop_term hlt2]; simp)
    · rename_i hbr1; have hlt1 := (shr_lt_80_iff_ule val 16384#64 7 rfl).mpr hbr1
      enc_term_check hinv1 (term_byte_eq _ hlt1), (by rw [henc1, loop_term hlt1]; simp)
  · rename_i hbr0; have hlt0 : val < 0x80#64 := by simpa using (shr_lt_80_iff_ule val 128#64 0 rfl).mpr hbr0
    enc_term_check hinv (term_byte_eq val hlt0), (by rw [henc0, loop_term hlt0])

/-! ## 4. Contract 1: Pre-Reserved Fast Path (`spqr_encode_varint_reserve_atom_ok`) -/

private theorem spqrEncodeVarint_ccTable_0 : spqrEncodeVarint_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := rfl

/-- Verification of `spqr::encode_varint` (`spqrEncodeVarintReserveSpec`) on a pre-reserved buffer. -/
public theorem spqr_encode_varint_reserve_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr spqrEncodeVarintAtom.id) ctx (spqrEncodeVarintReserveSpec val vecPtr bufPtr cap bs) := by
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr spqrEncodeVarintAtom.id) spqrEncodeVarint_ccTable
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := spqrReserveL1, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext (fun _ => 80) .sysv :=
    arm64ProgLinked_single (arm64ExtSound_empty _ _ _) spqrEncodeVarint_ccTable_0 fun envCtx _ _ _ _ =>
      spqrReserve_lowerSound onExit pl ctx envCtx hcode
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked spqrEncodeVarint_ccTable_0 (Nat.le_refl _)
    (fun | [a0, a1] => ⌜a0 = val ∧ a1 = vecPtr ∧ (encodeVarint val bs).length ≤ cap⌝ ∗ SpqrMsgVecCapOwn vecPtr bufPtr cap bs | _ => ⌜False⌝)
    (fun _ _ => SpqrMsgVecCapOwn vecPtr bufPtr cap (encodeVarint val bs)) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  refine Entails.trans (AtomSep.sepConj_elim_right ctx _) (wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_)
  apply pure_sepConj_elim_left; rintro ⟨ha0, ha1, hfit⟩; subst a0; subst a1
  dsimp only [SpqrMsgVecCapOwn]
  apply pure_sepConj_elim_left; rintro ⟨hvec24, hle0, hcap63, hbufNe, hbufBd⟩
  let M : EncodeMode P ext (fun o _ => onExit o) spqrReserveL1 ab vecPtr val bs
      (fun rv => matchGprList 1 rv (fun _ => SpqrMsgVecCapOwn vecPtr bufPtr cap (encodeVarint val bs))) :=
    { hAgree := spqrReserveL1_blocks_agree, Extra := fun _ _ => Unit, extraProp := fun _ _ _ => emp
      inv := fun bp c _ cur => bp = bufPtr ∧ c = cap ∧ cur.length ≤ cap
      inv_le := fun ⟨rfl, rfl, hle⟩ => ⟨hle, hcap63, hbufNe, hbufBd⟩
      inv_push := fun ⟨rfl, rfl, _⟩ hlt => ⟨rfl, rfl, by simp; omega⟩
      finish := fun {bp c _ cur _} ⟨rfl, rfl, hle⟩ henc hpos => by
        dsimp only [matchGprList, SpqrMsgVecCapOwn]; rw [← henc]; simp only [show c ≠ 0 by omega, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hvec24, hle, hcap63, hbufNe, hbufBd⟩ (by sep_perm)
      grow := fun _ _ ⟨_, rfl, _⟩ heq hlt _ => False.elim (by omega) }
  exact Entails.trans (by unfold EncodeMode.vecMem varintBufMem; dsimp [M]; sep_perm) (encode_varint_v5_main M (e := ()) ⟨rfl, rfl, hle0⟩)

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
  · subst h0; exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨(rfl : rawVecGrowOneU8Cap 0 = 8).symm, by omega, by omega, by omega, by omega, by omega⟩)⟩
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
    have hnew_le : Nat.max (2 * Nat.max (2 * oldCap) 8) 8 ≤ maxReq := by simp only [Nat.max_def]; split <;> split <;> omega
    have hrp : reallocPhysCost (Nat.max (2 * Nat.max (2 * oldCap) 8) 8) ≤ varintStepPhys maxReq := mallocPhys_le_step hnew_le
    have hrs := reallocSlots_le_36 (Nat.max (2 * Nat.max (2 * oldCap) 8) 8)
    exact ⟨by omega, by omega, by omega, by simp only [Nat.max_def]; split <;> split <;> omega, by omega,
      Or.inr (Or.inr ⟨rfl, by simp only [Nat.max_def]; split <;> split <;> omega, by omega, by omega⟩)⟩
  · omega
private def v4OfAbi1 (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1 (fun | [a0] => abi.pre { (default : AtomSep.MachineRegs) with x0 := a0 } | _ => ⌜False⌝) (fun _ _ => abi.post default default)
private def encodeVarintExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (growStackNeed : Nat) : Arm64EnvCtx where
  symAddr := fun s => if s == 0 then pl.symAddr extGrowOneU8Sym else pl.atomAddr spqrEncodeVarintAtom.id
  callConvs := spqrEncodeVarint_ccTable
  calls := fun s ccId sp => s = 0 ∧ ccId = 1 ∧ (
    (∃ oldPtr phys slots, sp = v4OfAbi1 (rawVecGrowOneU8FreshSpec heap block vecPtr oldPtr phys slots growStackNeed)) ∨
    (∃ oldPtr oldCap0 curBs phys slots, sp = v4OfAbi1 (rawVecGrowOneU8ReallocSpec heap block vecPtr oldPtr oldCap0 curBs phys slots growStackNeed)))
  callsInd := fun _ _ _ => False
private def isCallBlkShape (b : BlockId) (blk : V4Block) : Bool :=
  let n := blk.params.length
  (1 ≤ n) && (blk.ops == [Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, n], Op.call 0 1 [0]]) &&
  (blk.term == Term.br (b + 1) (0 :: (List.range n).reverse.map (· + 3)))
private theorem spqrCallBlk_shape :
    spqrReserveCallBlks.all (fun b => match spqrEncodeVarint_l1.blocks[b]? with | some blk => isCallBlkShape b blk | none => false) = true := by decide
private theorem envGet_eq_getElem (env : List Val) (i : Nat) (hi : i < env.length) : envGet env i = env[i] := by
  induction env generalizing i with | nil => simp at hi | cons _ _ ih => cases i with | zero => rfl | succ i => exact ih i (by simpa using hi)
private theorem spqr_call_blk_step {P ext ab post b vecPtr rest Pre F preFn postFn} {onExit : ProcessOutcome → Prop}
    (hNone : P.fns 0 = none) (hExt : ext.calls 0 1 (mkV4GprSpec 1 1 1 preFn postFn)) (hb : b ∈ spqrReserveCallBlks)
    (hLen : (spqrEncodeVarint_l1.blocks[b]?.map fun blk => blk.params.length) = some (rest.length + 1)) (hPre : Pre ⊢ (preFn [vecPtr] ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn [vecPtr] [r0] ∗ F) ⊢
      spqrWpBlk P ext (fun o _ => onExit o) spqrEncodeVarint_l1 ab post (b + 1) (.int .w64 r0 :: .int .w64 vecPtr :: rest)) :
    Pre ⊢ spqrWpBlk P ext (fun o _ => onExit o) spqrEncodeVarint_l1 ab post b (.int .w64 vecPtr :: rest) := by
  have hall := List.all_eq_true.mp spqrCallBlk_shape b hb
  cases hGet : spqrEncodeVarint_l1.blocks[b]? with
  | none => rw [hGet] at hall; simp at hall
  | some blk =>
    rw [hGet] at hLen hall; have hPar : blk.params.length = rest.length + 1 := by simpa using hLen
    simp only [isCallBlkShape, hPar, Bool.and_eq_true, beq_iff_eq] at hall; rcases hall with ⟨⟨_, hOps⟩, hTerm⟩
    refine wpBlockTerm_enter_erased_eq (A := SpqrArch P ext (fun o _ => onExit o)) hGet rfl ?_; rw [hOps, hTerm]
    refine ProofLib.V4.Tactics.wpOps_pure_erased_step (SpqrArch P ext (fun o _ => onExit o)) ext _ ab _
      (ProofLib.V4.Tactics.wpOps_env_cons_eq (A := SpqrArch P ext (fun o _ => onExit o)) (v2 := .int .w64 0#64) rfl
        (ProofLib.V4.Tactics.wpOps_pure_erased_step (SpqrArch P ext (fun o _ => onExit o)) ext _ ab _
          (ProofLib.V4.Tactics.wpOps_env_cons_eq (A := SpqrArch P ext (fun o _ => onExit o)) (v2 := .int .w64 vecPtr) ?_ ?_)))
    · have hGetVec : envGet (.int .w64 0#64 :: (.int .w64 vecPtr :: rest).reverse) (rest.length + 1) = .int .w64 vecPtr := by
        rw [envGet_eq_getElem _ _ (by simp), List.getElem_cons_succ, List.getElem_reverse]; simp
      change evalCorePureOp _ _ _ (.bin .or .w64) [.int .w64 0#64, envGet _ (rest.length + 1)] = _; rw [hGetVec]; simp [evalCorePureOp, ProofLib.V4.evalBinOp]
    · refine wpProgOps_call_ext_gpr1 hNone hExt (xs := [vecPtr]) rfl rfl hPre fun r0 =>
        ProofLib.V4.Tactics.wpOps_nil_erased (A := SpqrArch P ext (fun o _ => onExit o))
          (ProofLib.V4.Tactics.wpTerm_br_erased_eq (A := SpqrArch P ext (fun o _ => onExit o)) ?_ (hCont r0))
      refine congrArg (List.cons (Val.int .w64 r0)) ?_; apply List.ext_getElem (by simp); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
      rw [envGet_eq_getElem _ _ (by simp), List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_reverse]
      congr 1; simp at hi2 ⊢; omega

/-- Verification of `spqr::encode_varint` (`spqrEncodeVarintSpec`) with dynamic `RawVec<u8>::grow_one`. -/
public theorem spqr_encode_varint_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (val vecPtr bufPtr0 : BitVec 64) (oldCap maxReq : Nat) (bs : List (BitVec 8)) (pa0 sa0 growStackNeed : Nat)
    (hpl : SpqrMsgVarintPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrEncodeVarintAtom pl)
    (hgrow_fresh : ∀ oldPtr phys slots, AbiCallOk onExit (pl.symAddr extGrowOneU8Sym) ctx (rawVecGrowOneU8FreshSpec m.Heap m.Block vecPtr oldPtr phys slots growStackNeed))
    (hgrow_realloc : ∀ oldPtr oldCap0 curBs phys slots, AbiCallOk onExit (pl.symAddr extGrowOneU8Sym) ctx (rawVecGrowOneU8ReallocSpec m.Heap m.Block vecPtr oldPtr oldCap0 curBs phys slots growStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrEncodeVarintAtom.id) ctx (spqrEncodeVarintSpec m.Heap m.Block val vecPtr bufPtr0 oldCap maxReq bs pa0 sa0 growStackNeed) := by
  let ext := encodeVarintExt pl m.Heap m.Block vecPtr growStackNeed
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := spqrEncodeVarint_l1, cc := 0 }
  let stackOf : SymId → Nat := fun s => if s == 0 then 96 + growStackNeed else 80 + (96 + growStackNeed)
  have hVen : ctx ⊢ AtomVeneersLoaded spqrEncodeVarintAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    rcases spqrEncodeVarintAtom_reloc_offs r hr with h | h | h | h | h | h | h | h | h | h <;> rw [h]
    exacts [hpl.ven_ev_54, hpl.ven_ev_9c, hpl.ven_ev_e4, hpl.ven_ev_12c, hpl.ven_ev_170,
      hpl.ven_ev_1a0, hpl.ven_ev_1e0, hpl.ven_ev_210, hpl.ven_ev_240, hpl.ven_ev_268]
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    rintro s cId c sig sp ⟨rfl, rfl, hsp⟩ hCc hSig
    have hcEq : c = aapcs64CallConv 1 1 0 0 false := by rw [show ext.callConvs.lookup 1 = some _ from rfl] at hCc; injection hCc with h; exact h.symm
    subst hcEq
    have hSigEq : sig = AtomSep.ABI.V2.CallSig.c 1 1 (96 + growStackNeed) .sysv := by
      simp only [stackOf, beq_self_eq_true, ↓reduceIte] at hSig
      rw [show ProofLib.Arm64.V4.callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (96 + growStackNeed) .sysv = some _ from rfl] at hSig
      injection hSig with h; exact h.symm
    subst hSigEq
    rcases hsp with ⟨oldPtr, phys, slots, rfl⟩ | ⟨oldPtr, oldCap0, curBs, phys, slots, rfl⟩
    · exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 1) (nRets := 1) (stackNeed := 96 + growStackNeed)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hgrow_fresh oldPtr phys slots) (by decide) (by decide)
    · exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 1) (nRets := 1) (stackNeed := 96 + growStackNeed)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hgrow_realloc oldPtr oldCap0 curBs phys slots) (by decide) (by decide)
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt spqrEncodeVarint_ccTable_0 fun envCtx hSym _ _ hCalls =>
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit spqrEncodeVarintAtom pl ctx spqrEncodeVarint_ccTable
        spqrEncodeVarint_cc spqrEncodeVarint_hints spqrEncodeVarint_l1 envCtx (96 + growStackNeed) (fun _ => 96 + growStackNeed)
        rfl (fun _ h => h) hcode hVen spqrEncodeVarint_atom_ok spqrEncodeVarint_no_tpidr (fun _ _ => Nat.le_refl _) ?_).forget
    intro desc calleeCc sig spec hMem hCc hSig hCall
    have hd : desc = { sym := 0, target := .sym extGrowOneU8Sym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } := by
      simpa [spqrEncodeVarint_hints, extGrowOneU8Sym] using hMem
    subst hd; exact ⟨rfl, by simpa [hSym, ext, encodeVarintExt, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using hCalls 0 1 calleeCc sig spec hCc hSig hCall⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked spqrEncodeVarint_ccTable_0 (by show 80 + (96 + growStackNeed) ≤ 176 + growStackNeed; omega)
    (fun | [a0, a1] => ⌜a0 = val ∧ a1 = vecPtr ∧ vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧
        4 * oldCap ≤ maxReq ∧ 16 ≤ maxReq ∧ maxReq ≤ MAX_MALLOC_REQ ∧ 2 * varintStepPhys maxReq ≤ pa0 ∧ 72 ≤ sa0⌝ ∗
        SpqrMsgVecOwn m.Block vecPtr bufPtr0 oldCap bs ∗ m.Heap pa0 sa0 | _ => ⌜False⌝)
    (fun _ _ => SpqrByteVecOwn m.Block vecPtr .full (encodeVarint val bs) ∗
      ∃ₛ pa' sa' : Nat, ⌜pa0 - 2 * varintStepPhys maxReq ≤ pa' ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap pa' sa')
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  refine Entails.trans (AtomSep.sepConj_elim_right ctx _) (wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_)
  apply pure_sepConj_elim_left; rintro ⟨ha0, ha1, hvecNe, hvecAl, h4, h16, hmax, hp0, hs0⟩; subst a0; subst a1
  dsimp only [SpqrMsgVecOwn]
  refine Entails.trans (by simp only [AtomSep.sepConj_assoc]; exact Entails.rfl) ?_
  apply pure_sepConj_elim_left; rintro ⟨hvec24, hle0, holdCap63, hbufNe0, hbufBd0⟩
  have hvec16 : vecPtr.toNat + 16 ≤ 2 ^ 64 := by omega
  have henc_le10 := encodeVarint_len_le_add10 val bs
  have elimPost : ∀ {P : BitVec 64 → Prop} {Q : BitVec 64 → SepProp} {F R : SepProp},
      (∀ newPtr, P newPtr → (Q newPtr ∗ F) ⊢ R) → ((∃ₛ newPtr, ⌜P newPtr⌝ ∗ Q newPtr) ∗ F) ⊢ R := fun h =>
    Entails.trans (by simp only [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (AtomSep.sepExists_elim fun newPtr =>
      Entails.trans (by simp only [AtomSep.sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left (h newPtr)))
  let M : EncodeMode P ext (fun o _ => onExit o) spqrEncodeVarint_l1 ab vecPtr val bs
      (fun rv => matchGprList 1 rv (fun _ => SpqrByteVecOwn m.Block vecPtr .full (encodeVarint val bs) ∗
        ∃ₛ pa' sa' : Nat, ⌜pa0 - 2 * varintStepPhys maxReq ≤ pa' ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap pa' sa')) :=
    { hAgree := fun _ _ => rfl, Extra := fun _ _ => Nat × Nat
      extraProp := fun bp c e => (if c = 0 then emp else m.Block bp c) ∗ m.Heap e.1 e.2
      inv := fun bp c e cur => cur.length ≤ c ∧ bp ≠ 0#64 ∧ bp.toNat + c ≤ 2 ^ 64 ∧ VarintGrowInv oldCap bs.length maxReq pa0 sa0 c e.1 e.2
      inv_le := fun ⟨hle, hne, hbd, hgi⟩ => ⟨hle, hgi.1, hne, hbd⟩
      inv_push := fun ⟨_, hne, hbd, hgi⟩ hlt => ⟨by simp; omega, hne, hbd, hgi⟩
      finish := fun {bp c e cur _} ⟨hle, hne, hbd, hgi⟩ henc hpos => by
        obtain ⟨hpa_f, hsa_f⟩ := grow_inv_final_bounds hgi; dsimp only [matchGprList]; rw [← henc]
        have hown : (ptsToU64 vecPtr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (vecPtr + 8#64) .full bp ∗ ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
            ptsTo bp .full cur ∗ ptsToUninit (bp + BitVec.ofNat 64 cur.length) (c - cur.length) ∗ m.Block bp c) ⊢ SpqrByteVecOwn m.Block vecPtr .full cur := by
          unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ bp)
          simp only [show c ≠ 0 by omega, ↓reduceIte]; exact pure_sepConj_intro_left ⟨hvec24, hle, hgi.1, hne, hbd⟩ (by sep_perm)
        have hheap : m.Heap e.1 e.2 ⊢ (∃ₛ pa' sa' : Nat, ⌜pa0 - 2 * varintStepPhys maxReq ≤ pa' ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap pa' sa') :=
          Entails.trans (pure_sepConj_intro_left ⟨hpa_f, hsa_f⟩ Entails.rfl)
            (Entails.trans (sepExists_intro (fun sa' => ⌜pa0 - 2 * varintStepPhys maxReq ≤ e.1 ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap e.1 sa') e.2)
              (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - 2 * varintStepPhys maxReq ≤ pa' ∧ sa0 - 72 ≤ sa'⌝ ∗ m.Heap pa' sa') e.1))
        simp only [show c ≠ 0 by omega, ↓reduceIte]; exact Entails.trans (by sep_perm) (sepConj_mono hown hheap)
      grow := fun {b bp c e cur rest} hb hLen ⟨hle, hne, hbd, hgi⟩ heq hlt_enc hk => by
        rcases e with ⟨pa, sa⟩; unfold varintBufMem
        by_cases hc0 : c = 0
        · subst hc0; have hn0 : bs.length = 0 := by rcases hgi.2 with ⟨h0, _⟩ | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ <;> omega
          have hnil : cur = [] := List.eq_nil_of_length_eq_zero heq
          have ⟨hmp, hms, hgi1⟩ := grow_inv_fresh h4 h16 hmax hp0 hs0 hn0 hgi; simp only [↓reduceIte]
          refine spqr_call_blk_step (P := P) (ext := ext) rfl ⟨rfl, rfl, Or.inl ⟨bp, pa, sa, rfl⟩⟩ hb hLen
            (F := ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length)) ?_ fun r0 => ?_
          · dsimp only [rawVecGrowOneU8FreshSpec]; exact Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hvecNe, hvecAl, hvec16, hmp, hms⟩ Entails.rfl) Entails.rfl)
          · dsimp only [rawVecGrowOneU8FreshSpec]; refine elimPost fun newPtr ⟨hne1, _, _, hbd1⟩ =>
              Entails.trans ?_ (hk newPtr 8 (pa - mallocPhysCost 8, sa - mallocSlotsCost 8) r0 ⟨by omega, hne1, hbd1, hgi1⟩ (by omega))
            unfold varintBufMem; simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte, hnil, List.length_nil]
            rw [ptsTo_nil newPtr .full, emp_sepConj]; simp only [BitVec.add_zero, Nat.sub_zero]; sep_perm
        · have hc_pos : 0 < c := by omega
          have ⟨hnewMax, hrp, hrs, hc_lt_new, hgi1⟩ := grow_inv_realloc h4 h16 hmax hp0 hs0 hle0 hc_pos (by omega) hgi; simp only [hc0, ↓reduceIte]
          refine spqr_call_blk_step (P := P) (ext := ext) rfl ⟨rfl, rfl, Or.inr ⟨bp, c, cur, pa, sa, rfl⟩⟩ hb hLen
            (F := ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length)) ?_ fun r0 => ?_
          · dsimp only [rawVecGrowOneU8ReallocSpec]; exact Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hvecNe, hvecAl, hvec16, hc_pos, hne, hle, hnewMax, hrp, hrs⟩ Entails.rfl) Entails.rfl)
          · dsimp only [rawVecGrowOneU8ReallocSpec]; refine elimPost fun newPtr ⟨hne1, _, _, hbd1⟩ =>
              Entails.trans ?_ (hk newPtr (rawVecGrowOneU8Cap c)
                (pa - reallocPhysCost (rawVecGrowOneU8Cap c) + freePhysRefund c, sa - reallocSlotsCost (rawVecGrowOneU8Cap c)) r0 ⟨by omega, hne1, hbd1, hgi1⟩ (by omega))
            unfold varintBufMem; simp only [show rawVecGrowOneU8Cap c ≠ 0 by omega, ↓reduceIte]; sep_perm }
  refine Entails.trans ?_ (encode_varint_v5_main M (e := (pa0, sa0)) ⟨hle0, hbufNe0, hbufBd0, holdCap63, Or.inl ⟨rfl, rfl, rfl⟩⟩)
  unfold EncodeMode.vecMem varintBufMem; dsimp [M]; by_cases h0 : oldCap = 0 <;> simp only [h0, ↓reduceIte] <;> sep_perm

end PrivateImpl

end LibsignalBinary.Proofs.Spqr.MsgVarint
