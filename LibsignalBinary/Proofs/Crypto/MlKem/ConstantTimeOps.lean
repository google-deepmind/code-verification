/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect -- proof-setup: allow-public-import

/-!
# `libcrux_ml_kem::constant_time_ops` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps`)

Re-exports `ConstantTimeSelect` (`inz`, `is_non_zero`, `select_ct`, `select_shared_secret_in_constant_time`)
and proves `0-sorry` `AbiCallOk` contracts for `compare`, `compare_ciphertexts_in_constant_time`, and
`compare_ciphertexts_select_shared_secret_in_constant_time` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved Dfrac SepProp Entails Reaches ptsTo
  ptsTo_append ptsToU128 ptsToUninit regsOwn StackBelow sepConj_assoc sepConj_comm
  sepConj_left_comm stackFrameSplitTac stackFrameJoinTac step_atom_tail_jump26_conseq)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (
  ctIsNonZero ubfm_beq_self IsNonZeroCtx isNonZeroSpec is_non_zero_atom_ok
  SelectCtCtx selectCt32Spec SelectSharedSecretCtx selectSharedSecretSpec
  selectSharedSecretSpec_frameX30 select_shared_secret_atom_ok reaches_mono_pre_flip
)

/-! ## 3. `constant_time_ops::compare` & `compare_ciphertexts_in_constant_time` -/

private theorem leBytes128_word128OfBytesLE_len16 (c : List (BitVec 8)) (hc : c.length = 16) :
    leBytes128 (word128OfBytesLE c 0) = c := by
  rcases c with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp only [List.length_cons, List.length_nil] at hc; omega) | (
    dsimp only [leBytes128, leBytes64, leBytes32, leBytes16,
      word128OfBytesLE, word64OfBytesLE, word32OfBytesLE,
      List.append_cons, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i8 <;>
        first | omega | (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; rfl)))

private theorem ptsTo_split32_head (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (h32 : 32 ≤ xs.length) (hbnd : xs.length ≤ 2 ^ 64) :
    ptsTo p dq xs =
      (ptsToU128 p dq (word128OfBytesLE (xs.take 16) 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE ((xs.drop 16).take 16) 0) ∗
       ptsTo (p + 32#64) dq (xs.drop 32)) := by
  have hxs : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have h1 : xs.drop 16 = (xs.drop 16).take 16 ++ (xs.drop 16).drop 16 :=
      (List.take_append_drop 16 (xs.drop 16)).symm
    rw [List.drop_drop] at h1
    calc xs = xs.take 16 ++ xs.drop 16 := (List.take_append_drop 16 xs).symm
      _ = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by rw [← h1]
  have ht1 : (xs.take 16).length = 16 := by simp [List.length_take]; omega
  have ht2 : ((xs.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have hd32 : (xs.drop 32).length = xs.length - 32 := List.length_drop
  conv => lhs; rw [hxs]
  rw [ptsTo_append (by rw [ht1, List.length_append, ht2, hd32]; omega),
      ptsTo_append (by rw [ht2, hd32]; omega)]
  dsimp only [ptsToU128]
  rw [leBytes128_word128OfBytesLE_len16 (xs.take 16) ht1,
      leBytes128_word128OfBytesLE_len16 ((xs.drop 16).take 16) ht2,
      show BitVec.ofNat 64 (xs.take 16).length = 16#64 by rw [ht1],
      show (p + 16#64) + BitVec.ofNat 64 ((xs.drop 16).take 16).length = p + 32#64 by
        rw [ht2, BitVec.add_assoc]; rfl]

private theorem bv128_or_eq_zero_iff (a b : BitVec 128) :
    (a ||| b) = 0#128 ↔ a = 0#128 ∧ b = 0#128 := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa only [BitVec.getLsbD_zero] using hi.1
    · have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa only [BitVec.getLsbD_zero] using hi.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv128_xor_eq_zero_iff (a b : BitVec 128) :
    (a ^^^ b) = 0#128 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl; simp

private theorem xor_or_zero_iff (v0 v1 q2 q3 q4 q5 : BitVec 128) :
    (((q4 ^^^ q2 ||| v0) ||| (q5 ^^^ q3 ||| v1)) == 0#128) =
      (((v0 ||| v1) == 0#128) && (q2 == q4) && (q3 == q5)) := by
  have hiff :
      ((q4 ^^^ q2 ||| v0) ||| (q5 ^^^ q3 ||| v1)) = 0#128 ↔
        (v0 ||| v1) = 0#128 ∧ q2 = q4 ∧ q3 = q5 := by
    simp only [bv128_or_eq_zero_iff, bv128_xor_eq_zero_iff]
    exact ⟨fun ⟨⟨h42, hv0⟩, ⟨h53, hv1⟩⟩ => ⟨⟨hv0, hv1⟩, h42.symm, h53.symm⟩,
           fun ⟨⟨hv0, hv1⟩, h24, h35⟩ => ⟨⟨h24.symm, hv0⟩, ⟨h35.symm, hv1⟩⟩⟩
  cases hL : (((q4 ^^^ q2 ||| v0) ||| (q5 ^^^ q3 ||| v1)) == 0#128) <;>
    cases hV : ((v0 ||| v1) == 0#128) <;>
    cases h2 : (q2 == q4) <;>
    cases h3 : (q3 == q5) <;>
    simp_all [beq_iff_eq, beq_eq_false_iff_ne]

private theorem horiz_or128_zero_iff (v0 v1 : BitVec 128) :
    let u := v1 ||| v0
    let extHi : BitVec 128 := ((u ++ u) >>> 64).truncate 128
    let d0 : BitVec 64 := (u.truncate 64) ||| (extHi.truncate 64)
    let x8_1 : BitVec 64 := d0 ||| (d0 >>> 32)
    let x8_2 : BitVec 64 := x8_1 ||| (x8_1 >>> 16)
    ((x8_2 ||| (x8_2 >>> 8)).truncate 8 == 0#8) = ((v0 ||| v1) == 0#128) := by
  intro u extHi d0 x8_1 x8_2
  by_cases hu : (v0 ||| v1) = 0#128
  · have hu' : u = 0#128 := by dsimp only [u]; rw [BitVec.or_comm]; exact hu
    have hw : (x8_2 ||| (x8_2 >>> 8)).truncate 8 = 0#8 := by
      dsimp only [x8_2, x8_1, d0, extHi]
      rw [hu']
      decide
    simp [hu, hw]
  · have huf : ((v0 ||| v1) == 0#128) = false := beq_false_of_ne hu
    rw [huf, beq_eq_false_iff_ne]
    intro hw0
    apply hu
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hbit := congrArg (·.getLsbD (b % 8)) hw0
    have hlt8 : b % 8 < 8 := Nat.mod_lt b (by decide)
    have _hdiv16 : b / 8 < 16 := by omega
    have hb_decomp : b = 8 * (b / 8) + b % 8 := (Nat.div_add_mod b 8).symm
    dsimp only [x8_2, x8_1, d0, extHi, u] at hbit
    simp only [BitVec.getLsbD_setWidth, hlt8, show b % 8 < 64 by omega,
      show b % 8 < 128 by omega, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero] at hbit
    rcases hq : b / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q16
    all_goals first | omega | (
      simp only [Bool.or_eq_false_iff] at hbit
      rcases h : b % 8 with _ | _ | _ | _ | _ | _ | _ | _ | r8
      all_goals first | omega | (
        rw [hq, h] at hb_decomp
        subst hb_decomp
        simp_all))

private theorem trunc8_zext64_32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem trunc32_zext64_32 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem trunc32_or64 (x y : BitVec 64) :
    BitVec.truncate 32 (x ||| y) = BitVec.truncate 32 x ||| BitVec.truncate 32 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc8_or32 (x y : BitVec 32) :
    BitVec.truncate 8 (x ||| y) = BitVec.truncate 8 x ||| BitVec.truncate 8 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc8_trunc32 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 32 by omega, decide_true, Bool.true_and]

private theorem trunc8_or64 (x y : BitVec 64) :
    BitVec.truncate 8 (x ||| y) = BitVec.truncate 8 x ||| BitVec.truncate 8 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc64_or128 (x y : BitVec 128) :
    BitVec.truncate 64 (x ||| y) = BitVec.truncate 64 x ||| BitVec.truncate 64 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- Persistent code context for `compare` and `compare_ciphertexts_in_constant_time`. -/
@[expose] def CompareCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
  IsNonZeroCtx pl

/-- AAPCS64 contract for `constant_time_ops::compare` on `32 * n`-byte slices (`1 ≤ n ≤ 63`). -/
@[expose] def compare32Spec (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜1 ≤ n ∧ n ≤ 63 ∧ lhs.length = 32 * n ∧ rhs.length = 32 * n ∧
      rb.x1 = BitVec.ofNat 64 (32 * n) ∧ rb.x3 = BitVec.ofNat 64 (32 * n)⌝ ∗
    ptsTo rb.x0 dqL lhs ∗
    ptsTo rb.x2 dqR rhs
  post := fun rb rb' =>
    ptsTo rb.x0 dqL lhs ∗
    ptsTo rb.x2 dqR rhs ∗
    ⌜rb'.x0 = if lhs == rhs then 0#64 else 1#64⌝

theorem compare32Spec_frameX16 (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (compare32Spec n dqL dqR lhs rhs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem compare32Spec_frameX30 (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (compare32Spec n dqL dqR lhs rhs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem mul32_and_7e0_fin :
    ∀ k : Fin 64, BitVec.ofNat 64 (32 * k.val) &&& 2016#64 = BitVec.ofNat 64 (32 * k.val) := by
  decide

private theorem mul32_gt_sub1_fin :
    ∀ k : Fin 64, 0 < k.val →
      decide (BitVec.ofNat 64 (32 * k.val) ≤ BitVec.ofNat 64 (32 * k.val) - 1#64) = false := by
  decide

private theorem mul32_sub32_ne_zero_fin :
    ∀ k : Fin 64, 2 ≤ k.val →
      (Carbon.subPState (BitVec.ofNat 64 (32 * k.val)) 32#64).z = false := by
  decide

private theorem word128_beq_iff_slice16 {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    (word128OfBytesLE a 0 == word128OfBytesLE b 0) = (a == b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : word128OfBytesLE a 0 ≠ word128OfBytesLE b 0 := by
      intro hw
      apply hab
      calc a = leBytes128 (word128OfBytesLE a 0) := (leBytes128_word128OfBytesLE_len16 a ha).symm
        _ = leBytes128 (word128OfBytesLE b 0) := by rw [hw]
        _ = b := leBytes128_word128OfBytesLE_len16 b hb
    simp [beq_false_of_ne hab, beq_false_of_ne hne]

private theorem list_beq_split32 {xs ys : List (BitVec 8)}
    (hx : 32 ≤ xs.length) (hy : ys.length = xs.length) :
    (xs == ys) =
      ((xs.take 16 == ys.take 16) &&
       ((xs.drop 16).take 16 == (ys.drop 16).take 16) &&
       (xs.drop 32 == ys.drop 32)) := by
  have hxs : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have h1 : xs.drop 16 = (xs.drop 16).take 16 ++ (xs.drop 16).drop 16 :=
      (List.take_append_drop 16 (xs.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 xs).symm.trans (congrArg (xs.take 16 ++ ·) h1)
  have hys : ys = ys.take 16 ++ ((ys.drop 16).take 16 ++ ys.drop 32) := by
    have h1 : ys.drop 16 = (ys.drop 16).take 16 ++ (ys.drop 16).drop 16 :=
      (List.take_append_drop 16 (ys.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 ys).symm.trans (congrArg (ys.take 16 ++ ·) h1)
  have ht1x : (xs.take 16).length = 16 := by simp [List.length_take]; omega
  have ht1y : (ys.take 16).length = 16 := by simp [List.length_take]; omega
  have ht2x : ((xs.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have ht2y : ((ys.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  by_cases h1 : xs.take 16 = ys.take 16
  · by_cases h2 : (xs.drop 16).take 16 = (ys.drop 16).take 16
    · by_cases h3 : xs.drop 32 = ys.drop 32
      · have heq : xs = ys := by rw [hxs, hys, h1, h2, h3]
        simp [heq]
      · have hne : xs ≠ ys := by intro heq; apply h3; rw [heq]
        simp [beq_false_of_ne hne, h1, h2, beq_false_of_ne h3]
    · have hne : xs ≠ ys := by intro heq; apply h2; rw [heq]
      simp [beq_false_of_ne hne, h1, beq_false_of_ne h2]
  · have hne : xs ≠ ys := by intro heq; apply h1; rw [heq]
    simp [beq_false_of_ne hne, beq_false_of_ne h1]

private theorem compare_loop_reaches
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqL dqR : Dfrac} {post : BitVec 64 → SepProp} :
    ∀ (rem : Nat) (R : SepProp) (rbCur : Carbon.MachineRegs) (pL pR : BitVec 64)
      (accEq : Bool) (lhsRem rhsRem : List (BitVec 8)),
      1 ≤ rem → rem ≤ 63 →
      lhsRem.length = 32 * rem →
      rhsRem.length = 32 * rem →
      rbCur.x12 = pL + 16#64 →
      rbCur.x8 = pR + 16#64 →
      rbCur.x13 = BitVec.ofNat 64 (32 * rem) →
      ((rbCur.simd.v0 ||| rbCur.simd.v1) == 0#128) = accEq →
      (∀ rbEnd : Carbon.MachineRegs,
        CalleeSavedPreserved rbCur rbEnd →
        rbEnd.x1 = rbCur.x1 →
        rbEnd.x10 = rbCur.x10 →
        rbEnd.x30 = rbCur.x30 →
        ((rbEnd.simd.v0 ||| rbEnd.simd.v1) == 0#128) = (accEq && (lhsRem == rhsRem)) →
        Reaches onExit
          (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id + 0x5c#64)
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbEnd ∗ ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R)
          post) →
      Reaches onExit
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id + 0x34#64)
        (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          regsOwn rbCur ∗ ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R)
        post
  | 0, _, _, _, _, _, _, _, hge, _, _, _, _, _, _, _, _ => by omega
  | 1, R, rbCur, pL, pR, accEq, lhsRem, rhsRem, _, _, hlLen, hrLen, hx12, hx8, hx13, hacc, hcont => by
    have hsplitL := ptsTo_split32_head pL dqL lhsRem (by omega) (by omega)
    have hsplitR := ptsTo_split32_head pR dqR rhsRem (by omega) (by omega)
    rw [hsplitL, hsplitR]
    have hrearr :
        (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          regsOwn rbCur ∗
          (ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
           ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
           ptsTo (pL + 32#64) dqL (lhsRem.drop 32)) ∗
          (ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
           ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗
           ptsTo (pR + 32#64) dqR (rhsRem.drop 32)) ∗ R) =
        (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          regsOwn rbCur ∗
          ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
          ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
          ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
          ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗
          ptsTo (pL + 32#64) dqL (lhsRem.drop 32) ∗
          ptsTo (pR + 32#64) dqR (rhsRem.drop 32) ∗ R) := by sep_perm
    rw [hrearr]
    have hrb_eta : rbCur = { rbCur with x12 := pL + 16#64, x8 := pR + 16#64, x13 := 32#64 } := by
      have hx13' : rbCur.x13 = 32#64 := hx13
      cases rbCur; dsimp only at hx12 hx8 hx13'; subst hx12 hx8 hx13'; rfl
    rw [hrb_eta]
    sym_steps 10
    have hback :
        ∀ rbEnd : Carbon.MachineRegs,
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbEnd ∗
            ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
            ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗
            ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
            ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
            ptsTo (pL + 32#64) dqL (lhsRem.drop 32) ∗
            ptsTo (pR + 32#64) dqR (rhsRem.drop 32) ∗ R) =
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbEnd ∗ ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R) := by
      intro rbEnd
      rw [hsplitL, hsplitR]
      sep_perm
    rw [hback]
    refine hcont _ {} rfl rfl rfl ?_
    rw [xor_or_zero_iff, hacc,
        word128_beq_iff_slice16 (by simp [List.length_take]; omega) (by simp [List.length_take]; omega),
        word128_beq_iff_slice16 (by simp [List.length_take, List.length_drop]; omega)
          (by simp [List.length_take, List.length_drop]; omega),
        list_beq_split32 (xs := lhsRem) (ys := rhsRem) (by omega) (by omega)]
    have hdl : lhsRem.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
    have hdr : rhsRem.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdl, hdr]
    simp only [beq_self_eq_true, Bool.and_true, Bool.and_assoc]
  | rem' + 2, R, rbCur, pL, pR, accEq, lhsRem, rhsRem, _, hle, hlLen, hrLen, hx12, hx8, hx13, hacc, hcont => by
    have hsplitL := ptsTo_split32_head pL dqL lhsRem (by omega) (by omega)
    have hsplitR := ptsTo_split32_head pR dqR rhsRem (by omega) (by omega)
    rw [hsplitL, hsplitR]
    have hrearr :
        (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          regsOwn rbCur ∗
          (ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
           ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
           ptsTo (pL + 32#64) dqL (lhsRem.drop 32)) ∗
          (ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
           ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗
           ptsTo (pR + 32#64) dqR (rhsRem.drop 32)) ∗ R) =
        (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          regsOwn rbCur ∗
          ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
          ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
          ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
          ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗
          ptsTo (pL + 32#64) dqL (lhsRem.drop 32) ∗
          ptsTo (pR + 32#64) dqR (rhsRem.drop 32) ∗ R) := by sep_perm
    rw [hrearr]
    have hrb_eta :
        rbCur =
          { rbCur with
            x12 := pL + 16#64
            x8 := pR + 16#64
            x13 := BitVec.ofNat 64 (32 * (rem' + 2)) } := by
      cases rbCur; dsimp only at hx12 hx8 hx13; subst hx12 hx8 hx13; rfl
    rw [hrb_eta]
    sym_steps
    sym_branch hbr
    · -- Taken branch: loops back to 0x34 with `rem' + 1`!
      have hframe_step :
          ∀ rbMid : Carbon.MachineRegs,
            (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
              regsOwn rbMid ∗
              ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
              ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗
              ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
              ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
              ptsTo (pL + 32#64) dqL (lhsRem.drop 32) ∗
              ptsTo (pR + 32#64) dqR (rhsRem.drop 32) ∗ R) =
            (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
              regsOwn rbMid ∗
              ptsTo (pL + 32#64) dqL (lhsRem.drop 32) ∗
              ptsTo (pR + 32#64) dqR (rhsRem.drop 32) ∗
              (ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
               ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
               ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
               ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗ R)) := by
        intro _; sep_perm
      rw [hframe_step]
      refine compare_loop_reaches (rem' + 1)
        (ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
         ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
         ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
         ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗ R)
        _ (pL + 32#64) (pR + 32#64)
        (accEq && (lhsRem.take 16 == rhsRem.take 16) &&
          ((lhsRem.drop 16).take 16 == (rhsRem.drop 16).take 16))
        (lhsRem.drop 32) (rhsRem.drop 32)
        (by omega) (by omega)
        (by simp [List.length_drop]; omega)
        (by simp [List.length_drop]; omega)
        (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl)
        (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega)
        (by
          rw [xor_or_zero_iff, hacc,
              word128_beq_iff_slice16 (by simp [List.length_take]; omega)
                (by simp [List.length_take]; omega),
              word128_beq_iff_slice16 (by simp [List.length_take, List.length_drop]; omega)
                (by simp [List.length_take, List.length_drop]; omega)])
        fun rbEnd hcs hx1 hx10 hx30 hv => ?_
      have hback :
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbEnd ∗
            ptsTo (pL + 32#64) dqL (lhsRem.drop 32) ∗
            ptsTo (pR + 32#64) dqR (rhsRem.drop 32) ∗
            (ptsToU128 pL dqL (word128OfBytesLE (lhsRem.take 16) 0) ∗
             ptsToU128 (pL + 16#64) dqL (word128OfBytesLE ((lhsRem.drop 16).take 16) 0) ∗
             ptsToU128 pR dqR (word128OfBytesLE (rhsRem.take 16) 0) ∗
             ptsToU128 (pR + 16#64) dqR (word128OfBytesLE ((rhsRem.drop 16).take 16) 0) ∗ R)) =
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbEnd ∗ ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R) := by
        rw [hsplitL, hsplitR]; sep_perm
      rw [hback]
      refine hcont rbEnd (CalleeSavedPreserved.trans {} hcs) hx1 hx10 hx30 ?_
      rw [hv, list_beq_split32 (xs := lhsRem) (ys := rhsRem) (by omega) (by omega)]
      try simp [Bool.and_assoc]
    · -- Impossible fallthrough when `rem' + 2 ≥ 2`:
      exfalso
      have heq : BitVec.ofNat 64 (32 * (rem' + 2)) = 32#64 := bne_eq_false_iff_eq.mp hbr
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hnat
      omega

set_option linter.unusedVariables false in
theorem compare_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none)
    (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id)
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
        IsNonZeroCtx pl)
      (compare32Spec n dqL dqR lhs rhs) := by
  have hinz : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id)
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
        IsNonZeroCtx pl)
      isNonZeroSpec :=
    AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _) (is_non_zero_atom_ok onExit pl hven_inz)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [compare32Spec]
  have hpure :
      ((CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          IsNonZeroCtx pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 32 ∗
        (⌜1 ≤ n ∧ n ≤ 63 ∧ lhs.length = 32 * n ∧ rhs.length = 32 * n ∧
          rb.x1 = BitVec.ofNat 64 (32 * n) ∧ rb.x3 = BitVec.ofNat 64 (32 * n)⌝ ∗
          ptsTo rb.x0 dqL lhs ∗ ptsTo rb.x2 dqR rhs)) =
      (⌜1 ≤ n ∧ n ≤ 63 ∧ lhs.length = 32 * n ∧ rhs.length = 32 * n ∧
          rb.x1 = BitVec.ofNat 64 (32 * n) ∧ rb.x3 = BitVec.ofNat 64 (32 * n)⌝ ∗
        ((CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            IsNonZeroCtx pl) ∗
          regsOwn rb ∗ StackBelow rb.sp 32 ∗
          ptsTo rb.x0 dqL lhs ∗ ptsTo rb.x2 dqR rhs)) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun ⟨hn1, hn63, hlLen, hrLen, hx1, hx3⟩ => ?_
  dsimp only [IsNonZeroCtx]
  sym_stack_alloc 16
  sym_steps
  sym_branch hbr1
  · exfalso
    have hgt := mul32_gt_sub1_fin ⟨n, by omega⟩ (show 0 < n by omega)
    simp only [hx1, hx3] at hbr1
    exact absurd (hbr1.symm.trans hgt) Bool.noConfusion
  · sym_steps 8
    have hand : rb.x1 &&& 2016#64 = BitVec.ofNat 64 (32 * n) := by
      rw [hx1]; exact mul32_and_7e0_fin ⟨n, by omega⟩
    have hrearr_loop :
        ∀ rbL : Carbon.MachineRegs,
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbL ∗
            ptsTo (rb.sp - 16#64) Dfrac.full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            StackBelow (rb.sp - 16#64) 16 ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl ∗
            ptsTo rb.x0 dqL lhs ∗ ptsTo rb.x2 dqR rhs) =
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            regsOwn rbL ∗
            ptsTo rb.x0 dqL lhs ∗ ptsTo rb.x2 dqR rhs ∗
            (ptsTo (rb.sp - 16#64) Dfrac.full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 16 ∗
              CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
              CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl)) := by
      intro _; sep_perm
    rw [hrearr_loop]
    refine compare_loop_reaches n
      (ptsTo (rb.sp - 16#64) Dfrac.full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        StackBelow (rb.sp - 16#64) 16 ∗
        CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
        CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl)
      _ rb.x0 rb.x2 true lhs rhs hn1 hn63 hlLen hrLen rfl rfl hand
      (show (0#128 ||| 0#128 == 0#128) = true by decide)
      fun rbEnd hcs he_x1 he_x10 he_x30 he_v => ?_
    have he_x1_eq_x10 : rbEnd.x1 = rbEnd.x10 := by
      dsimp only at he_x1 he_x10
      rw [he_x1, he_x10, hand, hx1]
    have hsp_end : rbEnd.sp = rb.sp - 16#64 := hcs.sp_eq
    have hx29_end : rbEnd.x29 = rb.sp - 16#64 := hcs.x29_eq
    have hx30_end : rbEnd.x30 = rb.x30 := he_x30
    rw [show rbEnd = { rbEnd with sp := rb.sp - 16#64, x29 := rb.sp - 16#64, x30 := rb.x30 } by
      cases rbEnd; dsimp only at hsp_end hx29_end hx30_end; subst hsp_end hx29_end hx30_end; rfl]
    sym_steps
    sym_branch hbr2
    · sym_steps
      sym_stack_free
      change Reaches onExit
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id + 0x100#64) _ _
      have htail_ent :
          ∀ rbT : Carbon.MachineRegs,
            (StackBelow rb.sp 32 ∗
              CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
              regsOwn rbT ∗
              ptsTo rb.x0 dqL lhs ∗ ptsTo rb.x2 dqR rhs ∗
              CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
              CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl) ⊢
            ((CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
                IsNonZeroCtx pl) ∗
              regsOwn rbT ∗ StackBelow rb.sp 32 ∗ isNonZeroSpec.pre rbT ∗
              (ptsTo rb.x0 dqL lhs ∗ ptsTo rb.x2 dqR rhs)) := by
        intro rbT
        dsimp [IsNonZeroCtx, isNonZeroSpec]
        sep_frame
      refine Reaches.mono_pre (htail_ent _) ?_
      refine step_atom_tail_jump26_conseq
        (atom := rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom)
        (off := 0x100)
        (r := {
          offset := 0x100
          kind := .jump26
          target := .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0
          addend := 0 })
        (rb0 := rb)
        (spec := isNonZeroSpec)
        (Carbon.sepConj_elim_left _ _)
        (by atom_decide) rfl rfl rfl (by atom_decide) (by decide)
        rfl
        { x19_eq := hcs.x19_eq, x20_eq := hcs.x20_eq, x21_eq := hcs.x21_eq, x22_eq := hcs.x22_eq,
          x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
          x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
          d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
          d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
        hsp (Nat.le_refl 32)
        (by simpa [Carbon.ObjLink.LinkPlacement.callTarget, hven_cmp,
          Carbon.ObjLink.LinkPlacement.targetBase] using hinz)
        fun rb' _ => ?_
      dsimp only [isNonZeroSpec, IsNonZeroCtx]
      simp only [ubfm_beq_self, ↓reduceIte]
      have hz0 : ∀ X : BitVec 64, BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| X = X :=
        fun _ => BitVec.zero_or
      rw [hz0]
      have hhz := horiz_or128_zero_iff rbEnd.simd.v0 rbEnd.simd.v1
      dsimp only at hhz
      simp only [Bool.true_and] at he_v
      rw [he_v] at hhz
      unfold ctIsNonZero
      simp only [trunc64_or128] at hhz
      simp only [trunc8_zext64_32, trunc32_zext64_32, trunc32_or64,
        trunc8_or32, trunc8_trunc32, ← trunc8_or64, trunc64_or128]
      rw [hhz]
      sep_frame
    · exfalso
      rw [he_x1_eq_x10] at hbr2
      simp at hbr2

/-- AAPCS64 contract for `compare_ciphertexts_in_constant_time`. -/
@[expose] def compareCiphertextsSpec (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiSpec :=
  { compare32Spec n dqL dqR lhs rhs with stackNeed := 64 }

theorem compareCiphertextsSpec_frameX16 (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (compareCiphertextsSpec n dqL dqR lhs rhs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem compareCiphertextsSpec_frameX30 (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (compareCiphertextsSpec n dqL dqR lhs rhs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem compare_ciphertexts_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none)
    (hven_cc : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id 0x0c = none)
    (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id)
      (CompareCtx pl)
      (compareCiphertextsSpec n dqL dqR lhs rhs) := by
  have hcmp : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id)
      (CompareCtx pl) (compare32Spec n dqL dqR lhs rhs) :=
    AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _)
      (compare_atom_ok onExit pl hven_inz hven_cmp n dqL dqR lhs rhs)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [compareCiphertextsSpec, compare32Spec, CompareCtx, IsNonZeroCtx] at hcmp ⊢
  sym_stack_alloc 32
  sym_steps
  sym_call hcmp
  sym_steps
  sym_stack_free
  sym_ret
  rcases h : (lhs == rhs) <;> simp_all [beq_iff_eq, beq_eq_false_iff_ne]

/-! ## 4. `compare_ciphertexts_select_shared_secret_in_constant_time` -/

/-- Full persistent code context for `constant_time_ops`. -/
@[expose] def ConstantTimeOpsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
  IsNonZeroCtx pl

instance instSepPersistentConstantTimeOpsCtx (pl : LinkPlacement) :
    Carbon.SepPersistent (ConstantTimeOpsCtx pl) := by
  unfold ConstantTimeOpsCtx IsNonZeroCtx
  infer_instance

/-- AAPCS64 contract for `compare_ciphertexts_select_shared_secret_in_constant_time`:
    compares `32 * n`-byte ciphertexts `(lhsCt @ rb.x1, rhsCt @ rb.x3)` and writes
    `if lhsCt == rhsCt then lhsSs else rhsSs` (`32` bytes) to sret `rb.x0`. -/
@[expose] def compareCiphertextsSelectSharedSecretSpec (n : Nat)
    (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜1 ≤ n ∧ n ≤ 63 ∧ lhsCt.length = 32 * n ∧ rhsCt.length = 32 * n ∧
      lhsSs.length = 32 ∧ rhsSs.length = 32 ∧
      rb.x2 = BitVec.ofNat 64 (32 * n) ∧ rb.x4 = BitVec.ofNat 64 (32 * n)⌝ ∗
    ptsTo rb.x1 dqCtL lhsCt ∗
    ptsTo rb.x3 dqCtR rhsCt ∗
    ptsTo rb.x5 dqSsL lhsSs ∗
    ptsTo rb.x6 dqSsR rhsSs ∗
    ptsToUninit rb.x0 32
  post := fun rb _ =>
    ptsTo rb.x1 dqCtL lhsCt ∗
    ptsTo rb.x3 dqCtR rhsCt ∗
    ptsTo rb.x5 dqSsL lhsSs ∗
    ptsTo rb.x6 dqSsR rhsSs ∗
    ptsTo rb.x0 .full (if lhsCt == rhsCt then lhsSs else rhsSs)

theorem compareCiphertextsSelectSharedSecretSpec_frameX16 (n : Nat)
    (dqCtL dqCtR dqSsL dqSsR : Dfrac) (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    (compareCiphertextsSelectSharedSecretSpec n dqCtL dqCtR dqSsL dqSsR
      lhsCt rhsCt lhsSs rhsSs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem compareCiphertextsSelectSharedSecretSpec_frameX30 (n : Nat)
    (dqCtL dqCtR dqSsL dqSsR : Dfrac) (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    (compareCiphertextsSelectSharedSecretSpec n dqCtL dqCtR dqSsL dqSsR
      lhsCt rhsCt lhsSs rhsSs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem compare_ciphertexts_select_shared_secret_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none)
    (hven_cc : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id 0x0c = none)
    (hven_sel : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id 0x24 = none)
    (hven_ss : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id 0x10 = none)
    (hven_top1 : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0x2c = none)
    (hven_top2 : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0x50 = none)
    (n : Nat) (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id)
      (ConstantTimeOpsCtx pl)
      (compareCiphertextsSelectSharedSecretSpec n dqCtL dqCtR dqSsL dqSsR
        lhsCt rhsCt lhsSs rhsSs) := by
  have hctx_cmp : ConstantTimeOpsCtx pl ⊢ CompareCtx pl := by
    dsimp only [ConstantTimeOpsCtx, CompareCtx]; sep_frame
  have hctx_ss : ConstantTimeOpsCtx pl ⊢ SelectSharedSecretCtx pl := by
    dsimp only [ConstantTimeOpsCtx, SelectSharedSecretCtx, SelectCtCtx]; sep_frame
  have hcc : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id)
      (ConstantTimeOpsCtx pl) (compareCiphertextsSpec n dqCtL dqCtR lhsCt rhsCt) :=
    AbiCallOk.mono_ctx hctx_cmp
      (compare_ciphertexts_atom_ok onExit pl hven_inz hven_cmp hven_cc n dqCtL dqCtR lhsCt rhsCt)
  have hss : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id)
      (ConstantTimeOpsCtx pl) (selectSharedSecretSpec dqSsL dqSsR lhsSs rhsSs) :=
    AbiCallOk.mono_ctx hctx_ss
      (select_shared_secret_atom_ok onExit pl hven_inz hven_sel hven_ss dqSsL dqSsR lhsSs rhsSs)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [compareCiphertextsSelectSharedSecretSpec]
  have hpure :
      (ConstantTimeOpsCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 112 ∗
        (⌜1 ≤ n ∧ n ≤ 63 ∧ lhsCt.length = 32 * n ∧ rhsCt.length = 32 * n ∧
          lhsSs.length = 32 ∧ rhsSs.length = 32 ∧
          rb.x2 = BitVec.ofNat 64 (32 * n) ∧ rb.x4 = BitVec.ofNat 64 (32 * n)⌝ ∗
          ptsTo rb.x1 dqCtL lhsCt ∗ ptsTo rb.x3 dqCtR rhsCt ∗
          ptsTo rb.x5 dqSsL lhsSs ∗ ptsTo rb.x6 dqSsR rhsSs ∗ ptsToUninit rb.x0 32)) =
      (⌜1 ≤ n ∧ n ≤ 63 ∧ lhsCt.length = 32 * n ∧ rhsCt.length = 32 * n ∧
          lhsSs.length = 32 ∧ rhsSs.length = 32 ∧
          rb.x2 = BitVec.ofNat 64 (32 * n) ∧ rb.x4 = BitVec.ofNat 64 (32 * n)⌝ ∗
        (ConstantTimeOpsCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 112 ∗
          ptsTo rb.x1 dqCtL lhsCt ∗ ptsTo rb.x3 dqCtR rhsCt ∗
          ptsTo rb.x5 dqSsL lhsSs ∗ ptsTo rb.x6 dqSsR rhsSs ∗ ptsToUninit rb.x0 32)) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun ⟨hn1, hn63, hctL, hctR, hssL, hssR, hx2, hx4⟩ => ?_
  dsimp only [ConstantTimeOpsCtx, IsNonZeroCtx] at hcc ⊢
  sym_stack_alloc 48
  sym_steps
  sym_call hcc
  have hpull_cc :
      ∀ (rb_ret : Carbon.MachineRegs) (P : SepProp),
        (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl ∗
          regsOwn rb_ret ∗ StackBelow (rb.sp - 48#64) 64 ∗
          ptsTo rb.x1 dqCtL lhsCt ∗ ptsTo rb.x3 dqCtR rhsCt ∗
          ⌜rb_ret.x0 = if lhsCt == rhsCt then 0#64 else 1#64⌝ ∗ P) =
        (⌜rb_ret.x0 = if lhsCt == rhsCt then 0#64 else 1#64⌝ ∗
          (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
            CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl ∗
            regsOwn rb_ret ∗ StackBelow (rb.sp - 48#64) 64 ∗
            ptsTo rb.x1 dqCtL lhsCt ∗ ptsTo rb.x3 dqCtR rhsCt ∗ P)) := by
    intro _ _; sep_perm
  rw [hpull_cc]
  refine Reaches.pure_left fun hx0_cc => ?_
  rw [hx0_cc]
  sym_steps
  sym_stack_free
  change Reaches onExit
    (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id + 0x50#64) _ _
  have htail_ent :
      ∀ rbT : Carbon.MachineRegs,
        rbT.x0 = rb.x0 → rbT.x1 = rb.x5 → rbT.x2 = 32#64 → rbT.x3 = rb.x6 →
        (StackBelow rb.sp 112 ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl ∗
          regsOwn rbT ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
          CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl ∗
          ptsTo rb.x1 dqCtL lhsCt ∗ ptsTo rb.x3 dqCtR rhsCt ∗
          ptsTo rb.x5 dqSsL lhsSs ∗ ptsTo rb.x6 dqSsR rhsSs ∗ ptsToUninit rb.x0 32) ⊢
        (ConstantTimeOpsCtx pl ∗ regsOwn rbT ∗ StackBelow rb.sp 112 ∗
          (selectSharedSecretSpec dqSsL dqSsR lhsSs rhsSs).pre rbT ∗
          (ptsTo rb.x1 dqCtL lhsCt ∗ ptsTo rb.x3 dqCtR rhsCt)) := by
    intro rbT h0 h1 h2 h3
    dsimp [ConstantTimeOpsCtx, IsNonZeroCtx, selectSharedSecretSpec, selectCt32Spec]
    rw [h0, h1, h2, h3]
    sep_frame
  refine Reaches.mono_pre (htail_ent _ ?_ ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  · rfl
  refine step_atom_tail_jump26_conseq
    (atom := rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom)
    (off := 0x50)
    (r := {
      offset := 0x50
      kind := .jump26
      target := .atom
        rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id
        0
      addend := 0 })
    (rb0 := rb)
    (spec := selectSharedSecretSpec dqSsL dqSsR lhsSs rhsSs)
    (Carbon.sepConj_elim_left _ _)
    (by atom_decide) rfl rfl rfl (by atom_decide) (by decide)
    rfl
    { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
      d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    hsp (Nat.le_refl 112)
    (by simpa [Carbon.ObjLink.LinkPlacement.callTarget, hven_top2,
      Carbon.ObjLink.LinkPlacement.targetBase] using hss)
    fun rb' _ => ?_
  dsimp only [selectSharedSecretSpec, selectCt32Spec]
  have hsel_eq :
      (BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32
                (if lhsCt == rhsCt then 0#64 else 1#64))))) == 0#8) =
      (lhsCt == rhsCt) := by
    rcases lhsCt == rhsCt <;> rfl
  rw [hsel_eq]
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
