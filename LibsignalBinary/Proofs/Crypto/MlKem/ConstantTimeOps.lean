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
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.MlkemCtCompareDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# `libcrux_ml_kem::constant_time_ops` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps`)

Re-exports `ConstantTimeSelect` (`inz`, `is_non_zero`, `select_ct`, `select_shared_secret_in_constant_time`)
and proves `0-sorry` `AbiCallOk` contracts for `compare` (via ProofLib V2),
`compare_ciphertexts_in_constant_time`, and
`compare_ciphertexts_select_shared_secret_in_constant_time` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CalleeSavedPreserved Dfrac SepProp Entails Reaches ptsTo
  ptsTo_append ptsToUninit regsOwn StackBelow sepConj_assoc sepConj_comm
  sepConj_left_comm stackFrameSplitTac stackFrameJoinTac step_atom_tail_jump26_conseq)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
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
  selectSharedSecretSpec_frameX30 select_shared_secret_atom_ok
)
open GeneratedLean.VDec.MlkemCtCompareDecomp (
  mlkemCtCompareMachCFG mlkemCtCompareHints mlkemCtCompareIR mlkemCtCompare_decompiled
)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  abiToCallSpec1 fnSpecAt_of_abiCallOk_1 liftFn_abiCallOk_liveVen noLiveVen_of_offsets
)

/-! ## 3. `constant_time_ops::compare` & `compare_ciphertexts_in_constant_time` -/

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
    apply BitVec.eq_of_getLsbD_eq; intro i _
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
      dsimp only [x8_2, x8_1, d0, extHi]; rw [hu']; decide
    simp [hu, hw]
  · have huf : ((v0 ||| v1) == 0#128) = false := beq_false_of_ne hu
    rw [huf, beq_eq_false_iff_ne]
    intro hw0; apply hu
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hbit := congrArg (·.getLsbD (b % 8)) hw0
    have hlt8 : b % 8 < 8 := Nat.mod_lt b (by decide)
    have hb_decomp : b = 8 * (b / 8) + b % 8 := (Nat.div_add_mod b 8).symm
    dsimp only [x8_2, x8_1, d0, extHi, u] at hbit
    simp only [BitVec.getLsbD_setWidth, hlt8, show b % 8 < 64 by omega,
      show b % 8 < 128 by omega, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero] at hbit
    rcases hq : b / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q16
    all_goals first | omega | (
      simp only [Bool.or_eq_false_iff] at hbit
      rcases h : b % 8 with _ | _ | _ | _ | _ | _ | _ | _ | r8
      all_goals first | omega | (rw [hq, h] at hb_decomp; subst hb_decomp; simp_all))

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

private theorem trunc64_zext128_64 (x : BitVec 64) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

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

private theorem mul32_and_7e0_fin :
    ∀ k : Fin 64, BitVec.ofNat 64 (32 * k.val) &&& 2016#64 = BitVec.ofNat 64 (32 * k.val) := by
  decide

private theorem mul32_sub1_ls_false_fin :
    ∀ k : Fin 64, 0 < k.val →
      Arm64.ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 (32 * k.val)) (BitVec.ofNat 64 (32 * k.val) - 1#64)) = false := by
  decide

private theorem mul32_sub32_ne_fin :
    ∀ k : Fin 64, 2 ≤ k.val →
      Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (32 * k.val)) 32#64) = true := by
  decide

private theorem word128_beq_iff_slice16 {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    (word128OfBytesLE a 0 == word128OfBytesLE b 0) = (a == b) := by
  have hle : ∀ xs : List (BitVec 8), xs.length = 16 → leBytes128 (word128OfBytesLE xs 0) = xs := by
    intro xs hxs
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : word128OfBytesLE a 0 ≠ word128OfBytesLE b 0 := fun hw =>
      hab (by rw [← hle a ha, hw, hle b hb])
    simp [beq_false_of_ne hab, beq_false_of_ne hne]

private theorem ptsTo_split32_head (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (h32 : 32 ≤ xs.length) (hbnd : xs.length ≤ 2 ^ 64) :
    ptsTo p dq xs =
      (ptsTo p dq (xs.take 16) ∗
       ptsTo (p + 16#64) dq ((xs.drop 16).take 16) ∗
       ptsTo (p + 32#64) dq (xs.drop 32)) := by
  have hxs : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have h1 := (List.take_append_drop 16 (xs.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 xs).symm.trans (congrArg (xs.take 16 ++ ·) h1)
  have ht1 : (xs.take 16).length = 16 := by simp [List.length_take]; omega
  have ht2 : ((xs.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have hd32 : (xs.drop 32).length = xs.length - 32 := List.length_drop
  conv => lhs; rw [hxs]
  rw [ptsTo_append (by rw [ht1, List.length_append, ht2, hd32]; omega),
      ptsTo_append (by rw [ht2, hd32]; omega), ht1, ht2, BitVec.add_assoc,
      show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl]

private theorem list_beq_split32 {xs ys : List (BitVec 8)}
    (_hx : 32 ≤ xs.length) (_hy : ys.length = xs.length) :
    (xs == ys) =
      ((xs.take 16 == ys.take 16) &&
       ((xs.drop 16).take 16 == (ys.drop 16).take 16) &&
       (xs.drop 32 == ys.drop 32)) := by
  have hxs : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have h1 := (List.take_append_drop 16 (xs.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 xs).symm.trans (congrArg (xs.take 16 ++ ·) h1)
  have hys : ys = ys.take 16 ++ ((ys.drop 16).take 16 ++ ys.drop 32) := by
    have h1 := (List.take_append_drop 16 (ys.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 ys).symm.trans (congrArg (ys.take 16 ++ ·) h1)
  by_cases h1 : xs.take 16 = ys.take 16
  · by_cases h2 : (xs.drop 16).take 16 = (ys.drop 16).take 16
    · by_cases h3 : xs.drop 32 = ys.drop 32
      · have heq : xs = ys := by rw [hxs, hys, h1, h2, h3]
        simp [heq]
      · have hne : xs ≠ ys := fun heq => h3 (by rw [heq])
        simp [beq_false_of_ne hne, h1, h2, beq_false_of_ne h3]
    · have hne : xs ≠ ys := fun heq => h2 (by rw [heq])
      simp [beq_false_of_ne hne, h1, beq_false_of_ne h2]
  · have hne : xs ≠ ys := fun heq => h1 (by rw [heq])
    simp [beq_false_of_ne hne, beq_false_of_ne h1]

private abbrev cmpCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemCtCompareMachCFG mlkemCtCompareHints 16

private abbrev compare32CallSpec (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn4 (stackNeed := 32)
    (pre := fun a0 a1 a2 a3 =>
      ⌜1 ≤ n ∧ n ≤ 63 ∧ lhs.length = 32 * n ∧ rhs.length = 32 * n ∧
        a1 = BitVec.ofNat 64 (32 * n) ∧ a3 = BitVec.ofNat 64 (32 * n)⌝ ∗
      ptsTo a0 dqL lhs ∗
      ptsTo a2 dqR rhs)
    (post := fun a0 _ a2 _ r0 =>
      ptsTo a0 dqL lhs ∗
      ptsTo a2 dqR rhs ∗
      ⌜r0 = if lhs == rhs then 0#64 else 1#64⌝)

private theorem compare_chkShape :
    checkFnCallSpecShape mlkemCtCompareMachCFG mlkemCtCompareHints mlkemCtCompareIR
      (CallSig.c 4 1).argLocs (CallSig.c 4 1).retLocs = true := by
  decide

private theorem compare_noLiveVen {pl : LinkPlacement}
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none) :
    ∀ r ∈ rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ mlkemCtCompareMachCFG.liveCallOffsets →
      pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id r.offset = none :=
  noLiveVen_of_offsets [0x100] (fun off hoff => by simp at hoff; subst hoff; exact hven_cmp) (by decide +kernel)

private theorem compare_symAddr_0 (pl : LinkPlacement) :
    (cmpCfg pl).symAddr 0 =
      pl.atomAddr Generated.Crypto.rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtomId := by
  dsimp [cmpCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemCtCompareMachCFG, LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem compare_loop_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dqL dqR : Dfrac} (x1 x10 x11 x0 x9 x2 : BitVec 64) :
    ∀ (rem : Nat) (pL pR : BitVec 64) (v0 v1 : BitVec 128) (accEq : Bool)
      (lhsRem rhsRem : List (BitVec 8)) (R : SepProp),
      1 ≤ rem → rem ≤ 63 →
      lhsRem.length = 32 * rem → rhsRem.length = 32 * rem →
      ((v0 ||| v1) == 0#128) = accEq →
      (∀ v0' v1' : BitVec 128,
        ((v0' ||| v1') == 0#128) = (accEq && (lhsRem == rhsRem)) →
        (ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R) ⊢
        wpBlock onExit (cmpCfg pl) mlkemCtCompareIR ab post 3
          [.v128 v1', .v128 v0', .i64 x1, .i64 x10, .i64 x11, .i64 x0, .i64 x9, .i64 x2]
          tailPost) →
      (ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R) ⊢
      wpBlock onExit (cmpCfg pl) mlkemCtCompareIR ab post 2
        [.i64 (pL + 16#64), .i64 (BitVec.ofNat 64 (32 * rem)), .i64 (pR + 16#64),
         .v128 v0, .v128 v1, .i64 x1, .i64 x10, .i64 x11, .i64 x0, .i64 x9, .i64 x2]
        tailPost := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ h1; omega
  | succ k ih =>
    intro pL pR v0 v1 accEq lhsRem rhsRem R _ hk63 hlLen hrLen hacc hcont
    have hL16a : (lhsRem.take 16).length = 16 := by simp [List.length_take]; omega
    have hL16b : ((lhsRem.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
    have hR16a : (rhsRem.take 16).length = 16 := by simp [List.length_take]; omega
    have hR16b : ((rhsRem.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
    have hsplitL := ptsTo_split32_head pL dqL lhsRem (by omega) (by omega)
    have hsplitR := ptsTo_split32_head pR dqR rhsRem (by omega) (by omega)
    iStart as [hL hR hRfr]
    iDestruct (Entails.of_eq hsplitL) with [hL] as [hL0 hL1 hLRest]
    iDestruct (Entails.of_eq hsplitR) with [hR] as [hR0 hR1 hRRest]
    wp_steps
    rw [show pL + BitVec.ofNat 64 (16 + 18446744073709551600) = pL by
      rw [show BitVec.ofNat 64 (16 + 18446744073709551600) = 0#64 from rfl, BitVec.add_zero]]
    iApply (VDec.V2.wpOps_loadPairQ (dq := dqL) hL16a hL16b)
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    iSplitL [hL0]; · iExact hL0
    iSplitL [hL1]; · iExact hL1
    iIntros [hL0 hL1]
    wp_steps
    rw [show pR + BitVec.ofNat 64 (16 + 18446744073709551600) = pR by
      rw [show BitVec.ofNat 64 (16 + 18446744073709551600) = 0#64 from rfl, BitVec.add_zero]]
    iApply (VDec.V2.wpOps_loadPairQ (dq := dqR) hR16a hR16b)
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    iSplitL [hR0]; · iExact hR0
    iSplitL [hR1]; · iExact hR1
    iIntros [hR0 hR1]
    wp_steps
    let qL0 := word128OfBytesLE (lhsRem.take 16) 0
    let qL1 := word128OfBytesLE ((lhsRem.drop 16).take 16) 0
    let qR0 := word128OfBytesLE (rhsRem.take 16) 0
    let qR1 := word128OfBytesLE ((rhsRem.drop 16).take 16) 0
    have hacc' :
        (((qR0 ^^^ qL0 ||| v0) ||| (qR1 ^^^ qL1 ||| v1)) == 0#128) =
          (accEq && (lhsRem.take 16 == rhsRem.take 16) &&
            ((lhsRem.drop 16).take 16 == (rhsRem.drop 16).take 16)) := by
      have h := xor_or_zero_iff v0 v1 qL0 qL1 qR0 qR1
      rw [hacc, word128_beq_iff_slice16 hL16a hR16a, word128_beq_iff_slice16 hL16b hR16b] at h
      exact h
    have hbackL : (ptsTo pL dqL (lhsRem.take 16) ∗ ptsTo (pL + 16#64) dqL ((lhsRem.drop 16).take 16) ∗
        ptsTo (pL + 32#64) dqL (lhsRem.drop 32)) ⊢ ptsTo pL dqL lhsRem := by
      rw [hsplitL]; exact Entails.rfl
    have hbackR : (ptsTo pR dqR (rhsRem.take 16) ∗ ptsTo (pR + 16#64) dqR ((rhsRem.drop 16).take 16) ∗
        ptsTo (pR + 32#64) dqR (rhsRem.drop 32)) ⊢ ptsTo pR dqR rhsRem := by
      rw [hsplitR]; exact Entails.rfl
    wp_branch hne
    · cases k with
      | zero => exfalso; simp [Arm64.ConditionHolds, AtomSep.subPState_z] at hne
      | succ k' =>
        have hstep32 : BitVec.ofNat 64 (32 * (k' + 1 + 1)) - 32#64 = BitVec.ofNat 64 (32 * (k' + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [hstep32,
            show pR + BitVec.ofNat 64 (16 + 32) = (pR + 32#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
            show pL + BitVec.ofNat 64 (16 + 32) = (pL + 32#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
            show VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 qR0 qL0 0#128 = qR0 ^^^ qL0 from rfl,
            show VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 qR1 qL1 0#128 = qR1 ^^^ qL1 from rfl,
            show VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 (qR0 ^^^ qL0) v0 0#128 = (qR0 ^^^ qL0) ||| v0 from rfl,
            show VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 (qR1 ^^^ qL1) v1 0#128 = (qR1 ^^^ qL1) ||| v1 from rfl]
        iApply (ih (pL + 32#64) (pR + 32#64) ((qR0 ^^^ qL0) ||| v0) ((qR1 ^^^ qL1) ||| v1)
          (accEq && (lhsRem.take 16 == rhsRem.take 16) && ((lhsRem.drop 16).take 16 == (rhsRem.drop 16).take 16))
          (lhsRem.drop 32) (rhsRem.drop 32)
          (ptsTo pL dqL (lhsRem.take 16) ∗ ptsTo (pL + 16#64) dqL ((lhsRem.drop 16).take 16) ∗
           ptsTo pR dqR (rhsRem.take 16) ∗ ptsTo (pR + 16#64) dqR ((rhsRem.drop 16).take 16) ∗ R)
          (by omega) (by omega) (by simp; omega) (by simp; omega) hacc'
          (fun v0' v1' hfin => by
            iStart as [hLRest' hRRest' hL0' hL1' hR0' hR1' hRfr']
            iDestruct (hbackL) with [hL0' hL1' hLRest'] as hLAll
            iDestruct (hbackR) with [hR0' hR1' hRRest'] as hRAll
            have hfin' : ((v0' ||| v1') == 0#128) = (accEq && (lhsRem == rhsRem)) := by
              rw [hfin, list_beq_split32 (xs := lhsRem) (ys := rhsRem) (by omega) (by omega)]
              simp [Bool.and_assoc]
            iApply (hcont v0' v1' hfin'); iFrame))
        iFrame
    · cases k with
      | succ k' =>
        exfalso
        have ht := mul32_sub32_ne_fin ⟨k' + 2, by omega⟩ (by dsimp; omega)
        rw [ht] at hne; exact Bool.false_ne_true hne.symm
      | zero =>
        have hdL : lhsRem.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
        have hdR : rhsRem.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
        iDestruct (hbackL) with [hL0 hL1 hLRest] as hLAll
        iDestruct (hbackR) with [hR0 hR1 hRRest] as hRAll
        have hfin' : (((qR0 ^^^ qL0 ||| v0) ||| (qR1 ^^^ qL1 ||| v1)) == 0#128) =
            (accEq && (lhsRem == rhsRem)) := by
          rw [hacc', list_beq_split32 (xs := lhsRem) (ys := rhsRem) (by omega) (by omega), hdL, hdR]
          simp [Bool.and_assoc]
        rw [show VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 qR0 qL0 0#128 = qR0 ^^^ qL0 from rfl,
            show VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 qR1 qL1 0#128 = qR1 ^^^ qL1 from rfl,
            show VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 (qR0 ^^^ qL0) v0 0#128 = (qR0 ^^^ qL0) ||| v0 from rfl,
            show VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 (qR1 ^^^ qL1) v1 0#128 = (qR1 ^^^ qL1) ||| v1 from rfl]
        iApply (hcont ((qR0 ^^^ qL0) ||| v0) ((qR1 ^^^ qL1) ||| v1) hfin')
        iFrame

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
  have hcode :
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
        IsNonZeroCtx pl) ⊢
      CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl :=
    AtomSep.sepConj_elim_left _ _
  have hinz_fn :
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
        IsNonZeroCtx pl) ⊢
      FnSpecAt onExit ((cmpCfg pl).symAddr 0) (abiToCallSpec1 isNonZeroSpec 32) := by
    rw [compare_symAddr_0]
    exact Entails.trans (AtomSep.sepConj_elim_right _ _)
      (fnSpecAt_of_abiCallOk_1 (is_non_zero_atom_ok onExit pl hven_inz) (by decide))
  refine liftFn_abiCallOk_liveVen
    rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
    mlkemCtCompareMachCFG mlkemCtCompareHints mlkemCtCompareIR
    (compare32CallSpec n dqL dqR lhs rhs) 16
    hcode (compare_noLiveVen hven_cmp) mlkemCtCompare_decompiled ?_
    (hstack := by dsimp [compare32CallSpec, CallSpec.fn4, CallSig.c]; rfl)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
    (hchkShape := compare_chkShape)
  v2_start as [#hctx [%hpre hL hR]]
  rcases hpre with ⟨hn1, hn63, hlLen, hrLen, hx1, hx3⟩
  rw [hx1, hx3]
  iDestruct (hinz_fn) with [#hctx] as #hinz
  -- B0: bounds check (x1 > x3 - 1)
  wp_steps
  wp_branch hls
  · exfalso
    have hf := mul32_sub1_ls_false_fin ⟨n, by omega⟩ (by dsimp; omega)
    rw [hf] at hls; exact Bool.false_ne_true hls
  -- B1: init loop counters and jump B2
  wp_steps; wp_jump
  have hand : BitVec.ofNat 64 (32 * n) &&& 2016#64 = BitVec.ofNat 64 (32 * n) :=
    mul32_and_7e0_fin ⟨n, by omega⟩
  rw [hand]
  iApply (compare_loop_wp (dqL := dqL) (dqR := dqR) (BitVec.ofNat 64 (32 * n)) (BitVec.ofNat 64 (32 * n))
    (BitVec.ofNat 64 (32 * n) &&& 24#64) a0 (BitVec.ofNat 64 (32 * n)) a2
    n a0 a2 0#128 0#128 true lhs rhs
    (FnSpecAt onExit ((cmpCfg pl).symAddr 0) (abiToCallSpec1 isNonZeroSpec 32))
    hn1 hn63 hlLen hrLen (by decide) ?_)
  · iSplitL [hL]; · iExact hL
    iSplitL [hR]; · iExact hR
    rw [compare_symAddr_0]
    iExact hinz
  intro v0' v1' hfin
  iStart as [hL hR #hinz]
  -- B3: horizontal OR across 16 bytes, EQ check passes -> B10
  wp_steps
  wp_branch heq
  · -- B10: tail-call is_non_zero
    wp_steps
    wp_tail_call (abiToCallSpec1 isNonZeroSpec 32)
    iSplitL []; · dsimp [abiToCallSpec1, CallSpec.fn1, isNonZeroSpec]; iFrame
    iSplitL []; · dsimp [mlkemCtCompareIR]; iFrame
    dsimp only [mlkemCtCompareIR, abiToCallSpec1, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64, isNonZeroSpec]
    iIntros %retVals %hr0
    iModIntro
    iSplitL [hL]; · iExact hL
    iSplitL [hR]; · iExact hR
    iPureIntro
    rw [hr0]
    have hhz := horiz_or128_zero_iff v0' v1'
    dsimp only at hhz
    simp only [Bool.true_and] at hfin
    rw [hfin] at hhz
    unfold ctIsNonZero
    simp only [show VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 v1' v0' 0#128 = v1' ||| v0' from rfl,
      show ∀ u, VDec.IR.evalSimdExtVal true 8#4 u u = ((u ++ u) >>> 64).truncate 128 from fun _ => rfl,
      show ∀ a b, VDec.IR.evalSimdThreeSameVal false false 2#2 3#5 a b 0#128 =
        ((a ||| b).truncate 64).zeroExtend 128 from fun _ _ => rfl,
      trunc64_zext128_64, trunc64_or128, trunc8_zext64_32, trunc32_zext64_32,
      trunc32_or64, trunc8_or32, trunc8_trunc32, ← trunc8_or64]
    simpa [trunc64_or128] using congrArg (fun b : Bool => if b then (0#64 : BitVec 64) else 1#64) hhz
  · exfalso; simp [Arm64.ConditionHolds, AtomSep.subPState_z] at heq

/-- AAPCS64 contract for `compare_ciphertexts_in_constant_time`. -/
@[expose] def compareCiphertextsSpec (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiSpec :=
  { compare32Spec n dqL dqR lhs rhs with stackNeed := 64 }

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
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _)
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
    AtomSep.SepPersistent (ConstantTimeOpsCtx pl) := by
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

#derive_abi_frames compareCiphertextsSelectSharedSecretSpec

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
      ∀ (rb_ret : AtomSep.MachineRegs) (P : SepProp),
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
      ∀ rbT : AtomSep.MachineRegs,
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
    (AtomSep.sepConj_elim_left _ _)
    (by atom_decide) rfl rfl rfl (by atom_decide) (by decide)
    rfl
    { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
      d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    hsp (Nat.le_refl 112)
    (by simpa [AtomSep.ObjLink.LinkPlacement.callTarget, hven_top2,
      AtomSep.ObjLink.LinkPlacement.targetBase] using hss)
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
