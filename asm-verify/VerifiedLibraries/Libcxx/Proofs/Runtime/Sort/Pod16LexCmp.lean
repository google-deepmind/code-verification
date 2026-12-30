/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics

/-!
# Reusable ProofLib V5 Helpers for Inlined Byte-Slice Lexicographical Comparisons

Provides pure `bytesLt` / `SliceBytesReader.lexLt` step lemmas, a strong-induction
`wpBlockTerm` loop combinator (`wpBlockTerm_lexCmp_loop`) and tactic (`lex_cmp_loop`) matching
LLVM's inlined unsigned `ldrb` lexicographical comparison loop, pulled `SliceBytesReader` byte
loads, and single-element `Pod16` load/store helpers for `MidProg` (`wpOps`) proofs.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-! ## 1. Pure `SliceBytesReader` & Bitvector Lemmas for Inlined Byte Loops -/

theorem lexLt_of_lenA_zero {r : SliceBytesReader} {a b : Pod16}
    (ha : r.valid a) (hb : r.valid b) (h0 : a.2 = 0#64) :
    r.lexLt a b = decide (b.2 ≠ 0#64) := by
  have hLenA : (r.bytesOf a).length ≤ 0 := by
    rw [r.len_eq a ha, h0]; simp
  have h := bytesLt_drop_eq_left_done (r.bytesOf a) (r.bytesOf b) 0 hLenA
  simp only [List.drop_zero] at h
  rw [SliceBytesReader.lexLt, h, r.len_eq b hb]
  by_cases hb0 : b.2 = 0#64
  · simp [hb0]
  · have hpos : 0 < b.2.toNat := by
      have : b.2.toNat ≠ 0 := fun hz => hb0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    simp [hb0, hpos]

theorem lexLt_of_lenB_zero {r : SliceBytesReader} {a b : Pod16}
    (hb : r.valid b) (h0 : b.2 = 0#64) :
    r.lexLt a b = false := by
  have hLenB : (r.bytesOf b).length ≤ 0 := by
    rw [r.len_eq b hb, h0]; simp
  have h := bytesLt_drop_eq_right_done (r.bytesOf a) (r.bytesOf b) 0 hLenB
  simpa [SliceBytesReader.lexLt] using h

theorem bv64_pos_of_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat := by
  have : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq (by simpa using hz))
  omega

theorem bv64_add_ofNat_zero (base : BitVec 64) : base + BitVec.ofNat 64 0 = base := by
  bv_omega

theorem bv64_sub_one_eq_ofNat {x : BitVec 64} (hne : x ≠ 0#64) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1) := by
  have hpos := bv64_pos_of_ne_zero hne
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  bv_omega

theorem bv64_ofNat_sub_one {k : Nat} (hk : 0 < k) (hlt : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  bv_omega

theorem bv64_ofNat_eq_zero_iff {k : Nat} (hlt : k < 2 ^ 64) :
    BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact this
  · intro h; subst h; rfl

theorem bv64_rem_sub_one {len : BitVec 64} {i : Nat} (h : i + 1 < len.toNat) :
    BitVec.ofNat 64 (len.toNat - 1 - i) - 1#64 = BitVec.ofNat 64 (len.toNat - 1 - (i + 1)) := by
  have h1 : len.toNat - 1 - (i + 1) = len.toNat - 1 - i - 1 := by omega
  rw [h1]
  exact bv64_ofNat_sub_one (by omega) (by have := len.isLt; omega)

theorem bv64_rem_eq_zero_of_beq {len : BitVec 64} {i : Nat}
    (h : (BitVec.ofNat 64 (len.toNat - 1 - i) == 0#64) = true) :
    len.toNat ≤ i + 1 := by
  have hz := (bv64_ofNat_eq_zero_iff (by have := len.isLt; omega)).mp (beq_iff_eq.mp h)
  omega

theorem bv64_rem_lt_of_not_beq {len : BitVec 64} {i : Nat} (hi : i < len.toNat)
    (h : ¬ (BitVec.ofNat 64 (len.toNat - 1 - i) == 0#64) = true) :
    i + 1 < len.toNat := by
  refine Classical.byContradiction fun hle => ?_
  have hz : len.toNat - 1 - i = 0 := by omega
  exact h (beq_iff_eq.mpr ((bv64_ofNat_eq_zero_iff (by have := len.isLt; omega)).mpr hz))

theorem bv64_rem_beq_zero_false {len : BitVec 64} {i : Nat} (h : i + 1 < len.toNat) :
    (BitVec.ofNat 64 (len.toNat - 1 - i) == 0#64) = false := by
  apply beq_false_of_ne
  intro hz
  have := (bv64_ofNat_eq_zero_iff (by have := len.isLt; omega)).mp hz
  omega

theorem bv64_rem_beq_zero_true {len : BitVec 64} {i : Nat} (h : ¬ i + 1 < len.toNat) :
    (BitVec.ofNat 64 (len.toNat - 1 - i) == 0#64) = true := by
  have hz : len.toNat - 1 - i = 0 := by omega
  rw [hz]; rfl

theorem bv64_rem_lt_of_bne_true {len : BitVec 64} {i : Nat} (hi : i < len.toNat)
    (h : (BitVec.ofNat 64 (len.toNat - 1 - i) != 0#64) = true) :
    i + 1 < len.toNat := by
  refine bv64_rem_lt_of_not_beq hi ?_
  intro hbeq
  simp [bne, hbeq] at h

theorem bv64_rem_eq_zero_of_not_bne_true {len : BitVec 64} {i : Nat}
    (h : ¬ (BitVec.ofNat 64 (len.toNat - 1 - i) != 0#64) = true) :
    len.toNat ≤ i + 1 := by
  refine bv64_rem_eq_zero_of_beq ?_
  cases hbeq : (BitVec.ofNat 64 (len.toNat - 1 - i) == 0#64)
  · exfalso; exact h (by simp [bne, hbeq])
  · rfl

theorem bv8_zext32_ult_iff (x y : BitVec 8) :
    BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = decide (x < y) := by
  by_cases h : x < y
  · have hult : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega)]
      exact decide_eq_true h
    simp [h, hult]
  · have hult : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = false := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega)]
      exact decide_eq_false h
    simp [h, hult]

theorem bv8_lt_of_zext32_ult_true {x y : BitVec 8}
    (h : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true) : x < y := by
  rw [bv8_zext32_ult_iff] at h
  exact of_decide_eq_true h

theorem bv8_not_lt_of_zext32_ult_false {x y : BitVec 8}
    (h : ¬ BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true) : ¬ x < y := by
  rw [bv8_zext32_ult_iff] at h
  exact of_decide_eq_false (Bool.eq_false_iff.mpr h)

theorem bv8_trunc32_zext64 (x : BitVec 8) :
    BitVec.truncate 32 (x.zeroExtend 64) = x.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega)]

theorem bv8_lt_of_trunc32_zext64_ult_true {x y : BitVec 8}
    (h : BitVec.ult (BitVec.truncate 32 (x.zeroExtend 64))
      (BitVec.truncate 32 (y.zeroExtend 64)) = true) : x < y := by
  rw [bv8_trunc32_zext64, bv8_trunc32_zext64] at h
  exact bv8_lt_of_zext32_ult_true h

theorem bv8_not_lt_of_trunc32_zext64_ult_false {x y : BitVec 8}
    (h : ¬ BitVec.ult (BitVec.truncate 32 (x.zeroExtend 64))
      (BitVec.truncate 32 (y.zeroExtend 64)) = true) : ¬ x < y := by
  rw [bv8_trunc32_zext64, bv8_trunc32_zext64] at h
  exact bv8_not_lt_of_zext32_ult_false h

theorem bytesLt_drop_step_lt {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hiA : i < a.2.toNat) (hiB : i < b.2.toNat)
    (hInv : bytesLt ((r.bytesOf a).drop i) ((r.bytesOf b).drop i) = r.lexLt a b)
    (hLt : (r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA) <
           (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB)) :
    r.lexLt a b = true := by
  rw [← hInv, bytesLt_drop_succ _ _ i (by rw [r.len_eq a ha]; exact hiA) (by rw [r.len_eq b hb]; exact hiB)]
  simp [hLt]

theorem bytesLt_drop_step_gt {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hiA : i < a.2.toNat) (hiB : i < b.2.toNat)
    (hInv : bytesLt ((r.bytesOf a).drop i) ((r.bytesOf b).drop i) = r.lexLt a b)
    (hGt : (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB) <
           (r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA)) :
    r.lexLt a b = false := by
  rw [← hInv, bytesLt_drop_succ _ _ i (by rw [r.len_eq a ha]; exact hiA) (by rw [r.len_eq b hb]; exact hiB)]
  have hNotLt : ¬ ((r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA) <
      (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB)) := by bv_omega
  simp [hNotLt, hGt]

theorem bytesLt_drop_step_eq {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hiA : i < a.2.toNat) (hiB : i < b.2.toNat)
    (hInv : bytesLt ((r.bytesOf a).drop i) ((r.bytesOf b).drop i) = r.lexLt a b)
    (hNotLt : ¬ ((r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA) <
      (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB)))
    (hNotGt : ¬ ((r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB) <
      (r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA))) :
    bytesLt ((r.bytesOf a).drop (i + 1)) ((r.bytesOf b).drop (i + 1)) = r.lexLt a b := by
  rw [← hInv, bytesLt_drop_succ _ _ i (by rw [r.len_eq a ha]; exact hiA) (by rw [r.len_eq b hb]; exact hiB)]
  simp [hNotLt, hNotGt]

theorem bytesLt_drop_done_left {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hEndA : a.2.toNat ≤ i + 1)
    (hInv : bytesLt ((r.bytesOf a).drop (i + 1)) ((r.bytesOf b).drop (i + 1)) = r.lexLt a b) :
    r.lexLt a b = decide (i + 1 < b.2.toNat) := by
  rw [← hInv, bytesLt_drop_eq_left_done _ _ (i + 1) (by rw [r.len_eq a ha]; exact hEndA),
    r.len_eq b hb]

theorem bytesLt_drop_done_right {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (hb : r.valid b) (hEndB : b.2.toNat ≤ i + 1)
    (hInv : bytesLt ((r.bytesOf a).drop (i + 1)) ((r.bytesOf b).drop (i + 1)) = r.lexLt a b) :
    r.lexLt a b = false := by
  rw [← hInv, bytesLt_drop_eq_right_done _ _ (i + 1) (by rw [r.len_eq b hb]; exact hEndB)]

/-! ## 2. Pulled `SliceBytesReader` & Single-`Pod16` Separation Helpers -/

/-- Convert a pair of 64-bit words `(lo, hi)` at `p` and `p + 8` into `ptsToU128 p dq (pod16ToU128 x)`
    so `prog_steps` / `prog_steps_block` step `ldr q` and `str q` directly. -/
theorem ptsToPod16_pair_eq_u128 (p : BitVec 64) (dq : Dfrac) (x : Pod16) :
    ptsToU64 p dq x.1 ∗ ptsToU64 (p + 8#64) dq x.2 = ptsToU128 p dq (pod16ToU128 x) := by
  rw [← ptsToPod16_eq_pair64, ← leBytes128_pod16ToU128]
  rfl

/-- Convert the post-`str q` `Val.encodeLE .w128 (.v128 (pod16ToU128 x))` assertion back into a
    pair of 64-bit word `ptsToU64` atoms so subsequent `ldr x` loads step via `prog_steps_block`. -/
theorem ptsToPod16_encodeLE_w128_eq_pair (p : BitVec 64) (dq : Dfrac) (x : Pod16) :
    ptsTo p dq (Val.encodeLE .w128 (.v128 (pod16ToU128 x))) =
      ptsToU64 p dq x.1 ∗ ptsToU64 (p + 8#64) dq x.2 := by
  simp only [Val.encodeLE, leBytes128_pod16ToU128, ptsToPod16_eq_pair64]

/-- Pulled variant of `wpOps_load_reader_byte` that keeps the precondition `P` syntactically
    unchanged when `reader.mem` appears anywhere inside a separating conjunction. -/
theorem wpOps_load_reader_byte_pulled {A : V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {reader : SliceBytesReader} {s : Pod16} {i : Nat} {P F : SepProp}
    (hPull : P = reader.mem ∗ F)
    (hv : reader.valid s) (hi : i < s.2.toNat)
    (hAddr : (envGet env addrVar).as64 = s.1 + BitVec.ofNat 64 i)
    (hCont : P ⊢
      wpOps A .erased envCtx cfg ab onExit rest
        (.int .w8 ((reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)) :: env) k)
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  rw [hPull] at hCont ⊢
  exact wpOps_load_reader_byte hLogic hv hi hAddr hCont

/-! ## 3. Generic Strong-Induction Combinator for Inlined Byte-Comparison Loops -/

/-- Strong-induction combinator for LLVM's inlined unsigned `ldrb` lexicographical comparison
    loop at `loopBlk` over valid non-empty slices `(a, b : Pod16)`.

    Manages the decreasing measure `min (a.2.toNat - 1 - i) (b.2.toNat - 1 - i)` and the suffix
    invariant `bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) = reader.lexLt a b`,
    polymorphic across `arm64V4Arch`, `progArch`, and `progArchN`. -/
theorem wpBlockTerm_lexCmp_loop {A : V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {reader : SliceBytesReader} {a b : Pod16} {P : SepProp}
    (haPos : 0 < a.2.toNat) (hbPos : 0 < b.2.toNat)
    (loopBlk : BlockId) (mkArgs : Nat → List Val)
    (hStep : ∀ (i : Nat), i < a.2.toNat → i < b.2.toNat →
      bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) = reader.lexLt a b →
      (i + 1 < a.2.toNat → i + 1 < b.2.toNat →
        bytesLt ((reader.bytesOf a).drop (i + 1)) ((reader.bytesOf b).drop (i + 1)) = reader.lexLt a b →
        P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit loopBlk (mkArgs (i + 1))) →
      P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit loopBlk (mkArgs i))
    (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit loopBlk (mkArgs 0) := by
  let inv : Nat → List Val → SepProp := fun n args =>
    ∃ₛ (i : Nat),
      ⌜i < a.2.toNat ∧ i < b.2.toNat ∧
        n = min (a.2.toNat - 1 - i) (b.2.toNat - 1 - i) ∧
        args = mkArgs i ∧
        bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) = reader.lexLt a b⌝ ∗ P
  have hLoop : ∀ (n : Nat) (args : List Val),
      A.logic.Entails (inv n args)
        (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit loopBlk args) := by
    refine wpBlockTerm_loop_gen loopBlk inv fun n args ih => ?_
    cases A with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      dsimp only at hLogic; subst hLogic
      dsimp only [inv, arm64V4Arch] at ih ⊢
      refine sepExists_elim fun i => ?_
      ipm enter as [pure hPure, hP]
      rcases hPure with ⟨hiA, hiB, rfl, rfl, hEq⟩
      ipm goal apply by
        (hStep i hiA hiB hEq fun hiA' hiB' hEq' => by
          have hDec : min (a.2.toNat - 1 - (i + 1)) (b.2.toNat - 1 - (i + 1)) <
              min (a.2.toNat - 1 - i) (b.2.toNat - 1 - i) := by omega
          refine Entails.trans ?_ (ih _ (mkArgs (i + 1)) hDec)
          refine Entails.trans ?_ (sepExists_intro _ (i + 1))
          ipm enter as [hP']
          ipm goal split
          · ipm goal pure; exact ⟨hiA', hiB', rfl, rfl, hEq'⟩
          · ipm frame!)
      ipm frame!
  have h0 := hLoop (min (a.2.toNat - 1) (b.2.toNat - 1)) (mkArgs 0)
  cases A with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hLogic; subst hLogic
    dsimp only [inv, arm64V4Arch] at h0
    refine Entails.trans ?_ h0
    refine Entails.trans ?_ (sepExists_intro _ 0)
    ipm enter as [hP]
    ipm goal split
    · ipm goal pure
      exact ⟨haPos, hbPos, by simp, rfl, by simp [SliceBytesReader.lexLt]⟩
    · ipm frame!

/-- Rewrite the block arguments of a `wpBlockTerm` goal without running `simp` over the
    surrounding `progArch` / `post` terms. -/
theorem wpBlockTerm_eq_args {A : V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {P : SepProp} {blkId : BlockId} {args₁ args₂ : List Val}
    (hArgs : args₁ = args₂)
    (h : P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args₂) :
    P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args₁ := by
  subst hArgs; exact h

/-- Discharge LLVM's 13-instruction inlined unsigned `ldrb` byte-comparison loop at `loopBlk`
    for non-empty slices `(a, b : Pod16)` using `wpBlockTerm_lexCmp_loop`, leaving two clean
    continuation obligations (`reader.lexLt a b = true` and `reader.lexLt a b = false`).

    Assumes the goal LHS has `reader.mem` accessible via `sep_perm` with explicit frame
    `frameExpr`, and that the goal RHS is `wpBlockTerm ... loopBlk entryArgs` where `entryArgs`
    equals `mkArgs 0` up to `x - 1#64 = BitVec.ofNat 64 (x.toNat - 1)` and
    `base + BitVec.ofNat 64 0 = base`. -/
macro "lex_cmp_loop"
    reader:term:max a:term:max b:term:max
    hvA:term:max hvB:term:max hAne:term:max hBne:term:max
    loopBlk:term:max frameExpr:term:max mkArgs:term:max
    hTrue:term:max hFalse:term:max : tactic =>
  `(tactic| (
    have hApos_lc : 0 < ($a : Pod16).2.toNat := bv64_pos_of_ne_zero $hAne
    have hBpos_lc : 0 < ($b : Pod16).2.toNat := bv64_pos_of_ne_zero $hBne
    refine wpBlockTerm_eq_args (args₂ := ($mkArgs) 0)
      (by simp only [bv64_sub_one_eq_ofNat $hAne, bv64_sub_one_eq_ofNat $hBne, bv64_add_ofNat_zero, Nat.sub_zero]) ?_
    refine wpBlockTerm_lexCmp_loop (reader := $reader) (a := $a) (b := $b)
      hApos_lc hBpos_lc $loopBlk $mkArgs fun i_lc hiA_lc hiB_lc hInv_lc ih_lc => ?_
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte_pulled (reader := $reader) (s := $a) (i := i_lc) (F := $frameExpr)
      (by sep_perm) $hvA hiA_lc rfl ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte_pulled (reader := $reader) (s := $b) (i := i_lc) (F := $frameExpr)
      (by sep_perm) $hvB hiB_lc rfl ?_
    prog_steps_block
    prog_branch
    · rename_i hLtRaw_lc
      exact $hTrue (bytesLt_drop_step_lt $hvA $hvB hiA_lc hiB_lc hInv_lc
        (bv8_lt_of_zext32_ult_true hLtRaw_lc))
    · rename_i hNotLtRaw_lc
      have hNotLt_lc := bv8_not_lt_of_zext32_ult_false hNotLtRaw_lc
      prog_steps_block
      prog_branch
      · rename_i hGtRaw_lc
        exact $hFalse (bytesLt_drop_step_gt $hvA $hvB hiA_lc hiB_lc hInv_lc
          (bv8_lt_of_trunc32_zext64_ult_true hGtRaw_lc))
      · rename_i hNotGtRaw_lc
        have hNotGt_lc := bv8_not_lt_of_trunc32_zext64_ult_false hNotGtRaw_lc
        have hInv'_lc := bytesLt_drop_step_eq $hvA $hvB hiA_lc hiB_lc hInv_lc hNotLt_lc hNotGt_lc
        prog_steps_block
        prog_branch
        · rename_i hRemAz_lc
          have hEndA_lc := bv64_rem_eq_zero_of_beq hRemAz_lc
          have hDone_lc := bytesLt_drop_done_left $hvA $hvB hEndA_lc hInv'_lc
          by_cases hRemB_lc : i_lc + 1 < ($b : Pod16).2.toNat
          · have hBeqF_lc := bv64_rem_beq_zero_false hRemB_lc
            refine wpBlockTerm_eq_args (by simp only [hBeqF_lc, Bool.false_eq_true, ↓reduceIte]; try rfl) ?_
            prog_steps_block
            exact $hTrue (by rw [hDone_lc]; exact decide_eq_true hRemB_lc)
          · have hBeqT_lc := bv64_rem_beq_zero_true hRemB_lc
            refine wpBlockTerm_eq_args (by simp only [hBeqT_lc, ↓reduceIte]; try rfl) ?_
            prog_steps_block
            exact $hFalse (by rw [hDone_lc]; exact decide_eq_false hRemB_lc)
        · rename_i hRemAnz_lc
          have hHiA'_lc := bv64_rem_lt_of_not_beq hiA_lc hRemAnz_lc
          prog_steps_block
          prog_branch
          · rename_i hRemBnz_lc
            have hHiB'_lc := bv64_rem_lt_of_bne_true hiB_lc hRemBnz_lc
            refine wpBlockTerm_eq_args (args₂ := ($mkArgs) (i_lc + 1))
              (by simp only [bv64_add_ofNat_succ, bv64_rem_sub_one hHiA'_lc, bv64_rem_sub_one hHiB'_lc]) ?_
            exact ih_lc hHiA'_lc hHiB'_lc hInv'_lc
          · rename_i hRemBz_lc
            have hEndB_lc := bv64_rem_eq_zero_of_not_bne_true hRemBz_lc
            have hBeqT_lc := bv64_rem_beq_zero_true (show ¬ i_lc + 1 < ($b : Pod16).2.toNat by omega)
            have hLtF_lc := bytesLt_drop_done_right $hvB hEndB_lc hInv'_lc
            refine wpBlockTerm_eq_args (by simp only [hBeqT_lc, ↓reduceIte]; try rfl) ?_
            prog_steps_block
            exact $hFalse hLtF_lc))

/-- Discharge a full standard inlined byte-slice comparison `reader.lexLt a b` (entry `cbz lenA`,
    `cbz lenB`, `doneBlk`, and the 13-instruction `ldrb` loop at `loopBlk`), leaving only the
    `true` (`hTrue`) and `false` (`hFalse`) continuation branches. -/
macro "lex_cmp_std"
    reader:term:max a:term:max b:term:max
    hvA:term:max hvB:term:max
    loopBlk:term:max frameExpr:term:max mkArgs:term:max
    hTrue:term:max hFalse:term:max : tactic =>
  `(tactic| (
    prog_steps_block
    prog_branch
    · rename_i hAz_lcs
      have hA0_lcs : ($a : Pod16).2 = 0#64 := beq_iff_eq.mp hAz_lcs
      by_cases hB0_lcs : ($b : Pod16).2 = 0#64
      · have hLt_lcs : ($reader : SliceBytesReader).lexLt $a $b = false := by
          rw [lexLt_of_lenA_zero $hvA $hvB hA0_lcs]; simp [hB0_lcs]
        try refine wpBlockTerm_eq_args (by simp only [hB0_lcs, beq_self_eq_true, ↓reduceIte]; try rfl) ?_
        prog_steps_block
        exact $hFalse hLt_lcs
      · have hLt_lcs : ($reader : SliceBytesReader).lexLt $a $b = true := by
          rw [lexLt_of_lenA_zero $hvA $hvB hA0_lcs]; simp [hB0_lcs]
        have hBbeq_lcs : (($b : Pod16).2 == 0#64) = false := beq_false_of_ne hB0_lcs
        try refine wpBlockTerm_eq_args (by simp only [hBbeq_lcs, Bool.false_eq_true, ↓reduceIte]; try rfl) ?_
        prog_steps_block
        exact $hTrue hLt_lcs
    · rename_i hAnz_lcs
      have hAne_lcs : ($a : Pod16).2 ≠ 0#64 := fun h => hAnz_lcs (beq_iff_eq.mpr h)
      prog_steps_block
      prog_branch
      · rename_i hBz_lcs
        have hB0_lcs : ($b : Pod16).2 = 0#64 := beq_iff_eq.mp hBz_lcs
        have hLt_lcs : ($reader : SliceBytesReader).lexLt $a $b = false :=
          lexLt_of_lenB_zero $hvB hB0_lcs
        try refine wpBlockTerm_eq_args (by simp only [hB0_lcs, beq_self_eq_true, ↓reduceIte]; try rfl) ?_
        prog_steps_block
        exact $hFalse hLt_lcs
      · rename_i hBnz_lcs
        have hBne_lcs : ($b : Pod16).2 ≠ 0#64 := fun h => hBnz_lcs (beq_iff_eq.mpr h)
        prog_steps_block
        lex_cmp_loop $reader $a $b $hvA $hvB hAne_lcs hBne_lcs $loopBlk $frameExpr $mkArgs $hTrue $hFalse))

end VerifiedLibraries.Libcxx.Sort

end
