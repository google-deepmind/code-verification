/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdInsSortIncPod16LexDecomp

/-!
# V5 Proof of `std::__1::__insertion_sort_incomplete` (16-Byte POD, Inlined Lexicographical Comparator)

Verifies `std::__1::__insertion_sort_incomplete<..., __less<void, void>&, Slice16*>` (`151` insns,
`frameSize = 64`, `0` allocas, `4` direct `BL` relocs targeting `__sort3` / `__sort4` / `__sort5`,
`0` indirect calls) on ProofLib V5 Tier 0 (`MidProg`) over an abstract read-only `SliceBytesReader`.

- `n ≤ 1`: returns `true` immediately.
- `n = 2`: inlined bytewise lexicographical comparison and conditional swap of `xs[0], xs[1]`.
- `n = 3, 4, 5`: delegates directly to `__sort3`, `__sort4`, `__sort5` and returns `true`.
- `n ≥ 6`: calls `__sort3` on the prefix `[0..3)`, then runs guarded insertion sort with
  `limit = 8` using inlined bytewise comparisons (returning `false` with `xs'.Perm xs` if
  `limit` reaches `8` before `last`, or `true` with `SortedBy reader.lexLt xs'` on completion).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdInsSortIncPod16LexDecomp

/-! ## 1. Pure BitVec, Byte-Comparison, List, & `Pod16` Separation Helpers -/

private theorem bv64_two_slt_ofNat {n : Nat} (hn : n < 2 ^ 63) :
    (2#64).slt (BitVec.ofNat 64 n) = decide (2 < n) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (2#64).toInt = 2 := by decide
  have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    split <;> omega
  rw [h1, h2]; by_cases h : 2 < n <;> simp [h] <;> omega

private theorem bv64_two_ule_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (2#64).ule (BitVec.ofNat 64 n) = decide (2 ≤ n) := by
  rw [BitVec.ule_eq_decide]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_ofNat_eq_iff {m k : Nat} (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 m == BitVec.ofNat 64 k) = decide (m = k) := by
  by_cases h : m = k
  · subst h; simp
  · have hne : BitVec.ofNat 64 m ≠ BitVec.ofNat 64 k := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem bv64_ofNat_ne_iff {m k : Nat} (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 m != BitVec.ofNat 64 k) = decide (m ≠ k) := by
  simp only [bne, bv64_ofNat_eq_iff hm hk]
  by_cases h : m = k <;> simp [h]

private theorem bv64_ofNat_eq_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == 0#64) = decide (a = 0) :=
  bv64_ofNat_eq_iff ha (by omega)

private theorem bv64_eq_zero_iff (x : BitVec 64) :
    (x == 0#64) = decide (x.toNat = 0) := by
  have h := bv64_ofNat_eq_zero x.isLt
  simpa [BitVec.ofNat_toNat] using h

private theorem bv64_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

private theorem bv64_sub1_init {x : BitVec 64} (hx : x.toNat ≠ 0) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1 - 0) := by
  have h := bv64_ofNat_sub (a := x.toNat) (b := 1) (by omega) x.isLt
  rw [Nat.sub_zero]
  simpa [BitVec.ofNat_toNat] using h

private theorem bv64_sub1_ofNat_pred {n i : Nat} (hi : ¬ n - 1 - i = 0) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (n - 1 - i) - 1#64 = BitVec.ofNat 64 (n - 1 - (i + 1)) := by
  have h := bv64_ofNat_sub (a := n - 1 - i) (b := 1) (by omega) (by omega)
  have hnat : n - 1 - i - 1 = n - 1 - (i + 1) := by omega
  simpa only [hnat] using h

private theorem bv8_zext32_ult (a b : BitVec 8) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = decide (a < b) := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.ult_eq_decide, BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]

private theorem bv8_zext64_trunc32 (a : BitVec 8) :
    (a.zeroExtend 64).truncate 32 = a.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega)]

private theorem bv64_add_16_mul_eq_iff (first : BitVec 64) {i m : Nat}
    (hi : 16 * i < 2 ^ 64) (hm : 16 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * i) == first + BitVec.ofNat 64 (16 * m)) = decide (i = m) := by
  by_cases h : i = m
  · subst h; simp
  · have hne : first + BitVec.ofNat 64 (16 * i) ≠ first + BitVec.ofNat 64 (16 * m) := by
      intro heq
      have hsub : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * m) := by bv_omega
      have ht := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem bv64_add_16_mul_ne_iff (first : BitVec 64) {i m : Nat}
    (hi : 16 * i < 2 ^ 64) (hm : 16 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * i) != first + BitVec.ofNat 64 (16 * m)) = decide (i ≠ m) := by
  simp only [bne, bv64_add_16_mul_eq_iff first hi hm]
  by_cases h : i = m <;> simp [h]

private theorem bv32_trunc_ofNat64_add1 {k : Nat} (hk : k + 1 < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 k) + 1#32 = BitVec.ofNat 32 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hk]; omega

private theorem bv32_zext64_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_eq_8_iff {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k == 8#32) = decide (k = 8) := by
  by_cases h : k = 8
  · subst h; decide
  · have hne : BitVec.ofNat 32 k ≠ 8#32 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at ht; omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem bytesLt_of_zero_left (r : SliceBytesReader) {a b : Pod16}
    (ha : r.valid a) (hb : r.valid b) (ha0 : a.2.toNat = 0) :
    r.lexLt a b = decide (b.2.toNat ≠ 0) := by
  unfold SliceBytesReader.lexLt
  have hlenA : (r.bytesOf a).length = 0 := by rw [r.len_eq a ha, ha0]
  have hlenB : (r.bytesOf b).length = b.2.toNat := r.len_eq b hb
  have hA : r.bytesOf a = [] := List.eq_nil_of_length_eq_zero hlenA
  rw [hA]
  cases hB : r.bytesOf b with
  | nil =>
    have : b.2.toNat = 0 := by rw [← hlenB, hB]; rfl
    simp [bytesLt, this]
  | cons _ _ =>
    have : b.2.toNat ≠ 0 := by rw [← hlenB, hB]; simp
    simp [bytesLt, this]

private theorem bytesLt_of_zero_right (r : SliceBytesReader) {a b : Pod16}
    (hb : r.valid b) (hb0 : b.2.toNat = 0) :
    r.lexLt a b = false := by
  unfold SliceBytesReader.lexLt
  have hB : r.bytesOf b = [] := List.eq_nil_of_length_eq_zero (by rw [r.len_eq b hb, hb0])
  rw [hB]
  cases r.bytesOf a <;> rfl

private theorem bytesLt_drop_true_of_lt {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hlt : A[i] < B[i]) :
    bytesLt (A.drop i) (B.drop i) = true := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hlt]

private theorem bytesLt_drop_false_of_gt {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hge : ¬ A[i] < B[i]) (hgt : B[i] < A[i]) :
    bytesLt (A.drop i) (B.drop i) = false := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hge, hgt]

private theorem bytesLt_drop_step_eq {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hge : ¬ A[i] < B[i]) (hle : ¬ B[i] < A[i]) :
    bytesLt (A.drop i) (B.drop i) = bytesLt (A.drop (i + 1)) (B.drop (i + 1)) := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hge, hle]

private theorem list_set_lo_hi_eq {xs : List Pod16} {i : Nat} (hi : i < xs.length) (v : Pod16) :
    (xs.set i (v.1, (xs[i]'hi).2)).set i
      (((xs.set i (v.1, (xs[i]'hi).2))[i]'(by rw [List.length_set]; exact hi)).1, v.2) =
    xs.set i v := by
  rw [List.getElem_set_self, List.set_set]

private theorem prefixSorted_three_of_sortedBy {lt : Pod16 → Pod16 → Bool}
    {b0 b1 b2 : Pod16} {rest : List Pod16} (hs : SortedBy lt [b0, b1, b2]) :
    PrefixSorted lt (b0 :: b1 :: b2 :: rest) 3 := by
  have hall := sortedBy_iff_forall_lt.mp hs
  intro i j hi hj hij hj3
  have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hall 0 1 (by simp) (by simp) (by omega)
  · exact hall 1 2 (by simp) (by simp) (by omega)
  · exact hall 0 2 (by simp) (by simp) (by omega)

private theorem ptsTo_pod16List_three (base : BitVec 64) (a0 a1 a2 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

private theorem ptsTo_pod16List_three_append (base : BitVec 64) (a0 a1 a2 : Pod16)
    (rest : List Pod16) (hBound : 16 * (3 + rest.length) ≤ 2 ^ 64) :
    ptsTo base .full (pod16ListBytes (a0 :: a1 :: a2 :: rest)) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗
      ptsTo (base + 48#64) .full (pod16ListBytes rest) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  have hlenR : (pod16ListBytes rest).length = 16 * rest.length := pod16ListBytes_length rest
  simp only [pod16ListBytes_cons]
  rw [ptsTo_append (h := by simp [hlen, hlenR]; omega), hlen,
    ptsTo_append (h := by simp [hlen, hlenR]; omega), hlen,
    ptsTo_append (h := by simp [hlen, hlenR]; omega), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

private theorem ptsTo_pod16List_four (base : BitVec 64) (a0 a1 a2 a3 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2, a3]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗ ptsTo (base + 48#64) .full (pod16Bytes a3) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen,
    ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

private theorem ptsTo_pod16List_five (base : BitVec 64) (a0 a1 a2 a3 a4 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2, a3, a4]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗ ptsTo (base + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (base + 64#64) .full (pod16Bytes a4) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen,
    ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 + 16#64 = base + 64#64 by bv_omega,
    show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

/-! ## 2. `MidProg` Program, Environment, & Exit Blocks (`B41..B43`) -/

private def insSortLexProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := stdInsSortIncPod16Lex_l2, cc := 0 }

private abbrev insSortLexExt (symAddr : SymId → BitVec 64)
    (reader : SliceBytesReader) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty symAddr stdInsSortIncPod16Lex_ccTable).withCallFam 0 1
      (fun t : Pod16 × Pod16 × Pod16 × Pod16 × Pod16 =>
        V4CallSpec.ofCallSpecExact 1 6 0
          (stdSort5Pod16LexSpec reader t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))).withCallFam 1 2
      (fun t : Pod16 × Pod16 × Pod16 =>
        V4CallSpec.ofCallSpecExact 2 4 0
          (stdSort3Pod16LexSpec reader t.1 t.2.1 t.2.2))).withCallFam 2 3
      (fun t : Pod16 × Pod16 × Pod16 × Pod16 =>
        V4CallSpec.ofCallSpecExact 3 5 0
          (stdSort4Pod16LexSpec reader t.1 t.2.1 t.2.2.1 t.2.2.2))

private abbrev insSortLexPost
    (reader : SliceBytesReader) (first : BitVec 64) (xs : List Pod16) : List Val → SepProp :=
  fun rets =>
    matchGprList 1 rets fun rs =>
      ∃ₛ (xs' : List Pod16) (done : Bool),
        ⌜xs'.Perm xs ∧
          (CallSpec.a64 (List.map AbiVal.gpr rs) 0 = if done = true then 1#64 else 0#64) ∧
          (done = true → SortedBy reader.lexLt xs')⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem

private abbrev insLexArch (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) : V4Arch SepProp :=
  progArch arm64V4Arch .erased insSortLexProg ext { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev wpInsBlk
    (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (insLexArch ext onExit) .erased ext { tlsBase := 0#64 } stdInsSortIncPod16Lex_l2
    ab post post (fun o _ => onExit o) bid args

private theorem wpIns_B41_true
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first : BitVec 64} {xs xs' : List Pod16}
    (hPerm : xs'.Perm xs) (hSort : SortedBy reader.lexLt xs') :
    (ptsTo first .full (pod16ListBytes xs') ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first xs) 41 [] := by
  prog_steps_block
  prog_steps_block
  dsimp only [insSortLexPost, matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ xs')
  refine Entails.trans ?_ (sepExists_intro _ true)
  exact pure_sepConj_intro_left ⟨hPerm, by decide, fun _ => hSort⟩ (Entails.refl _)

private theorem wpIns_B43_limit
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {xs ys : List Pod16} {i : Nat}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hLen : ys.length = xs.length) (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hiLt : i < xs.length)
    (hPerm : ys.Perm xs) (hPref : PrefixSorted reader.lexLt ys (i + 1)) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first xs) 43
        [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  prog_steps_block
  prog_steps_block
  rw [bv64_16_mul_add_16, hLast, bv64_add_16_mul_ne_iff first (by omega) (by omega)]
  dsimp only [insSortLexPost, matchGprList]
  by_cases hDone : i + 1 = xs.length
  · simp only [hDone, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ true)
    exact pure_sepConj_intro_left
      ⟨hPerm, by decide, fun _ => sortedBy_of_prefixSorted_ge (by omega) hPref⟩ (Entails.refl _)
  · simp only [hDone, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ false)
    exact pure_sepConj_intro_left ⟨hPerm, by decide, fun h => by cases h⟩ (Entails.refl _)

/-! ## 3. Insertion-Sort Inner & Outer Loops (`B19..B39`) -/

private theorem wpIns_B19_finish_insert
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {xs ys1 : List Pod16}
    {i dstIdx lim : Nat} {v : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hLen : ys1.length = xs.length) (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hiLt : i < xs.length) (hdst : dstIdx < xs.length) (hLim : lim < 8)
    (hPerm : (ys1.set dstIdx v).Perm xs) (hPref : PrefixSorted reader.lexLt (ys1.set dstIdx v) (i + 1))
    (hContB20 : lim + 1 < 8 →
      (ptsTo first .full (pod16ListBytes (ys1.set dstIdx v)) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 20
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 first, .int .w64 (BitVec.ofNat 64 (lim + 1))]) :
    (ptsTo first .full (pod16ListBytes ys1) ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first xs) 19
        [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (16 * dstIdx)), .int .w64 v.1,
         .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2] := by
  have hdst' : dstIdx < ys1.length := by omega
  have hB1 : 16 * ys1.length ≤ 2 ^ 64 := by omega
  prog_enter
  prog_pure_n 4
  refine wpOps_store_pod16_lo (A := insLexArch ext onExit) (i := dstIdx) (lo' := v.1)
    rfl hdst' hB1 (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
  prog_pure_n 2
  refine wpOps_store_pod16_hi (A := insLexArch ext onExit) (i := dstIdx) (hi' := v.2)
    rfl (by rw [List.length_set]; exact hdst') (by rw [List.length_set]; exact hB1)
    (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
  rw [list_set_lo_hi_eq hdst' v]
  prog_steps_block
  have hAdd1 : BitVec.truncate 32 (BitVec.ofNat 64 lim) + 1#32 = BitVec.ofNat 32 (lim + 1) :=
    bv32_trunc_ofNat64_add1 (by omega)
  simp only [hAdd1, bv32_zext64_ofNat (show lim + 1 < 2 ^ 32 by omega),
    bv32_ofNat_eq_8_iff (show lim + 1 < 2 ^ 32 by omega)]
  by_cases hHit : lim + 1 = 8
  · simp only [hHit, decide_true, ↓reduceIte]
    exact wpIns_B43_limit hLast (by rw [List.length_set]; exact hLen) hBound hiLt hPerm hPref
  · simp only [hHit, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hContB20 (by omega)

/-- Inner-loop single comparison `B30..B37`: loads `cand = ys[j]` at `holePtr - 16`, compares
    `v < cand` via the inlined byte loop `B33..B36`, and dispatches to `B19` (`false`) or
    `B38` (`true`). -/
private theorem wpIns_B30_cmp
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {xs ys : List Pod16}
    {i j lim : Nat} {v : Pod16}
    (hBY : 16 * ys.length ≤ 2 ^ 64) (hj : j < ys.length)
    (hValV : reader.valid v) (hValC : reader.valid (ys[j]'hj))
    (hB19 : reader.lexLt v (ys[j]'hj) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 19
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))), .int .w64 v.1,
           .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2])
    (hB38 : reader.lexLt v (ys[j]'hj) = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 38
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))), .int .w64 v.1,
           .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
           .int .w64 (first + BitVec.ofNat 64 (16 * j))]) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first xs) 30
        [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))), .int .w64 v.1,
         .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
         .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1)))] := by
  let cand := ys[j]'hj
  have hB37 : ∀ (flag : Bool), reader.lexLt v cand = flag →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 37
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))), .int .w64 v.1,
           .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
           .int .w64 (first + BitVec.ofNat 64 (16 * j)),
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact hB19 hEq
    | true =>
      have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hB38 hEq
  let Inv33 : Nat → List Val → SepProp := fun remV args =>
    ∃ₛ (bIdx : Nat),
      ⌜bIdx < v.2.toNat ∧ bIdx < cand.2.toNat ∧ remV = v.2.toNat - 1 - bIdx ∧
        reader.lexLt v cand =
          bytesLt ((reader.bytesOf v).drop bIdx) ((reader.bytesOf cand).drop bIdx) ∧
        args = [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
          .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))), .int .w64 v.1,
          .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
          .int .w64 (v.1 + BitVec.ofNat 64 bIdx),
          .int .w64 (BitVec.ofNat 64 (cand.2.toNat - 1 - bIdx)),
          .int .w64 (first + BitVec.ofNat 64 (16 * j)),
          .int .w64 (cand.1 + BitVec.ofNat 64 bIdx),
          .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - bIdx))]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes ys))
  have hLoop33 := wpBlockTerm_loop_gen (A := insLexArch ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdInsSortIncPod16Lex_l2)
    (ab := ab) (post := insSortLexPost reader first xs) (tailPost := insSortLexPost reader first xs)
    (onExit := fun o _ => onExit o) 33 Inv33 (fun remV args ihLoop => by
    refine sepExists_elim fun bIdx => pure_sepConj_elim_left fun ⟨hiV, hiC, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hValV
    have hLenC : (reader.bytesOf cand).length = cand.2.toNat := reader.len_eq cand hValC
    have hiV' : bIdx < (reader.bytesOf v).length := by omega
    have hiC' : bIdx < (reader.bytesOf cand).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := insLexArch ext onExit) (s := v) (i := bIdx) rfl hValV hiV rfl ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := insLexArch ext onExit) (s := cand) (i := bIdx) rfl hValC hiC rfl ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf v)[bIdx]'hiV' < (reader.bytesOf cand)[bIdx]'hiC'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt v cand = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiV' hiC' hlt
      exact Entails.trans (by sep_perm) (hB38 hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf cand)[bIdx]'hiC' < (reader.bytesOf v)[bIdx]'hiV'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt v cand = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiV' hiC' hlt hgt
        exact Entails.trans (by sep_perm) (hB19 hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt v cand =
            bytesLt ((reader.bytesOf v).drop (bIdx + 1)) ((reader.bytesOf cand).drop (bIdx + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiV' hiC' hlt hgt
        prog_enter; prog_steps_block
        have hEqV : (BitVec.ofNat 64 (v.2.toNat - 1 - bIdx) == 0#64) =
            decide (v.2.toNat - 1 - bIdx = 0) :=
          bv64_ofNat_eq_zero (by have := v.2.isLt; omega)
        have hEqC : (BitVec.ofNat 64 (cand.2.toNat - 1 - bIdx) == 0#64) =
            decide (cand.2.toNat - 1 - bIdx = 0) :=
          bv64_ofNat_eq_zero (by have := cand.2.isLt; omega)
        rw [hEqV, hEqC]
        by_cases hVend : v.2.toNat - 1 - bIdx = 0
        · simp only [hVend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt v cand = decide (bIdx + 1 < cand.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenC]
          by_cases hCend : cand.2.toNat - 1 - bIdx = 0
          · have hF : reader.lexLt v cand = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hCend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB37 false hF)
          · have hT : reader.lexLt v cand = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hCend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB37 true hT)
        · simp only [hVend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          have hNeC : (BitVec.ofNat 64 (cand.2.toNat - 1 - bIdx) != 0#64) =
              decide (cand.2.toNat - 1 - bIdx ≠ 0) := by
            simp only [bne, hEqC]; by_cases h : cand.2.toNat - 1 - bIdx = 0 <;> simp [h]
          rw [hNeC]
          by_cases hCend : cand.2.toNat - 1 - bIdx = 0
          · rw [decide_eq_false (by omega : ¬(cand.2.toNat - 1 - bIdx ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hCend, decide_true]
            have hF : reader.lexLt v cand = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB37 false hF)
          · rw [decide_eq_true (by omega : cand.2.toNat - 1 - bIdx ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_sub1_ofNat_pred hVend v.2.isLt, bv64_sub1_ofNat_pred hCend cand.2.isLt,
              bv64_add_ofNat_succ, bv64_add_ofNat_succ]
            refine Entails.trans ?_ (ihLoop (v.2.toNat - 1 - (bIdx + 1)) _ (by omega))
            dsimp only [Inv33]
            refine Entails.trans ?_ (sepExists_intro _ (bIdx + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _))
  have hScanPrev : first + BitVec.ofNat 64 (16 * (j + 1)) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * j) := by
    rw [show 16 * (j + 1) = 16 * j + 16 by omega]; bv_omega
  prog_enter; prog_pure_n 2
  refine wpOps_load_pod16_lo (A := insLexArch ext onExit) (i := j) rfl hj hBY
    (by simp [envGet, Val.as64, hScanPrev]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := insLexArch ext onExit) (i := j) rfl hj hBY
    (by simp [envGet, Val.as64, hScanPrev]) ?_
  prog_steps_block
  rw [hScanPrev, bv64_eq_zero_iff v.2, bv64_eq_zero_iff cand.2]
  by_cases hV0 : v.2.toNat = 0
  · simp only [hV0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValV hValC hV0
    by_cases hC0 : cand.2.toNat = 0
    · simp only [hC0, decide_true, ↓reduceIte]
      exact hB37 false (by rw [show reader.lexLt v cand = decide (cand.2.toNat ≠ 0) from hRes]; simp [hC0])
    · simp only [hC0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hB37 true (by rw [show reader.lexLt v cand = decide (cand.2.toNat ≠ 0) from hRes]; simp [hC0])
  · simp only [hV0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [bv64_eq_zero_iff cand.2]
    by_cases hC0 : cand.2.toNat = 0
    · simp only [hC0, decide_true, ↓reduceIte]
      exact hB37 false (bytesLt_of_zero_right reader hValC hC0)
    · simp only [hC0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv64_sub1_init hV0, bv64_sub1_init hC0]
      refine Entails.trans (Q := Inv33 (v.2.toNat - 1 - 0) _) ?_ (hLoop33 (v.2.toNat - 1 - 0) _)
      dsimp only [Inv33]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
      · unfold SliceBytesReader.lexLt; simp
      · simp [cand, BitVec.add_zero]

/-- Inner shift loop at `B30` (`hole = j + 1`): induction on `j`. -/
private theorem wpIns_B30_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {xs : List Pod16}
    {i lim : Nat} {v : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48) (hValid : ∀ x ∈ xs, reader.valid x)
    (hiLt : i < xs.length) (hLim : lim < 8) (hValV : reader.valid v)
    (hContB20 : ∀ ys' : List Pod16,
      ys'.Perm xs → PrefixSorted reader.lexLt ys' (i + 1) → lim + 1 < 8 →
      (ptsTo first .full (pod16ListBytes ys') ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 20
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 first, .int .w64 (BitVec.ofNat 64 (lim + 1))])
    (j : Nat) (ys : List Pod16)
    (hInv : InsHoleInv reader.lexLt xs ys i (j + 1) v) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first xs) 30
        [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1))), .int .w64 v.1,
         .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
         .int .w64 (first + BitVec.ofNat 64 (16 * (j + 1)))] := by
  have hord := strictWeakOrder_lexLt reader
  induction j generalizing ys with
  | zero =>
    have hLenY : ys.length = xs.length := hInv.1
    have h1 : 1 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have h0 : 0 < ys.length := by omega
    have hBY : 16 * ys.length ≤ 2 ^ 64 := by omega
    have hValC : reader.valid (ys[0]'h0) := by
      have h0Set : 0 < (ys.set 1 v).length := by rw [List.length_set]; exact h0
      have hMem : ys[0]'h0 ∈ ys.set 1 v := by
        rw [← List.getElem_set_ne (i := 1) (j := 0) (a := v) (h := by omega) (hj := h0Set)]
        exact List.getElem_mem h0Set
      exact valid_of_perm hValid hInv.2.2.2.1 _ hMem
    refine wpIns_B30_cmp hBY h0 hValV hValC ?_ ?_
    · intro hge
      have hFin := insHoleInv_finish_ge hord hInv hge
      exact wpIns_B19_finish_insert hLast hLenY hBound hiLt (by omega) hLim hFin.1 hFin.2
        (hContB20 _ hFin.1 hFin.2)
    · intro hlt
      prog_enter
      refine wpOps_load_pod16_v128 (A := insLexArch ext onExit) (i := 0) rfl h0 hBY
        (by simp [envGet, Val.as64]) ?_
      refine wpOps_store_pod16_v128 (A := insLexArch ext onExit) (i := 1) (v := ys[0]'h0)
        rfl h1 hBY (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
      prog_steps_block
      have hEq : (first + BitVec.ofNat 64 (16 * 0) != first) = false := by
        simp [Nat.mul_zero]
      simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hInv' := insHoleInv_step_shift hInv hlt
      have hFin := insHoleInv_finish_zero hord hInv'
      have hRes := wpIns_B19_finish_insert hLast (by rw [List.length_set]; exact hLenY) hBound
        hiLt (by omega) hLim hFin.1 hFin.2 (hContB20 _ hFin.1 hFin.2)
      simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hRes
  | succ k ih =>
    have hLenY : ys.length = xs.length := hInv.1
    have hk2 : k + 2 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have hk1 : k + 1 < ys.length := by omega
    have hBY : 16 * ys.length ≤ 2 ^ 64 := by omega
    have hValC : reader.valid (ys[k + 1]'hk1) := by
      have hkSet : k + 1 < (ys.set (k + 2) v).length := by rw [List.length_set]; exact hk1
      have hMem : ys[k + 1]'hk1 ∈ ys.set (k + 2) v := by
        rw [← List.getElem_set_ne (i := k + 2) (j := k + 1) (a := v) (h := by omega) (hj := hkSet)]
        exact List.getElem_mem hkSet
      exact valid_of_perm hValid hInv.2.2.2.1 _ hMem
    refine wpIns_B30_cmp hBY hk1 hValV hValC ?_ ?_
    · intro hge
      have hFin := insHoleInv_finish_ge hord hInv hge
      exact wpIns_B19_finish_insert hLast hLenY hBound hiLt (by omega) hLim hFin.1 hFin.2
        (hContB20 _ hFin.1 hFin.2)
    · intro hlt
      prog_enter
      refine wpOps_load_pod16_v128 (A := insLexArch ext onExit) (i := k + 1) rfl hk1 hBY
        (by simp [envGet, Val.as64]) ?_
      refine wpOps_store_pod16_v128 (A := insLexArch ext onExit) (i := k + 2) (v := ys[k + 1]'hk1)
        rfl hk2 hBY (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
      prog_steps_block
      have hNe0 : (first + BitVec.ofNat 64 (16 * (k + 1)) != first) = true := by
        have h := bv64_add_16_mul_ne_iff first (i := k + 1) (m := 0) (by omega) (by omega)
        simpa [Nat.mul_zero] using h
      simp only [hNe0, ↓reduceIte]
      have hInv' := insHoleInv_step_shift hInv hlt
      exact ih (ys.set (k + 2) (ys[k + 1]'hk1)) hInv'

/-- Outer-loop adjacent comparison `B21..B28`: compares `ys[i]` against `ys[i - 1]` via the
    inlined byte loop `B24..B27`, dispatching to `B20` (`false`) or `B29` (`true`). -/
private theorem wpIns_B21_cmp
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {xs ys : List Pod16}
    {i lim : Nat}
    (hBY : 16 * ys.length ≤ 2 ^ 64) (hiLt : i < ys.length) (hiPrev : i - 1 < ys.length)
    (hValV : reader.valid (ys[i]'hiLt)) (hValP : reader.valid (ys[i - 1]'hiPrev))
    (hB20 : reader.lexLt (ys[i]'hiLt) (ys[i - 1]'hiPrev) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 20
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 first, .int .w64 (BitVec.ofNat 64 lim)])
    (hB29 : reader.lexLt (ys[i]'hiLt) (ys[i - 1]'hiPrev) = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 29
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))), .int .w64 (ys[i]'hiLt).1,
           .int .w64 (BitVec.ofNat 64 lim), .int .w64 (ys[i]'hiLt).2]) :
    (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first xs) 21
        [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))), .int .w64 (BitVec.ofNat 64 lim)] := by
  let v := ys[i]'hiLt
  let p := ys[i - 1]'hiPrev
  have hB28 : ∀ (flag : Bool), reader.lexLt v p = flag →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 28
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))), .int .w64 v.1,
           .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact hB20 hEq
    | true =>
      have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hB29 hEq
  let Inv24 : Nat → List Val → SepProp := fun remV args =>
    ∃ₛ (bIdx : Nat),
      ⌜bIdx < v.2.toNat ∧ bIdx < p.2.toNat ∧ remV = v.2.toNat - 1 - bIdx ∧
        reader.lexLt v p =
          bytesLt ((reader.bytesOf v).drop bIdx) ((reader.bytesOf p).drop bIdx) ∧
        args = [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
          .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))), .int .w64 v.1,
          .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.2,
          .int .w64 (BitVec.ofNat 64 (p.2.toNat - 1 - bIdx)),
          .int .w64 (p.1 + BitVec.ofNat 64 bIdx),
          .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - bIdx)),
          .int .w64 (v.1 + BitVec.ofNat 64 bIdx)]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes ys))
  have hLoop24 := wpBlockTerm_loop_gen (A := insLexArch ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdInsSortIncPod16Lex_l2)
    (ab := ab) (post := insSortLexPost reader first xs) (tailPost := insSortLexPost reader first xs)
    (onExit := fun o _ => onExit o) 24 Inv24 (fun remV args ihLoop => by
    refine sepExists_elim fun bIdx => pure_sepConj_elim_left fun ⟨hiV, hiP, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hValV
    have hLenP : (reader.bytesOf p).length = p.2.toNat := reader.len_eq p hValP
    have hiV' : bIdx < (reader.bytesOf v).length := by omega
    have hiP' : bIdx < (reader.bytesOf p).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := insLexArch ext onExit) (s := v) (i := bIdx) rfl hValV hiV rfl ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := insLexArch ext onExit) (s := p) (i := bIdx) rfl hValP hiP rfl ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf v)[bIdx]'hiV' < (reader.bytesOf p)[bIdx]'hiP'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt v p = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiV' hiP' hlt
      exact Entails.trans (by sep_perm) (hB29 hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf p)[bIdx]'hiP' < (reader.bytesOf v)[bIdx]'hiV'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt v p = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiV' hiP' hlt hgt
        exact Entails.trans (by sep_perm) (hB20 hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt v p =
            bytesLt ((reader.bytesOf v).drop (bIdx + 1)) ((reader.bytesOf p).drop (bIdx + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiV' hiP' hlt hgt
        prog_enter; prog_steps_block
        have hEqV : (BitVec.ofNat 64 (v.2.toNat - 1 - bIdx) == 0#64) =
            decide (v.2.toNat - 1 - bIdx = 0) :=
          bv64_ofNat_eq_zero (by have := v.2.isLt; omega)
        have hEqP : (BitVec.ofNat 64 (p.2.toNat - 1 - bIdx) == 0#64) =
            decide (p.2.toNat - 1 - bIdx = 0) :=
          bv64_ofNat_eq_zero (by have := p.2.isLt; omega)
        rw [hEqV, hEqP]
        by_cases hVend : v.2.toNat - 1 - bIdx = 0
        · simp only [hVend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt v p = decide (bIdx + 1 < p.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenP]
          by_cases hPend : p.2.toNat - 1 - bIdx = 0
          · have hF : reader.lexLt v p = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hPend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB28 false hF)
          · have hT : reader.lexLt v p = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hPend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB28 true hT)
        · simp only [hVend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          have hNeP : (BitVec.ofNat 64 (p.2.toNat - 1 - bIdx) != 0#64) =
              decide (p.2.toNat - 1 - bIdx ≠ 0) := by
            simp only [bne, hEqP]; by_cases h : p.2.toNat - 1 - bIdx = 0 <;> simp [h]
          rw [hNeP]
          by_cases hPend : p.2.toNat - 1 - bIdx = 0
          · rw [decide_eq_false (by omega : ¬(p.2.toNat - 1 - bIdx ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hPend, decide_true]
            have hF : reader.lexLt v p = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB28 false hF)
          · rw [decide_eq_true (by omega : p.2.toNat - 1 - bIdx ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_sub1_ofNat_pred hVend v.2.isLt, bv64_sub1_ofNat_pred hPend p.2.isLt,
              bv64_add_ofNat_succ, bv64_add_ofNat_succ]
            refine Entails.trans ?_ (ihLoop (v.2.toNat - 1 - (bIdx + 1)) _ (by omega))
            dsimp only [Inv24]
            refine Entails.trans ?_ (sepExists_intro _ (bIdx + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _))
  prog_enter; prog_pure_n 2
  refine wpOps_load_pod16_hi (A := insLexArch ext onExit) (i := i - 1) rfl hiPrev hBY
    (by simp [envGet, Val.as64]) ?_
  refine wpOps_load_pod16_lo (A := insLexArch ext onExit) (i := i) rfl hiLt hBY
    (by simp [envGet, Val.as64]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := insLexArch ext onExit) (i := i) rfl hiLt hBY
    (by simp [envGet, Val.as64]) ?_
  prog_steps_block
  rw [bv64_eq_zero_iff v.2, bv64_eq_zero_iff p.2]
  by_cases hV0 : v.2.toNat = 0
  · simp only [hV0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValV hValP hV0
    by_cases hP0 : p.2.toNat = 0
    · simp only [hP0, decide_true, ↓reduceIte]
      exact hB28 false (by rw [show reader.lexLt v p = decide (p.2.toNat ≠ 0) from hRes]; simp [hP0])
    · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hB28 true (by rw [show reader.lexLt v p = decide (p.2.toNat ≠ 0) from hRes]; simp [hP0])
  · simp only [hV0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [bv64_eq_zero_iff p.2]
    by_cases hP0 : p.2.toNat = 0
    · simp only [hP0, decide_true, ↓reduceIte]
      exact hB28 false (bytesLt_of_zero_right reader hValP hP0)
    · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpOps_load_pod16_lo (A := insLexArch ext onExit) (i := i - 1) rfl hiPrev hBY
        (by simp [envGet, Val.as64]) ?_
      prog_steps_block
      rw [bv64_sub1_init hV0, bv64_sub1_init hP0]
      refine Entails.trans (Q := Inv24 (v.2.toNat - 1 - 0) _) ?_ (hLoop24 (v.2.toNat - 1 - 0) _)
      dsimp only [Inv24]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
      · unfold SliceBytesReader.lexLt; simp
      · simp [v, p, BitVec.add_zero]

/-- Outer insertion-sort loop at `B21`: induction on `rem = ys.length - i`. -/
private theorem wpIns_B21_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {xs : List Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48) (hValid : ∀ x ∈ xs, reader.valid x) (rem : Nat) :
    ∀ (i lim : Nat) (ys : List Pod16),
      ys.length - i = rem → 3 ≤ i → i < ys.length → lim < 8 →
      ys.Perm xs → PrefixSorted reader.lexLt ys i →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first xs) 21
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)), .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))), .int .w64 (BitVec.ofNat 64 lim)] := by
  have hord := strictWeakOrder_lexLt reader
  induction rem with
  | zero => intro i _ ys hrem _ hi; omega
  | succ rem' ih =>
    intro i lim ys hrem hi3 hiLt hLim hPerm hPref
    have hLen : ys.length = xs.length := hPerm.length_eq
    have hBY : 16 * ys.length ≤ 2 ^ 64 := by omega
    have hiPrev : i - 1 < ys.length := by omega
    have hContB20 : ∀ (ys' : List Pod16) (lim' : Nat),
        ys'.Perm xs → PrefixSorted reader.lexLt ys' (i + 1) → lim' < 8 →
        (ptsTo first .full (pod16ListBytes ys') ∗ reader.mem) ⊢
          wpInsBlk ext onExit ab (insSortLexPost reader first xs) 20
            [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 first, .int .w64 (BitVec.ofNat 64 lim')] := by
      intro ys' lim' hPerm' hPref' hLim'
      have hLen' : ys'.length = xs.length := hPerm'.length_eq
      prog_steps_block
      have hCond : (first + BitVec.ofNat 64 (16 * i) + 16#64 == last) = decide (i + 1 = xs.length) := by
        rw [bv64_16_mul_add_16, hLast, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
      rw [hCond]
      by_cases hDone : i + 1 = xs.length
      · simp only [hDone, decide_true, ↓reduceIte]
        exact wpIns_B41_true hPerm' (sortedBy_of_prefixSorted_ge (by omega) hPref')
      · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [bv64_16_mul_add_16]
        simpa only [show i + 1 - 1 = i by omega] using
          ih (i + 1) lim' ys' (by omega) (by omega) (by omega) hLim' hPerm' hPref'
    have hValI : reader.valid (ys[i]'hiLt) := valid_of_perm hValid hPerm _ (List.getElem_mem hiLt)
    have hValP : reader.valid (ys[i - 1]'hiPrev) := valid_of_perm hValid hPerm _ (List.getElem_mem hiPrev)
    refine wpIns_B21_cmp hBY hiLt hiPrev hValI hValP ?_ ?_
    · intro hge
      exact hContB20 ys lim hPerm (prefixSorted_step_no_shift hord hiLt (by omega) hPref hge) hLim
    · intro hlt
      prog_enter
      refine wpOps_load_pod16_v128 (A := insLexArch ext onExit) (i := i - 1) rfl hiPrev hBY
        (by simp [envGet, Val.as64]) ?_
      prog_pure_n 2
      refine wpOps_store_pod16_v128 (A := insLexArch ext onExit) (i := i) (v := ys[i - 1]'hiPrev)
        rfl hiLt hBY (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
      prog_term; prog_term
      have hInv0 : InsHoleInv reader.lexLt xs ys i ((i - 1) + 1) (ys[i]'hiLt) := by
        rw [show i - 1 + 1 = i by omega]; exact insHoleInv_init hPerm hiLt hPref
      have hInv1 : InsHoleInv reader.lexLt xs (ys.set i (ys[i - 1]'hiPrev)) i (i - 1) (ys[i]'hiLt) := by
        simpa only [show i - 1 + 1 = i by omega] using insHoleInv_step_shift hInv0 hlt
      have hInv1' : InsHoleInv reader.lexLt xs (ys.set i (ys[i - 1]'hiPrev)) i ((i - 2) + 1) (ys[i]'hiLt) := by
        rwa [show i - 2 + 1 = i - 1 by omega]
      have hRes := wpIns_B30_inner hLast hBound hValid (by omega) hLim hValI
        (fun ys' hP' hPr' hL' => hContB20 ys' (lim + 1) hP' hPr' hL') (i - 2)
        (ys.set i (ys[i - 1]'hiPrev)) hInv1'
      rwa [show i - 2 + 1 = i - 1 by omega] at hRes

/-! ## 4. Small-Size Cases (`n = 2, 3, 4, 5`) & Prefix `sort3` (`n ≥ 6`) -/

private theorem wpIns_B3_len2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {first last : BitVec 64} {a0 a1 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 2))
    (hValid : ∀ x ∈ [a0, a1], reader.valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem) ⊢
      wpInsBlk ext onExit ab (insSortLexPost reader first [a0, a1]) 3
        [.int .w64 first, .int .w64 last] := by
  have hord := strictWeakOrder_lexLt reader
  have hB : 16 * [a0, a1].length ≤ 2 ^ 64 := by simp
  have h0 : 0 < [a0, a1].length := by simp
  have h1 : 1 < [a0, a1].length := by simp
  have hV0 : reader.valid a0 := hValid a0 (by simp)
  have hV1 : reader.valid a1 := hValid a1 (by simp)
  have hP1 : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (16 * 1) := by
    rw [hLast]; bv_omega
  have hB11 : reader.lexLt a1 a0 = true →
      (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first [a0, a1]) 11
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * 1))] := by
    intro hlt
    prog_enter
    refine wpOps_load_pod16_v128 (A := insLexArch ext onExit) (i := 1) rfl h1 hB
      (by simp [envGet, Val.as64]) ?_
    refine wpOps_load_pod16_v128 (A := insLexArch ext onExit) (i := 0) rfl h0 hB
      (by simp [envGet, Val.as64]) ?_
    refine wpOps_store_pod16_v128 (A := insLexArch ext onExit) (i := 0) (v := a1) rfl h0 hB
      (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    refine wpOps_store_pod16_v128 (A := insLexArch ext onExit) (i := 1) (v := a0) rfl
      (by simp) (by simp) (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
    prog_term; prog_term
    exact wpIns_B41_true (xs' := [a1, a0]) (List.Perm.swap a0 a1 [])
      (sortedBy_two (hord.le_of_lt hlt))
  have hB10 : ∀ (flag : Bool), reader.lexLt a1 a0 = flag →
      (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem) ⊢
        wpInsBlk ext onExit ab (insSortLexPost reader first [a0, a1]) 10
          [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * 1)),
           .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact wpIns_B41_true (List.Perm.refl _) (sortedBy_two hEq)
    | true =>
      have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hB11 hEq
  let Inv6 : Nat → List Val → SepProp := fun rem1 args =>
    ∃ₛ (bIdx : Nat),
      ⌜bIdx < a1.2.toNat ∧ bIdx < a0.2.toNat ∧ rem1 = a1.2.toNat - 1 - bIdx ∧
        reader.lexLt a1 a0 =
          bytesLt ((reader.bytesOf a1).drop bIdx) ((reader.bytesOf a0).drop bIdx) ∧
        args = [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * 1)),
          .int .w64 (a1.1 + BitVec.ofNat 64 bIdx),
          .int .w64 (a0.1 + BitVec.ofNat 64 bIdx),
          .int .w64 (BitVec.ofNat 64 (a1.2.toNat - 1 - bIdx)),
          .int .w64 (BitVec.ofNat 64 (a0.2.toNat - 1 - bIdx))]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes [a0, a1]))
  have hLoop6 := wpBlockTerm_loop_gen (A := insLexArch ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdInsSortIncPod16Lex_l2)
    (ab := ab) (post := insSortLexPost reader first [a0, a1])
    (tailPost := insSortLexPost reader first [a0, a1])
    (onExit := fun o _ => onExit o) 6 Inv6 (fun rem1 args ihLoop => by
    refine sepExists_elim fun bIdx => pure_sepConj_elim_left fun ⟨hi1, hi0, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLen1 : (reader.bytesOf a1).length = a1.2.toNat := reader.len_eq a1 hV1
    have hLen0 : (reader.bytesOf a0).length = a0.2.toNat := reader.len_eq a0 hV0
    have hi1' : bIdx < (reader.bytesOf a1).length := by omega
    have hi0' : bIdx < (reader.bytesOf a0).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := insLexArch ext onExit) (s := a1) (i := bIdx) rfl hV1 hi1 rfl ?_
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := insLexArch ext onExit) (s := a0) (i := bIdx) rfl hV0 hi0 rfl ?_
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a1)[bIdx]'hi1' < (reader.bytesOf a0)[bIdx]'hi0'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a1 a0 = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hi1' hi0' hlt
      exact Entails.trans (by sep_perm) (hB11 hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf a0)[bIdx]'hi0' < (reader.bytesOf a1)[bIdx]'hi1'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a1 a0 = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hi1' hi0' hlt hgt
        exact Entails.trans (by sep_perm) (wpIns_B41_true (List.Perm.refl _) (sortedBy_two hRes))
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a1 a0 =
            bytesLt ((reader.bytesOf a1).drop (bIdx + 1)) ((reader.bytesOf a0).drop (bIdx + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hi1' hi0' hlt hgt
        prog_enter; prog_steps_block
        have hEq1 : (BitVec.ofNat 64 (a1.2.toNat - 1 - bIdx) == 0#64) =
            decide (a1.2.toNat - 1 - bIdx = 0) :=
          bv64_ofNat_eq_zero (by have := a1.2.isLt; omega)
        have hEq0 : (BitVec.ofNat 64 (a0.2.toNat - 1 - bIdx) == 0#64) =
            decide (a0.2.toNat - 1 - bIdx = 0) :=
          bv64_ofNat_eq_zero (by have := a0.2.isLt; omega)
        rw [hEq1, hEq0]
        by_cases h1end : a1.2.toNat - 1 - bIdx = 0
        · simp only [h1end, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a1 a0 = decide (bIdx + 1 < a0.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLen0]
          by_cases h0end : a0.2.toNat - 1 - bIdx = 0
          · have hF : reader.lexLt a1 a0 = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [h0end, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB10 false hF)
          · have hT : reader.lexLt a1 a0 = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [h0end, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB10 true hT)
        · simp only [h1end, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          have hNe0 : (BitVec.ofNat 64 (a0.2.toNat - 1 - bIdx) != 0#64) =
              decide (a0.2.toNat - 1 - bIdx ≠ 0) := by
            simp only [bne, hEq0]; by_cases h : a0.2.toNat - 1 - bIdx = 0 <;> simp [h]
          rw [hNe0]
          by_cases h0end : a0.2.toNat - 1 - bIdx = 0
          · rw [decide_eq_false (by omega : ¬(a0.2.toNat - 1 - bIdx ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, h0end, decide_true]
            have hF : reader.lexLt a1 a0 = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB10 false hF)
          · rw [decide_eq_true (by omega : a0.2.toNat - 1 - bIdx ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_sub1_ofNat_pred h1end a1.2.isLt, bv64_sub1_ofNat_pred h0end a0.2.isLt,
              bv64_add_ofNat_succ, bv64_add_ofNat_succ]
            refine Entails.trans ?_ (ihLoop (a1.2.toNat - 1 - (bIdx + 1)) _ (by omega))
            dsimp only [Inv6]
            refine Entails.trans ?_ (sepExists_intro _ (bIdx + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _))
  prog_enter; prog_pure_n 2
  refine wpOps_load_pod16_hi (A := insLexArch ext onExit) (i := 0) rfl h0 hB
    (by simp [envGet, Val.as64]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_lo (A := insLexArch ext onExit) (i := 1) rfl h1 hB
    (by simp [envGet, Val.as64, hP1]) ?_
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := insLexArch ext onExit) (i := 1) rfl h1 hB
    (by simp [envGet, Val.as64, hP1]) ?_
  prog_steps_block
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hP1]
  simp only [bv64_eq_zero_iff a1.2, bv64_eq_zero_iff a0.2]
  by_cases h10 : a1.2.toNat = 0
  · simp only [h10, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hV1 hV0 h10
    by_cases h00 : a0.2.toNat = 0
    · simp only [h00, decide_true, ↓reduceIte]
      exact hB10 false (by rw [hRes]; simp [h00])
    · simp only [h00, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hB10 true (by rw [hRes]; simp [h00])
  · simp only [h10, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [bv64_eq_zero_iff a0.2]
    by_cases h00 : a0.2.toNat = 0
    · simp only [h00, decide_true, ↓reduceIte]
      exact hB10 false (bytesLt_of_zero_right reader hV0 h00)
    · simp only [h00, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpOps_load_pod16_lo (A := insLexArch ext onExit) (i := 0) rfl h0 hB
        (by simp [envGet, Val.as64]) ?_
      prog_steps_block
      rw [bv64_sub1_init h10, bv64_sub1_init h00]
      refine Entails.trans (Q := Inv6 (a1.2.toNat - 1 - 0) _) ?_ (hLoop6 (a1.2.toNat - 1 - 0) _)
      dsimp only [Inv6]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left ⟨by omega, by omega, rfl, ?_, ?_⟩ (by sep_perm)
      · unfold SliceBytesReader.lexLt; simp
      · simp [BitVec.add_zero]

private theorem wpIns_B16_len3
    {symAddr : SymId → BitVec 64} {reader : SliceBytesReader}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compArg : BitVec 64} {a0 a1 a2 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 3))
    (hValid : ∀ x ∈ [a0, a1, a2], reader.valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1, a2]) ∗ reader.mem) ⊢
      wpInsBlk (insSortLexExt symAddr reader) onExit ab
        (insSortLexPost reader first [a0, a1, a2]) 16
        [.int .w64 first, .int .w64 last, .int .w64 compArg] := by
  let ext := insSortLexExt symAddr reader
  let sp := V4CallSpec.ofCallSpecExact 2 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2)
  have hCall : arm64V4Arch.hasCall ext 1 2 sp := by
    change ext.calls 1 2 sp
    exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 1 2 _ (a0, a1, a2))
  have hP2 : last - 16#64 = first + 32#64 := by rw [hLast]; bv_omega
  prog_enter; prog_pure_n 6
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := insSortLexProg) (ext := ext)
    (spec := sp) (F := emp) rfl hCall ?_ ?_
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort3Pod16LexSpec, CallSpec.fn4_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP2]
    rw [ptsTo_pod16List_three]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp)⟩
    refine Entails.trans (Q := (⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2⌝ ∗
      ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ reader.mem) ∗ emp) ?_ (Entails.refl _)
    rw [sepConj_emp]
    exact Entails.trans (pure_sepConj_intro_left hV (Entails.refl _)) (by sep_perm)
  · intro rets
    dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort3Pod16LexSpec, CallSpec.fn4_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP2]
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ (b0 b1 b2 : Pod16),
        ⌜[b0, b1, b2].Perm [a0, a1, a2] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
        ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
        ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ reader.mem) ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun b0 => sepExists_elim fun b1 =>
        sepExists_elim fun b2 => pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes [b0, b1, b2]) ∗ reader.mem)
        (by rw [ptsTo_pod16List_three]; sep_perm) ?_
      prog_term; prog_term
      exact wpIns_B41_true hP hS

private theorem wpIns_B40_len4
    {symAddr : SymId → BitVec 64} {reader : SliceBytesReader}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compArg : BitVec 64} {a0 a1 a2 a3 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 4))
    (hValid : ∀ x ∈ [a0, a1, a2, a3], reader.valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1, a2, a3]) ∗ reader.mem) ⊢
      wpInsBlk (insSortLexExt symAddr reader) onExit ab
        (insSortLexPost reader first [a0, a1, a2, a3]) 40
        [.int .w64 first, .int .w64 last, .int .w64 compArg] := by
  let ext := insSortLexExt symAddr reader
  let sp := V4CallSpec.ofCallSpecExact 3 5 0 (stdSort4Pod16LexSpec reader a0 a1 a2 a3)
  have hCall : arm64V4Arch.hasCall ext 2 3 sp := by
    change ext.calls 2 3 sp
    exact Arm64EnvCtx.withCallFam_self _ 2 3 _ (a0, a1, a2, a3)
  have hP3 : last - 16#64 = first + 48#64 := by rw [hLast]; bv_omega
  prog_enter; prog_pure_n 8
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := insSortLexProg) (ext := ext)
    (spec := sp) (F := emp) rfl hCall ?_ ?_
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort4Pod16LexSpec, CallSpec.fn5_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP3]
    rw [ptsTo_pod16List_four]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧ reader.valid a3 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp), hValid a3 (by simp)⟩
    refine Entails.trans (Q := (⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧ reader.valid a3⌝ ∗
      ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
      reader.mem) ∗ emp) ?_ (Entails.refl _)
    rw [sepConj_emp]
    exact Entails.trans (pure_sepConj_intro_left hV (Entails.refl _)) (by sep_perm)
  · intro rets
    dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort4Pod16LexSpec, CallSpec.fn5_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP3]
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ (b0 b1 b2 b3 : Pod16),
        ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy reader.lexLt [b0, b1, b2, b3]⌝ ∗
        ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
        ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ ptsTo (first + 48#64) .full (pod16Bytes b3) ∗
        reader.mem) ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun b0 => sepExists_elim fun b1 =>
        sepExists_elim fun b2 => sepExists_elim fun b3 => pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes [b0, b1, b2, b3]) ∗ reader.mem)
        (by rw [ptsTo_pod16List_four]; sep_perm) ?_
      prog_term; prog_term
      exact wpIns_B41_true hP hS

private theorem wpIns_B15_len5
    {symAddr : SymId → BitVec 64} {reader : SliceBytesReader}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compArg : BitVec 64} {a0 a1 a2 a3 a4 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 5))
    (hValid : ∀ x ∈ [a0, a1, a2, a3, a4], reader.valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1, a2, a3, a4]) ∗ reader.mem) ⊢
      wpInsBlk (insSortLexExt symAddr reader) onExit ab
        (insSortLexPost reader first [a0, a1, a2, a3, a4]) 15
        [.int .w64 first, .int .w64 last, .int .w64 compArg] := by
  let ext := insSortLexExt symAddr reader
  let sp := V4CallSpec.ofCallSpecExact 1 6 0 (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)
  have hCall : arm64V4Arch.hasCall ext 0 1 sp := by
    change ext.calls 0 1 sp
    exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 0 1 _ (a0, a1, a2, a3, a4)))
  have hP4 : last - 16#64 = first + 64#64 := by rw [hLast]; bv_omega
  prog_enter; prog_pure_n 8
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := insSortLexProg) (ext := ext)
    (spec := sp) (F := emp) rfl hCall ?_ ?_
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort5Pod16LexSpec, CallSpec.fn6_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP4]
    rw [ptsTo_pod16List_five]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧ reader.valid a3 ∧ reader.valid a4 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp),
       hValid a3 (by simp), hValid a4 (by simp)⟩
    refine Entails.trans (Q := (⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧
      reader.valid a3 ∧ reader.valid a4⌝ ∗
      ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (first + 64#64) .full (pod16Bytes a4) ∗ reader.mem) ∗ emp) ?_ (Entails.refl _)
    rw [sepConj_emp]
    exact Entails.trans (pure_sepConj_intro_left hV (Entails.refl _)) (by sep_perm)
  · intro rets
    dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort5Pod16LexSpec, CallSpec.fn6_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP4]
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ (b0 b1 b2 b3 b4 : Pod16),
        ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧
          SortedBy reader.lexLt [b0, b1, b2, b3, b4]⌝ ∗
        ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
        ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ ptsTo (first + 48#64) .full (pod16Bytes b3) ∗
        ptsTo (first + 64#64) .full (pod16Bytes b4) ∗ reader.mem) ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun b0 => sepExists_elim fun b1 => sepExists_elim fun b2 =>
        sepExists_elim fun b3 => sepExists_elim fun b4 => pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes [b0, b1, b2, b3, b4]) ∗ reader.mem)
        (by rw [ptsTo_pod16List_five]; sep_perm) ?_
      prog_term; prog_term
      exact wpIns_B41_true hP hS

private theorem wpIns_B17_ge3
    {symAddr : SymId → BitVec 64} {reader : SliceBytesReader}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compArg : BitVec 64} {a0 a1 a2 : Pod16} {rest : List Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * (a0 :: a1 :: a2 :: rest).length))
    (hBound : 16 * (a0 :: a1 :: a2 :: rest).length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ (a0 :: a1 :: a2 :: rest), reader.valid x) :
    (ptsTo first .full (pod16ListBytes (a0 :: a1 :: a2 :: rest)) ∗ reader.mem) ⊢
      wpInsBlk (insSortLexExt symAddr reader) onExit ab
        (insSortLexPost reader first (a0 :: a1 :: a2 :: rest)) 17
        [.int .w64 first, .int .w64 last, .int .w64 compArg] := by
  let xs := a0 :: a1 :: a2 :: rest
  let ext := insSortLexExt symAddr reader
  let sp := V4CallSpec.ofCallSpecExact 2 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2)
  have hCall : arm64V4Arch.hasCall ext 1 2 sp := by
    change ext.calls 1 2 sp
    exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 1 2 _ (a0, a1, a2))
  have hB3 : 16 * (3 + rest.length) ≤ 2 ^ 64 := by
    have : (a0 :: a1 :: a2 :: rest).length = 3 + rest.length := by simp; omega
    omega
  prog_enter; prog_pure_n 12
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := insSortLexProg) (ext := ext)
    (spec := sp) (F := ptsTo (first + 48#64) .full (pod16ListBytes rest)) rfl hCall ?_ ?_
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort3Pod16LexSpec, CallSpec.fn4_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    rw [ptsTo_pod16List_three_append first a0 a1 a2 rest hB3]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp)⟩
    refine Entails.trans (Q := (⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2⌝ ∗
      ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ reader.mem) ∗
      ptsTo (first + 48#64) .full (pod16ListBytes rest)) ?_ (Entails.refl _)
    exact Entails.trans (pure_sepConj_intro_left hV (Entails.refl _)) (by sep_perm)
  · intro rets
    dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort3Pod16LexSpec, CallSpec.fn4_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ (b0 b1 b2 : Pod16),
        ⌜[b0, b1, b2].Perm [a0, a1, a2] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
        ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
        ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ reader.mem) ∗
        ptsTo (first + 48#64) .full (pod16ListBytes rest)) ⊢ _
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun b0 => sepExists_elim fun b1 => sepExists_elim fun b2 => ?_
      refine Entails.trans (Q := ⌜[b0, b1, b2].Perm [a0, a1, a2] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
        (ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
         ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ reader.mem ∗
         ptsTo (first + 48#64) .full (pod16ListBytes rest))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hP3, hS3⟩ => ?_
      let ys := b0 :: b1 :: b2 :: rest
      have hPerm : ys.Perm xs := List.Perm.append_right rest hP3
      have hPref : PrefixSorted reader.lexLt ys 3 := prefixSorted_three_of_sortedBy hS3
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes ys) ∗ reader.mem)
        (by rw [ptsTo_pod16List_three_append first b0 b1 b2 rest hB3]; sep_perm) ?_
      prog_steps_block
      have hCond : (first + 48#64 == last) = decide (3 = xs.length) := by
        rw [show first + 48#64 = first + BitVec.ofNat 64 (16 * 3) by bv_omega,
          hLast, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
      rw [hCond]
      by_cases hEq3 : 3 = xs.length
      · simp only [hEq3, decide_true, ↓reduceIte]
        exact wpIns_B41_true hPerm (sortedBy_of_prefixSorted_ge (by rw [hPerm.length_eq]; omega) hPref)
      · simp only [hEq3, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [show first + 32#64 = first + BitVec.ofNat 64 (16 * (3 - 1)) by bv_omega,
          show first + 48#64 = first + BitVec.ofNat 64 (16 * 3) by bv_omega]
        exact wpIns_B21_outer hLast hBound hValid (ys.length - 3) 3 0 ys rfl
          (by omega) (by have hLY := hPerm.length_eq; have hLX : xs.length = rest.length + 3 := by simp [xs]
                         omega)
          (by omega) hPerm hPref

/-! ## 5. Entry Dispatch (`B0..B2, B12..B14`) & Public `FnSpecAt` / `AbiCallOk` Exports -/

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val) (k : List (BitVec 64) → SepProp),
    matchGprList n args k ⊢
      ∃ₛ xs : List (BitVec 64), ⌜xs.length = n ∧ args = xs.map (Val.int .w64)⌝ ∗ k xs
  | 0, [], k => by
    refine Entails.trans ?_ (sepExists_intro _ [])
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)
  | 0, _ :: _, _ => pure_elim False.elim
  | _ + 1, [], _ => pure_elim False.elim
  | n + 1, .int .w64 a :: rest, k => by
    dsimp only [matchGprList]
    refine Entails.trans (matchGprList_elim n rest (fun xs => k (a :: xs))) ?_
    refine sepExists_elim fun xs => pure_sepConj_elim_left fun ⟨hlen, hrest⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (a :: xs))
    exact pure_sepConj_intro_left ⟨by simp [hlen], by simp [hrest]⟩ (Entails.refl _)
  | _ + 1, .int .w8 _ :: _, _ => pure_elim False.elim
  | _ + 1, .int .w16 _ :: _, _ => pure_elim False.elim
  | _ + 1, .int .w32 _ :: _, _ => pure_elim False.elim
  | _ + 1, .bool _ :: _, _ => pure_elim False.elim
  | _ + 1, .v128 _ :: _, _ => pure_elim False.elim

private theorem wpProgCall_stdInsSortIncPod16Lex
    {symAddr : SymId → BitVec 64} {reader : SliceBytesReader}
    {onExit : ProcessOutcome → Prop} (xs : List Pod16) (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 3 1 (stdInsSortIncPod16LexSpec reader xs)).pre args ⊢
      wpProgCall arm64V4Arch .erased insSortLexProg (insSortLexExt symAddr reader)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 args
        ((V4CallSpec.ofCallSpecExact 0 3 1 (stdInsSortIncPod16LexSpec reader xs)).post args) := by
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdInsSortIncPod16LexSpec, CallSpec.fn3]
  refine Entails.trans (matchGprList_elim 3 args _) ?_
  refine sepExists_elim fun gprs => pure_sepConj_elim_left fun ⟨hgLen, hArgsEq⟩ => ?_
  rcases gprs with _ | ⟨first, _ | ⟨last, _ | ⟨compArg, _ | _⟩⟩⟩ <;> simp at hgLen
  subst hArgsEq
  dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLast, hValid⟩ => ?_
  refine Entails.trans (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)) ?_ ?_
  · refine Entails.trans (sepConj_mono (ptsTo_pod16List_len_bound first .full xs) (Entails.refl _)) ?_
    sep_perm
  refine pure_sepConj_elim_left fun hBound => ?_
  prog_inline
  intro ab _
  change _ ⊢ wpInsBlk _ onExit ab (insSortLexPost reader first xs) 0
    [.int .w64 first, .int .w64 last, .int .w64 compArg]
  prog_steps_block
  have hSub : last - first = BitVec.ofNat 64 (16 * xs.length) := by
    rw [hLast]; bv_omega
  have hAsr : (last - first).sshiftRight 4 = BitVec.ofNat 64 xs.length := by
    rw [hSub]; exact bv64_asr4_16_mul xs.length (by omega)
  rw [hAsr, bv64_two_slt_ofNat (by omega), bv64_two_ule_ofNat (by omega)]
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, rest⟩⟩⟩⟩⟩
  · simp only [List.length_nil]
    change _ ⊢ if false = true then _ else _
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    exact wpIns_B41_true (List.Perm.refl _) (sortedBy_nil _)
  · simp only [List.length_cons, List.length_nil]
    change _ ⊢ if false = true then _ else _
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    exact wpIns_B41_true (List.Perm.refl _) (sortedBy_singleton _ x0)
  · simp only [List.length_cons, List.length_nil]
    change _ ⊢ if false = true then _ else _
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    change _ ⊢ if true = true then _ else _
    simp only [↓reduceIte]
    prog_steps_block
    exact wpIns_B3_len2 hLast hValid
  · simp only [List.length_cons, List.length_nil]
    change _ ⊢ if true = true then _ else _
    simp only [↓reduceIte]
    prog_steps_block
    exact wpIns_B16_len3 hLast hValid
  · simp only [List.length_cons, List.length_nil]
    change _ ⊢ if true = true then _ else _
    simp only [↓reduceIte]
    prog_steps_block; prog_steps_block
    exact wpIns_B40_len4 hLast hValid
  · cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil]
      change _ ⊢ if true = true then _ else _
      simp only [↓reduceIte]
      prog_steps_block; prog_steps_block; prog_steps_block
      exact wpIns_B15_len5 hLast hValid
    | cons x5 tail =>
      have hGt2 : decide (2 < (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length) = true := by simp
      simp only [hGt2, ↓reduceIte]; prog_steps_block
      have hNe3 : (BitVec.ofNat 64 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length == 3#64) = false := by
        change (BitVec.ofNat 64 _ == BitVec.ofNat 64 3) = false
        rw [bv64_ofNat_eq_iff (by omega) (by omega)]; simp
      simp only [hNe3, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
      have hNe4 : (BitVec.ofNat 64 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length == 4#64) = false := by
        change (BitVec.ofNat 64 _ == BitVec.ofNat 64 4) = false
        rw [bv64_ofNat_eq_iff (by omega) (by omega)]; simp
      simp only [hNe4, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
      have hNe5 : (BitVec.ofNat 64 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length != 5#64) = true := by
        change (BitVec.ofNat 64 _ != BitVec.ofNat 64 5) = true
        rw [bv64_ofNat_ne_iff (by omega) (by omega)]; simp
      simp only [hNe5, ↓reduceIte]
      exact wpIns_B17_ge3 hLast hBound hValid

private theorem pod16LexSymMap_sort3 (sort3Sym sort4Sym sort5Sym : String) :
    pod16LexSymMap (sort3Sym := sort3Sym) (sort4Sym := sort4Sym) (sort5Sym := sort5Sym)
      (s := stdSort3Pod16LexSym) = sort3Sym := by
  unfold pod16LexSymMap
  have h1 : (stdSort3Pod16LexSym == stdIntrosortPod16LexSym) = false := by decide
  simp [h1]

private theorem pod16LexSymMap_sort4 (sort3Sym sort4Sym sort5Sym : String) :
    pod16LexSymMap (sort3Sym := sort3Sym) (sort4Sym := sort4Sym) (sort5Sym := sort5Sym)
      (s := stdSort4Pod16LexSym) = sort4Sym := by
  unfold pod16LexSymMap
  have h1 : (stdSort4Pod16LexSym == stdIntrosortPod16LexSym) = false := by decide
  have h2 : (stdSort4Pod16LexSym == stdSort3Pod16LexSym) = false := by decide
  simp [h1, h2]

private theorem pod16LexSymMap_sort5 (sort3Sym sort4Sym sort5Sym : String) :
    pod16LexSymMap (sort3Sym := sort3Sym) (sort4Sym := sort4Sym) (sort5Sym := sort5Sym)
      (s := stdSort5Pod16LexSym) = sort5Sym := by
  unfold pod16LexSymMap
  have h1 : (stdSort5Pod16LexSym == stdIntrosortPod16LexSym) = false := by decide
  have h2 : (stdSort5Pod16LexSym == stdSort3Pod16LexSym) = false := by decide
  have h3 : (stdSort5Pod16LexSym == stdSort4Pod16LexSym) = false := by decide
  simp [h1, h2, h3]

public section

/-- Decidable (`by decide`) matcher for `std::__1::__insertion_sort_incomplete` on 16-byte slices
    with an inlined unsigned lexicographical comparator, parameterized by callee symbol names
    for `__sort3`, `__sort4`, and `__sort5`. -/
@[expose] def isStdInsSortIncPod16LexAtomSym (atom : CodeAtom)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym) : Bool :=
  let idMap := sortIdMap1 canonStdInsSortIncPod16LexId atom.id
  let symMap := pod16LexSymMap (sort3Sym := sort3Sym) (sort4Sym := sort4Sym) (sort5Sym := sort5Sym)
  atom.bytes == stdInsSortIncPod16LexCanonAtom.bytes &&
  atom.relocs == stdInsSortIncPod16LexCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic `FnSpecAt` for `std::__1::__insertion_sort_incomplete` on 16-byte slices
    with an inlined unsigned lexicographical comparator over `SliceBytesReader`, parameterized
    by callee symbol names `sort3Sym`, `sort4Sym`, and `sort5Sym`. -/
theorem libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (hMatch : isStdInsSortIncPod16LexAtomSym real sort3Sym sort4Sym sort5Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeak4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hSort3 : ∀ a0 a1 a2 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (stdInsSortIncPod16LexSpec reader xs) := by
  have ⟨hBytes, hRels, hAlign⟩ :
      real.bytes = stdInsSortIncPod16LexCanonAtom.bytes ∧
      real.relocs = stdInsSortIncPod16LexCanonAtom.relocs.map
        (remapReloc0 (sortIdMap1 canonStdInsSortIncPod16LexId real.id)
          (pod16LexSymMap (sort3Sym := sort3Sym) (sort4Sym := sort4Sym) (sort5Sym := sort5Sym))) ∧
      Nat.max real.align 4 % 4 = 0 := by
    unfold isStdInsSortIncPod16LexAtomSym at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := sortIdMap1 canonStdInsSortIncPod16LexId real.id
  let symMap := pod16LexSymMap (sort3Sym := sort3Sym) (sort4Sym := sort4Sym) (sort5Sym := sort5Sym)
  let pl' := pullPlacement0 pl idMap symMap
  have hCanonId : real.id = idMap stdInsSortIncPod16LexCanonAtom.id := by
    change real.id = sortIdMap1 canonStdInsSortIncPod16LexId real.id canonStdInsSortIncPod16LexId
    simp [sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdInsSortIncPod16LexCanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hCanonId rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdInsSortIncPod16LexCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hCanonId hRels)
  have hLookup0 : stdInsSortIncPod16Lex_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hLookup1 : stdInsSortIncPod16Lex_ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false) := by decide
  have hLookup2 : stdInsSortIncPod16Lex_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
  have hLookup3 : stdInsSortIncPod16Lex_ccTable.lookup 3 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr sort5Sym
    else if s == 1 then pl.symAddr sort3Sym
    else if s == 2 then pl.symAddr sort4Sym
    else pl.atomAddr real.id
  let ext := insSortLexExt symAddr reader
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 304
    else if s == 1 then 80
    else if s == 2 then 176
    else 368
  have hExt0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty symAddr stdInsSortIncPod16Lex_ccTable) stackOf .sysv :=
    arm64ExtSound_empty symAddr stdInsSortIncPod16Lex_ccTable stackOf
  have hExt1 := arm64ExtSound_withCallFam_callSpec hExt0
    (α := Pod16 × Pod16 × Pod16 × Pod16 × Pod16)
    (sym := 0) (ccId := 1) (nArgs := 6) (nRets := 0) (sn := fun _ => 304)
    (specFam := fun t => stdSort5Pod16LexSpec reader t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    hLookup1 (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun t => hSort5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
  have hExt2 := arm64ExtSound_withCallFam_callSpec hExt1
    (α := Pod16 × Pod16 × Pod16)
    (sym := 1) (ccId := 2) (nArgs := 4) (nRets := 0) (sn := fun _ => 80)
    (specFam := fun t => stdSort3Pod16LexSpec reader t.1 t.2.1 t.2.2)
    hLookup2 (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun t => hSort3 t.1 t.2.1 t.2.2)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_callSpec hExt2
      (α := Pod16 × Pod16 × Pod16 × Pod16)
      (sym := 2) (ccId := 3) (nArgs := 5) (nRets := 0) (sn := fun _ => 176)
      (specFam := fun t => stdSort4Pod16LexSpec reader t.1 t.2.1 t.2.2.1 t.2.2.2)
      hLookup3 (fun _ => rfl) (fun _ => Nat.le_refl _)
      (fun t => hSort4 t.1 t.2.1 t.2.2.1 t.2.2.2)
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 3) .sysv stdInsSortIncPod16Lex_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := stdInsSortIncPod16Lex_lowerSoundWith onExit pl' ctx envCtx
      304 (fun d => stackOf d.sym) hCode' hVen'
      (by
        intro d hd
        simp only [stdInsSortIncPod16Lex_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [stackOf])
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stdInsSortIncPod16Lex_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨?_, ?_⟩
          · change pl'.undefWeak stdSort5Pod16LexSym = false
            simpa [pl', pullPlacement0, symMap, pod16LexSymMap_sort5,
              LinkPlacement.isUndefWeakTarget] using hWeak5
          · have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
            have hAddr : pl'.resolveTarget (.sym stdSort5Pod16LexSym true) 0 = ext.symAddr 0 := by
              change pl'.symAddr stdSort5Pod16LexSym + 0#64 = pl.symAddr sort5Sym
              rw [BitVec.add_zero]
              simp [pl', pullPlacement0, symMap, pod16LexSymMap_sort5]
            change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdSort5Pod16LexSym true) 0)
              (V4CallSpec.toCallSpec sig spec)
            rw [hAddr]; exact hSpec
        · refine ⟨?_, ?_⟩
          · change pl'.undefWeak stdSort3Pod16LexSym = false
            simpa [pl', pullPlacement0, symMap, pod16LexSymMap_sort3,
              LinkPlacement.isUndefWeakTarget] using hWeak3
          · have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
            have hAddr : pl'.resolveTarget (.sym stdSort3Pod16LexSym true) 0 = ext.symAddr 1 := by
              change pl'.symAddr stdSort3Pod16LexSym + 0#64 = pl.symAddr sort3Sym
              rw [BitVec.add_zero]
              simp [pl', pullPlacement0, symMap, pod16LexSymMap_sort3]
            change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdSort3Pod16LexSym true) 0)
              (V4CallSpec.toCallSpec sig spec)
            rw [hAddr]; exact hSpec
        · refine ⟨?_, ?_⟩
          · change pl'.undefWeak stdSort4Pod16LexSym = false
            simpa [pl', pullPlacement0, symMap, pod16LexSymMap_sort4,
              LinkPlacement.isUndefWeakTarget] using hWeak4
          · have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
            have hAddr : pl'.resolveTarget (.sym stdSort4Pod16LexSym true) 0 = ext.symAddr 2 := by
              change pl'.symAddr stdSort4Pod16LexSym + 0#64 = pl.symAddr sort4Sym
              rw [BitVec.add_zero]
              simp [pl', pullPlacement0, symMap, pod16LexSymMap_sort4]
            change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdSort4Pod16LexSym true) 0)
              (V4CallSpec.toCallSpec sig spec)
            rw [hAddr]; exact hSpec)
    have hEntryEq : pl'.atomAddr stdInsSortIncPod16LexCanonAtom.id = ext.symAddr 3 := by
      change pl.atomAddr (idMap stdInsSortIncPod16LexCanonAtom.id) = pl.atomAddr real.id
      rw [← hCanonId]
    have hCcEq : stdInsSortIncPod16Lex_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : stdInsSortIncPod16Lex_hints.frameSize + 304 = stackOf 3 := by decide
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  have hMain := fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := 368)
    (fn := stdInsSortIncPod16Lex_l2)
    (spec := stdInsSortIncPod16LexSpec reader xs)
    hExt hLookup0 rfl (by simp [stackOf]) hLower
    (wpProgCall_stdInsSortIncPod16Lex xs)
  have hSym3 : ext.symAddr 3 = pl.atomAddr real.id := rfl
  rwa [hSym3] at hMain

/-- Placement-generic `AbiCallOk` for `std::__1::__insertion_sort_incomplete` on 16-byte slices
    with an inlined unsigned lexicographical comparator over `SliceBytesReader`, parameterized
    by callee symbol names `sort3Sym`, `sort4Sym`, and `sort5Sym`. -/
theorem libcxx_std_ins_sort_inc_pod16_lex_abi_ok_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (hMatch : isStdInsSortIncPod16LexAtomSym real sort3Sym sort4Sym sort5Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeak4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hSort3 : ∀ a0 a1 a2 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdInsSortIncPod16LexSpec reader xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt_sym reader xs sort3Sym sort4Sym sort5Sym
      hMatch hCode hVen hWeak3 hWeak4 hWeak5 hSort3 hSort4 hSort5)

/-- Placement-generic `FnSpecAt` for `std::__1::__insertion_sort_incomplete` on 16-byte slices
    with an inlined unsigned lexicographical comparator over `SliceBytesReader`
    (`isStdInsSortIncPod16LexAtom real = true`). -/
theorem libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdInsSortIncPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak3 : pl.isUndefWeakTarget (.sym stdSort3Pod16LexSym true) = false)
    (hWeak4 : pl.isUndefWeakTarget (.sym stdSort4Pod16LexSym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym stdSort5Pod16LexSym true) = false)
    (hSort3 : ∀ a0 a1 a2 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort3Pod16LexSym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16LexSym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16LexSym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (stdInsSortIncPod16LexSpec reader xs) :=
  libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt_sym reader xs
    stdSort3Pod16LexSym stdSort4Pod16LexSym stdSort5Pod16LexSym
    hMatch hCode hVen hWeak3 hWeak4 hWeak5 hSort3 hSort4 hSort5

/-- Placement-generic `AbiCallOk` for `std::__1::__insertion_sort_incomplete` on 16-byte slices
    with an inlined unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_ins_sort_inc_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdInsSortIncPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak3 : pl.isUndefWeakTarget (.sym stdSort3Pod16LexSym true) = false)
    (hWeak4 : pl.isUndefWeakTarget (.sym stdSort4Pod16LexSym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym stdSort5Pod16LexSym true) = false)
    (hSort3 : ∀ a0 a1 a2 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort3Pod16LexSym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16LexSym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16LexSym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdInsSortIncPod16LexSpec reader xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_ins_sort_inc_pod16_lex_fnSpecAt reader xs
      hMatch hCode hVen hWeak3 hWeak4 hWeak5 hSort3 hSort4 hSort5)

end

end VerifiedLibraries.Libcxx.Sort
