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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdSiftDownPod16LexDecomp

/-!
# ProofLib V5 Verification of `std::__1::__sift_down` (16-Byte Lexicographical Slice Family)

Proves functional correctness (`FnSpecAt` and `AbiCallOk`) of LLVM 22 `libc++`'s
`std::__1::__sift_down<..., false, __less<void, void>&, Slice16*>` (`139` insns, `0` relocs,
`frameSize = 0` pure leaf) on ProofLib V5 Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSiftDownPod16LexDecomp

/-! ## 1. Pure Heap & Bitvector Helpers -/

/-- Variant of `siftDownHoleInv_step` requiring only `lt xs[child] v = false` (matching
    `libc++` `__sift_down`, which terminates on `comp(child, v)` and continues on `¬comp(child, v)`). -/
private theorem siftDownHoleInv_step_le {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {start n hole child : Nat} {v : α}
    (hinv : SiftDownHoleInv lt orig xs start n hole v)
    (hcn : child < n)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < n →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      lt (xs[child]'(by have := hinv.2.2.2.1; omega)) xs[sib] = false)
    (hle : lt (xs[child]'(by have := hinv.2.2.2.1; omega)) v = false) :
    SiftDownHoleInv lt orig
      (xs.set hole (xs[child]'(by have := hinv.2.2.2.1; omega))) start n child v := by
  rcases hinv with ⟨hlen, hsh, hhn, hnx, hperm, hedges, hpar⟩
  have hhole_lt : hole < xs.length := by omega
  have hchild_lt : child < xs.length := by omega
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], by omega, hcn, by simp [hnx], ?_, ?_, ?_⟩
  · have hset : (xs.set hole xs[child]).set child v = listSwap (xs.set hole v) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 hk2
      have hk : k < xs.length := by simpa using hk1
      by_cases hkh : k = hole
      · subst k
        rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hchild_lt])]
        simp [List.getElem_set_ne (Ne.symm hne_hc), List.getElem_set_ne hne_hc]
      · by_cases hkc : k = child
        · subst k
          rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hchild_lt])]
          simp
        · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hchild_lt])
            (by simp [hk]) hkh hkc]
          simp [List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkc)]
    rw [hset]
    exact (listSwap_perm _ _ _).trans hperm
  · intro p c hp hc hsp hc_n hpc hcc hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hc_n hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact (hpar p hp' hsp hpc_ch).2 child hchild_lt hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hsp hc_n hph hch' hpc_ch
  · intro p hp hsp hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hpeq : p = hole := by omega
    subst p
    simp only [List.getElem_set_self]
    refine ⟨hle, ?_⟩
    intro c hc hc_n hcc_ch
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' (by omega) hc_n (by omega) (by omega) hcc_ch

private theorem valid_set_getElem {α : Type} {P : α → Prop} {xs : List α}
    (hvalid : ∀ x ∈ xs, P x) (hole child : Nat) (hc : child < xs.length) :
    ∀ x ∈ xs.set hole (xs[child]'hc), P x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < xs.length := by simpa using hk
  by_cases hkh : k = hole
  · subst k; simp only [List.getElem_set_self]; exact hvalid _ (List.getElem_mem hc)
  · simp only [List.getElem_set_ne (Ne.symm hkh)]; exact hvalid _ (List.getElem_mem hk')

private theorem dom_of_lt_best {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {n hole best : Nat} {v : α}
    (hb : best < xs.length)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < n →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) → lt (xs[best]'hb) xs[sib] = false)
    (hlt : lt (xs[best]'hb) v = true) :
    ∀ c (hc : c < xs.length), c < n → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      lt v xs[c] = false := by
  intro c hc hcn hch
  cases hvc : lt v xs[c] with
  | false => rfl
  | true =>
    have hbc := hord.trans _ _ _ hlt hvc
    have hno := hmax c hc hcn hch
    rw [hbc] at hno
    exact absurd hno (by decide)

private theorem bestChild_max {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} {n hole : Nat} (hL : 2 * hole + 1 < n) (hn : n ≤ xs.length)
    (best : Nat) (hb : best < xs.length)
    (hbest : (n ≤ 2 * hole + 2 ∧ best = 2 * hole + 1) ∨
      (∃ hR : 2 * hole + 2 < n,
        best = if lt (xs[2 * hole + 1]'(by omega)) (xs[2 * hole + 2]'(by omega))
               then 2 * hole + 2 else 2 * hole + 1)) :
    best < n ∧ (best = 2 * hole + 1 ∨ best = 2 * hole + 2) ∧
      (∀ sib (hsib : sib < xs.length), sib < n →
        (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) → lt (xs[best]'hb) xs[sib] = false) := by
  rcases hbest with ⟨hnoR, hbeq⟩ | ⟨hR, hbeq⟩
  · subst hbeq
    refine ⟨hL, Or.inl rfl, fun sib hsib hsibn hch => ?_⟩
    rcases hch with rfl | rfl
    · exact hord.irrefl _
    · omega
  · cases hcmp : lt (xs[2 * hole + 1]'(by omega)) (xs[2 * hole + 2]'(by omega)) with
    | true =>
      simp only [hcmp, ↓reduceIte] at hbeq; subst hbeq
      refine ⟨hR, Or.inr rfl, fun sib hsib hsibn hch => ?_⟩
      rcases hch with rfl | rfl
      · exact hord.asymm _ _ hcmp
      · exact hord.irrefl _
    | false =>
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hbeq; subst hbeq
      refine ⟨hL, Or.inl rfl, fun sib hsib hsibn hch => ?_⟩
      rcases hch with rfl | rfl
      · exact hord.irrefl _
      · exact hcmp

private theorem bv64_ofNat_shl1 (i : Nat) :
    BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem bv64_insertBits_1_63 {i : Nat} (hi : i < 2 ^ 63) :
    bvInsertBits 1 63 1#64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (2 * i + 1) := by
  have hlow : BitVec.ofNat 64 i &&& BitVec.ofNat 64 (2 ^ 63 - 1) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ 63 - 1 < 2 ^ 64 by decide)]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]
  have hdst : (1#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (2 ^ 63 - 1) <<< 1) = 1#64 := by decide
  dsimp only [bvInsertBits]
  rw [hlow, hdst, bv64_ofNat_shl1]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases k with
  | zero => simp [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  | succ k' =>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_succ,
      show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]

private theorem bv64_ofNat_slt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left_iff]; intro h; omega
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left_iff]; intro h; omega
  simp only [BitVec.slt, h1, h2, Int.ofNat_lt]

private theorem bv64_ofNat_sle {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.sle (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left_iff]; intro h; omega
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left_iff]; intro h; omega
  simp only [BitVec.sle, h1, h2, Int.ofNat_le]

private theorem bv64_ofNat_lshr1 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> 1 = BitVec.ofNat 64 (a / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show a / 2 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

private theorem bv64_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

private theorem bv8_zext32_ult (a b : BitVec 8) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)]

private theorem bv8_zext64_trunc32 (a : BitVec 8) :
    (a.zeroExtend 64).truncate 32 = a.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega)]

private theorem bv64_ofNat_eq_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == 0#64) = decide (a = 0) := by
  by_cases h : a = 0
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt ha] at this
    exact h this

private theorem bv64_eq_zero_iff (x : BitVec 64) :
    (x == 0#64) = decide (x.toNat = 0) := by
  have h := bv64_ofNat_eq_zero x.isLt
  rwa [BitVec.ofNat_toNat] at h

private theorem bv64_sub1_eq_ofNat {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  bv64_ofNat_sub (by omega) hn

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

/-! ## 2. `MidProg` Shorthand & Exit Blocks (`B22`, `B21`) -/

private abbrev siftArch (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) :
    V4Arch SepProp :=
  progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev wpSiftBlk (P : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (siftArch P ext onExit) .erased ext { tlsBase := 0#64 }
    stdSiftDownPod16Lex_l2 ab post post (fun o _ => onExit o) blkId args

private theorem wpSift_B22 {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {R : SepProp}
    (hPost : R ⊢ post []) :
    R ⊢ wpSiftBlk P ext onExit ab post 22 [] := by
  prog_enter
  prog_steps_block
  exact hPost

private theorem wpSift_B21 {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64} {orig xs : List Pod16}
    {startIdx hole : Nat} {v : Pod16}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hInv : SiftDownHoleInv reader.lexLt orig xs startIdx orig.length hole v)
    (hDom : ∀ c (hc : c < xs.length), c < orig.length →
      (c = 2 * hole + 1 ∨ c = 2 * hole + 2) → reader.lexLt v xs[c] = false)
    (hPost : ∀ xs' : List Pod16, xs'.Perm orig → IsMaxHeapFrom reader.lexLt xs' startIdx xs'.length →
      (ptsTo first .full (pod16ListBytes xs') ∗ reader.mem) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
      wpSiftBlk P ext onExit ab post 21
        [.int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)), .int .w64 v.1] := by
  have hLen : xs.length = orig.length := hInv.1
  have hHole : hole < xs.length := by have := hInv.2.2.1; omega
  prog_enter
  refine wpOps_store_pod16_lo (A := siftArch P ext onExit) (i := hole) (lo' := v.1)
    rfl hHole hBound ?_ ?_ ?_
  · rfl
  · rfl
  prog_pure_n 2
  refine wpOps_store_pod16_hi (A := siftArch P ext onExit) (i := hole) (hi' := v.2)
    rfl (by simpa using hHole) (by simpa using hBound) ?_ ?_ ?_
  · rfl
  · rfl
  prog_steps_block
  have hSetEq : (xs.set hole (v.1, (xs[hole]'hHole).2)).set hole
      (((xs.set hole (v.1, (xs[hole]'hHole).2))[hole]'(by simpa using hHole)).1, v.2) =
      xs.set hole v := by
    cases v; simp [List.set_set]
  rw [hSetEq]
  have hFin := siftDownHoleInv_finish hInv hDom
  refine hPost (xs.set hole v) hFin.1 ?_
  simpa [List.length_set, hLen] using hFin.2

/-! ## 3. Byte-Comparison Subroutines (`B3..B11`, `B12..B19`, `B24..B26/B37..B42`, `B27..B28/B31..B36`) -/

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

private theorem bv64_sub1_ofNat_pred {n i : Nat} (hi : ¬ n - 1 - i = 0) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (n - 1 - i) - 1#64 = BitVec.ofNat 64 (n - 1 - (i + 1)) := by
  have h1 := bv64_ofNat_sub (a := n - 1 - i) (b := 1) (by omega) (by omega)
  simpa [show n - 1 - i - 1 = n - 1 - (i + 1) by omega] using h1

private theorem bv64_sub1_init {x : BitVec 64} (hx : x.toNat ≠ 0) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1 - 0) := by
  have h := bv64_ofNat_sub (a := x.toNat) (b := 1) (by omega) x.isLt
  simpa [BitVec.ofNat_toNat] using h

private theorem bv64_bne_zero_ofNat {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a != 0#64) = decide (a ≠ 0) := by
  simp only [bne, bv64_ofNat_eq_zero ha]
  by_cases h : a = 0 <;> simp [h]

/-- Peeled sibling comparison `B3..B11 → B12`: compares `xs[left]` against `xs[right]`
    and jumps to `B12` with `best = if reader.lexLt xs[left] xs[right] then right else left`. -/
private theorem wpSift_B3_cmpSib
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64} {xs : List Pod16}
    {startIdx half left right : Nat}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hL : left < xs.length) (hR : right < xs.length)
    (hValL : reader.valid (xs[left]'hL)) (hValR : reader.valid (xs[right]'hR))
    (hCont : ∀ best : Nat,
      best = (if reader.lexLt (xs[left]'hL) (xs[right]'hR) then right else left) →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 12
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 (BitVec.ofNat 64 half),
            .int .w64 (BitVec.ofNat 64 best) ]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
      wpSiftBlk P ext onExit ab post 3
        [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 (BitVec.ofNat 64 half),
          .int .w64 (BitVec.ofNat 64 left), .int .w64 (BitVec.ofNat 64 right) ] := by
  let a := xs[left]'hL
  let b := xs[right]'hR
  have hB11 : reader.lexLt a b = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 11
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 (BitVec.ofNat 64 half),
            .int .w64 (BitVec.ofNat 64 right) ] := by
    intro hlt
    prog_enter; prog_steps_block
    exact hCont right (by simp [a, b, hlt])
  have hB10 : ∀ (flag : Bool), reader.lexLt a b = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 10
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 (BitVec.ofNat 64 half),
            .int .w64 (BitVec.ofNat 64 left), .int .w64 (BitVec.ofNat 64 right),
            .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64) ] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact hCont left (by simp [a, b, hEq])
    | true =>
      have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hB11 hEq
  -- Byte loop at B6: compares `a` and `b` from offset `i` with `remL = a.2.toNat - 1 - i`.
  let Inv6 : Nat → List Val → SepProp := fun remL args =>
    ∃ₛ (i : Nat),
      ⌜i < a.2.toNat ∧ i < b.2.toNat ∧ remL = a.2.toNat - 1 - i ∧
        reader.lexLt a b = bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) ∧
        args = [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 (BitVec.ofNat 64 half),
          .int .w64 (BitVec.ofNat 64 left), .int .w64 (BitVec.ofNat 64 right),
          .int .w64 (a.1 + BitVec.ofNat 64 i), .int .w64 (b.1 + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 (a.2.toNat - 1 - i)),
          .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - i)) ]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs))
  have hLoop6 := wpBlockTerm_loop_gen (A := siftArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdSiftDownPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    6 Inv6 (fun remL args ih => by
    refine sepExists_elim fun i => pure_sepConj_elim_left fun ⟨hiA, hiB, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenA : (reader.bytesOf a).length = a.2.toNat := reader.len_eq a hValL
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValR
    have hiA' : i < (reader.bytesOf a).length := by omega
    have hiB' : i < (reader.bytesOf b).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := a) (i := i) rfl hValL hiA ?_ ?_
    · rfl
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := b) (i := i) rfl hValR hiB ?_ ?_
    · rfl
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a)[i]'hiA' < (reader.bytesOf b)[i]'hiB'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a b = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiA' hiB' hlt
      exact Entails.trans (by sep_perm) (hB11 hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf b)[i]'hiB' < (reader.bytesOf a)[i]'hiA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a b = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiA' hiB' hlt hgt
        exact Entails.trans (by sep_perm) (hCont left (by simp [a, b, hRes]))
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a b =
            bytesLt ((reader.bytesOf a).drop (i + 1)) ((reader.bytesOf b).drop (i + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiA' hiB' hlt hgt
        prog_enter; prog_steps_block
        have hEqA : (BitVec.ofNat 64 (a.2.toNat - 1 - i) == 0#64) =
            decide (a.2.toNat - 1 - i = 0) :=
          bv64_ofNat_eq_zero (by have := a.2.isLt; omega)
        have hEqB : (BitVec.ofNat 64 (b.2.toNat - 1 - i) == 0#64) =
            decide (b.2.toNat - 1 - i = 0) :=
          bv64_ofNat_eq_zero (by have := b.2.isLt; omega)
        rw [hEqA, hEqB]
        by_cases hAend : a.2.toNat - 1 - i = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a b = decide (i + 1 < b.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
          by_cases hBend : b.2.toNat - 1 - i = 0
          · have hF : reader.lexLt a b = false := by rw [hRes]; exact decide_eq_false (by omega)
            simp only [hBend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB10 false hF)
          · have hT : reader.lexLt a b = true := by rw [hRes]; exact decide_eq_true (by omega)
            simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hB10 true hT)
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          have hNeB : (BitVec.ofNat 64 (b.2.toNat - 1 - i) != 0#64) =
              decide (b.2.toNat - 1 - i ≠ 0) := by
            simp only [bne, hEqB]; by_cases h : b.2.toNat - 1 - i = 0 <;> simp [h]
          rw [hNeB]
          by_cases hBend : b.2.toNat - 1 - i = 0
          · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - i ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
            have hF : reader.lexLt a b = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB10 false hF)
          · rw [decide_eq_true (by omega : b.2.toNat - 1 - i ≠ 0)]
            simp only [↓reduceIte]
            have hSubA : BitVec.ofNat 64 (a.2.toNat - 1 - i) - 1#64 =
                BitVec.ofNat 64 (a.2.toNat - 1 - (i + 1)) := by
              have h1 := bv64_ofNat_sub (a := a.2.toNat - 1 - i) (b := 1) (by omega)
                (by have := a.2.isLt; omega)
              simpa [show a.2.toNat - 1 - i - 1 = a.2.toNat - 1 - (i + 1) by omega] using h1
            have hSubB : BitVec.ofNat 64 (b.2.toNat - 1 - i) - 1#64 =
                BitVec.ofNat 64 (b.2.toNat - 1 - (i + 1)) := by
              have h1 := bv64_ofNat_sub (a := b.2.toNat - 1 - i) (b := 1) (by omega)
                (by have := b.2.isLt; omega)
              simpa [show b.2.toNat - 1 - i - 1 = b.2.toNat - 1 - (i + 1) by omega] using h1
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ, hSubA, hSubB]
            refine Entails.trans ?_ (ih (a.2.toNat - 1 - (i + 1)) _ (by omega))
            dsimp only [Inv6]
            refine Entails.trans ?_ (sepExists_intro _ (i + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B3 → B4 → B5 → B6
  prog_enter
  prog_pure_n 8
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := right) rfl hR hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := left) rfl hL hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_steps_block
  rw [bv64_eq_zero_iff a.2, bv64_eq_zero_iff b.2]
  by_cases ha0 : a.2.toNat = 0
  · simp only [ha0, decide_true, ite_true]
    have hRes := bytesLt_of_zero_left reader hValL hValR ha0
    by_cases hb0 : b.2.toNat = 0
    · simp only [hb0, decide_true, ite_true]
      exact hB10 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
    · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
      exact hB10 true (by rw [hRes]; exact decide_eq_true hb0)
  · simp only [ha0, decide_false, Bool.false_eq_true, ite_false]
    prog_enter; prog_steps_block
    rw [bv64_eq_zero_iff b.2]
    by_cases hb0 : b.2.toNat = 0
    · simp only [hb0, decide_true, ite_true]
      exact hB10 false (bytesLt_of_zero_right reader hValR hb0)
    · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
      prog_enter
      refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := left) rfl hL hBound ?_ ?_
      · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
      refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := right) rfl hR hBound ?_ ?_
      · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
      prog_steps_block
      have hSubA : a.2 - 1#64 = BitVec.ofNat 64 (a.2.toNat - 1 - 0) := by
        have h := bv64_ofNat_sub (a := a.2.toNat) (b := 1) (by omega) a.2.isLt
        simpa [BitVec.ofNat_toNat] using h
      have hSubB : b.2 - 1#64 = BitVec.ofNat 64 (b.2.toNat - 1 - 0) := by
        have h := bv64_ofNat_sub (a := b.2.toNat) (b := 1) (by omega) b.2.isLt
        simpa [BitVec.ofNat_toNat] using h
      rw [hSubA, hSubB]
      refine Entails.trans ?_ (hLoop6 (a.2.toNat - 1 - 0) _)
      dsimp only [Inv6]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [a, b]

/-- Peeled parent comparison `B12..B19 → B22 / B20`: compares `xs[best]` against `v = xs[startIdx]`.
    If `reader.lexLt xs[best] v = true`, returns via `B22`; otherwise enters `B20`. -/
private theorem wpSift_B12_cmpParent
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64} {xs : List Pod16}
    {startIdx half best : Nat}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hS : startIdx < xs.length) (hB : best < xs.length)
    (hValS : reader.valid (xs[startIdx]'hS)) (hValB : reader.valid (xs[best]'hB))
    (hTrue : reader.lexLt (xs[best]'hB) (xs[startIdx]'hS) = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢ post [])
    (hFalse : reader.lexLt (xs[best]'hB) (xs[startIdx]'hS) = false →
      let v := xs[startIdx]'hS
      let w13 : BitVec 64 := (if decide (v.2.toNat = 0) then (0#32 : BitVec 32) else 1#32).zeroExtend 64
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 20
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 best),
            .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * best)),
            .int .w64 v.1, .int .w64 w13,
            .int .w64 (first + BitVec.ofNat 64 (16 * startIdx)) ]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
      wpSiftBlk P ext onExit ab post 12
        [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 (BitVec.ofNat 64 half),
          .int .w64 (BitVec.ofNat 64 best) ] := by
  let a := xs[best]'hB
  let v := xs[startIdx]'hS
  let w13 : BitVec 64 := (if decide (v.2.toNat = 0) then (0#32 : BitVec 32) else 1#32).zeroExtend 64
  have hB19 : ∀ (flag : Bool), reader.lexLt a v = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 19
          [ .int .w64 first,
            .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
            .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 half),
            .int .w64 (BitVec.ofNat 64 best), .int .w64 v.2,
            .int .w64 (first + BitVec.ofNat 64 (16 * best)), .int .w64 v.1,
            .int .w64 w13, .int .w64 (first + BitVec.ofNat 64 (16 * startIdx)) ] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | true =>
      have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = true := by decide
      simp only [↓reduceIte, hc]
      exact wpSift_B22 (hTrue hEq)
    | false =>
      have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = false := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, hc]
      exact hFalse hEq
  -- Byte loop at B15: compares `a` against `v` from offset `i`.
  let Inv15 : Nat → List Val → SepProp := fun remA args =>
    ∃ₛ (i : Nat),
      ⌜i < a.2.toNat ∧ i < v.2.toNat ∧ remA = a.2.toNat - 1 - i ∧
        reader.lexLt a v = bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf v).drop i) ∧
        args = [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 best),
          .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * best)),
          .int .w64 v.1, .int .w64 w13,
          .int .w64 (first + BitVec.ofNat 64 (16 * startIdx)),
          .int .w64 (BitVec.ofNat 64 (a.2.toNat - 1 - i)),
          .int .w64 (a.1 + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - i)),
          .int .w64 (v.1 + BitVec.ofNat 64 i) ]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs))
  have hLoop15 := wpBlockTerm_loop_gen (A := siftArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdSiftDownPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    15 Inv15 (fun remA args ih => by
    refine sepExists_elim fun i => pure_sepConj_elim_left fun ⟨hiA, hiV, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenA : (reader.bytesOf a).length = a.2.toNat := reader.len_eq a hValB
    have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hValS
    have hiA' : i < (reader.bytesOf a).length := by omega
    have hiV' : i < (reader.bytesOf v).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := a) (i := i) rfl hValB hiA ?_ ?_
    · rfl
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := v) (i := i) rfl hValS hiV ?_ ?_
    · rfl
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a)[i]'hiA' < (reader.bytesOf v)[i]'hiV'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a v = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiA' hiV' hlt
      exact Entails.trans (by sep_perm) (wpSift_B22 (hTrue hRes))
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf v)[i]'hiV' < (reader.bytesOf a)[i]'hiA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a v = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiA' hiV' hlt hgt
        exact Entails.trans (by sep_perm) (hFalse hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a v =
            bytesLt ((reader.bytesOf a).drop (i + 1)) ((reader.bytesOf v).drop (i + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiA' hiV' hlt hgt
        prog_enter; prog_steps_block
        rw [bv64_ofNat_eq_zero (by have := a.2.isLt; omega),
          bv64_ofNat_eq_zero (by have := v.2.isLt; omega)]
        by_cases hAend : a.2.toNat - 1 - i = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a v = decide (i + 1 < v.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenV]
          by_cases hVend : v.2.toNat - 1 - i = 0
          · simp only [hVend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm)
              (hB19 false (by rw [hRes]; exact decide_eq_false (by omega)))
          · simp only [hVend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm)
              (hB19 true (by rw [hRes]; exact decide_eq_true (by omega)))
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := v.2.isLt; omega)]
          by_cases hVend : v.2.toNat - 1 - i = 0
          · rw [decide_eq_false (by omega : ¬(v.2.toNat - 1 - i ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hVend, decide_true]
            have hF : reader.lexLt a v = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hB19 false hF)
          · rw [decide_eq_true (by omega : v.2.toNat - 1 - i ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hAend a.2.isLt, bv64_sub1_ofNat_pred hVend v.2.isLt]
            refine Entails.trans ?_ (ih (a.2.toNat - 1 - (i + 1)) _ (by omega))
            dsimp only [Inv15]
            refine Entails.trans ?_ (sepExists_intro _ (i + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B12 → B13 → B14 → B15
  prog_enter
  prog_pure_n 6
  refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := startIdx) rfl hS hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := startIdx) rfl hS hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := best) rfl hB hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_steps_block
  simp only [bv64_shl4_eq_16_mul]
  rw [bv64_eq_zero_iff a.2, bv64_eq_zero_iff v.2]
  by_cases ha0 : a.2.toNat = 0
  · simp only [ha0, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hValB hValS ha0
    by_cases hv0 : v.2.toNat = 0
    · simp only [hv0, decide_true, ↓reduceIte]
      have h19 := hB19 false (by rw [hRes]; exact decide_eq_false (fun h => h hv0))
      simpa [w13, hv0] using h19
    · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h19 := hB19 true (by rw [hRes]; exact decide_eq_true hv0)
      simpa [w13, hv0] using h19
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [bv64_eq_zero_iff v.2]
    by_cases hv0 : v.2.toNat = 0
    · simp only [hv0, decide_true, ↓reduceIte]
      have h19 := hB19 false (bytesLt_of_zero_right reader hValS hv0)
      simpa [w13, hv0] using h19
    · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := best) rfl hB hBound ?_ ?_
      · rfl
      prog_steps_block
      rw [bv64_sub1_init ha0, bv64_sub1_init hv0]
      refine Entails.trans ?_ (hLoop15 (a.2.toNat - 1 - 0) _)
      dsimp only [Inv15]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [a, v, w13, hv0]

/-- Loop sibling comparison `B24 → B37..B42/B25/B26 → B27`: compares `xs[left]` against `xs[right]`
    and jumps to `B27` with `best = if reader.lexLt xs[left] xs[right] then right else left`. -/
private theorem wpSift_B24_cmpSib
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64} {xs : List Pod16}
    {half hole left right : Nat} {v : Pod16} {w13 : BitVec 64}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hL : left < xs.length) (hR : right < xs.length)
    (hValL : reader.valid (xs[left]'hL)) (hValR : reader.valid (xs[right]'hR))
    (hCont : ∀ best : Nat,
      best = (if reader.lexLt (xs[left]'hL) (xs[right]'hR) then right else left) →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 27
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
            .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
            .int .w64 v.1, .int .w64 w13, .int .w64 (BitVec.ofNat 64 best) ]) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
      wpSiftBlk P ext onExit ab post 24
        [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
          .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
          .int .w64 v.1, .int .w64 w13,
          .int .w64 (BitVec.ofNat 64 left), .int .w64 (BitVec.ofNat 64 right) ] := by
  let a := xs[left]'hL
  let b := xs[right]'hR
  have hB26 : reader.lexLt a b = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 26
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
            .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
            .int .w64 v.1, .int .w64 w13, .int .w64 (BitVec.ofNat 64 right) ] := by
    intro hlt
    prog_enter; prog_steps_block
    exact hCont right (by simp [a, b, hlt])
  have hB25 : ∀ (flag : Bool), reader.lexLt a b = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 25
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
            .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
            .int .w64 v.1, .int .w64 w13,
            .int .w64 (BitVec.ofNat 64 left), .int .w64 (BitVec.ofNat 64 right) ] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact hCont left (by simp [a, b, hEq])
    | true =>
      have hc : ((1#32 : BitVec 32) == 0#32) = false := by decide
      simp only [↓reduceIte, hc, Bool.false_eq_true]
      exact hB26 hEq
  -- Byte loop at B38: compares `a` against `b` from offset `i`.
  let Inv38 : Nat → List Val → SepProp := fun remL args =>
    ∃ₛ (i : Nat),
      ⌜i < a.2.toNat ∧ i < b.2.toNat ∧ remL = a.2.toNat - 1 - i ∧
        reader.lexLt a b = bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) ∧
        args = [ .int .w64 first,
          .int .w64 (BitVec.ofNat 64 (b.2.toNat - 1 - i)),
          .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
          .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
          .int .w64 v.1, .int .w64 w13,
          .int .w64 (BitVec.ofNat 64 left), .int .w64 (a.1 + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 right), .int .w64 (b.1 + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 (a.2.toNat - 1 - i)) ]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs))
  have hLoop38 := wpBlockTerm_loop_gen (A := siftArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdSiftDownPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    38 Inv38 (fun remL args ih => by
    refine sepExists_elim fun i => pure_sepConj_elim_left fun ⟨hiA, hiB, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenA : (reader.bytesOf a).length = a.2.toNat := reader.len_eq a hValL
    have hLenB : (reader.bytesOf b).length = b.2.toNat := reader.len_eq b hValR
    have hiA' : i < (reader.bytesOf a).length := by omega
    have hiB' : i < (reader.bytesOf b).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := a) (i := i) rfl hValL hiA ?_ ?_
    · rfl
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := b) (i := i) rfl hValR hiB ?_ ?_
    · rfl
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a)[i]'hiA' < (reader.bytesOf b)[i]'hiB'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a b = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiA' hiB' hlt
      exact Entails.trans (by sep_perm) (hB26 hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf b)[i]'hiB' < (reader.bytesOf a)[i]'hiA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a b = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiA' hiB' hlt hgt
        exact Entails.trans (by sep_perm) (hCont left (by simp [a, b, hRes]))
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a b =
            bytesLt ((reader.bytesOf a).drop (i + 1)) ((reader.bytesOf b).drop (i + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiA' hiB' hlt hgt
        prog_enter; prog_steps_block
        rw [bv64_ofNat_eq_zero (by have := a.2.isLt; omega),
          bv64_ofNat_eq_zero (by have := b.2.isLt; omega)]
        by_cases hAend : a.2.toNat - 1 - i = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a b = decide (i + 1 < b.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenB]
          by_cases hBend : b.2.toNat - 1 - i = 0
          · simp only [hBend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm)
              (hB25 false (by rw [hRes]; exact decide_eq_false (by omega)))
          · simp only [hBend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm)
              (hB25 true (by rw [hRes]; exact decide_eq_true (by omega)))
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := b.2.isLt; omega)]
          by_cases hBend : b.2.toNat - 1 - i = 0
          · rw [decide_eq_false (by omega : ¬(b.2.toNat - 1 - i ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hBend, decide_true]
            prog_enter; prog_steps_block
            have hF : reader.lexLt a b = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hCont left (by simp [a, b, hF]))
          · rw [decide_eq_true (by omega : b.2.toNat - 1 - i ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hAend a.2.isLt, bv64_sub1_ofNat_pred hBend b.2.isLt]
            refine Entails.trans ?_ (ih (a.2.toNat - 1 - (i + 1)) _ (by omega))
            dsimp only [Inv38]
            refine Entails.trans ?_ (sepExists_intro _ (i + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B24 → B25 / (B37 → B38)
  prog_enter
  prog_pure_n 8
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := right) rfl hR hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_pure_n 2
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := left) rfl hL hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_steps_block
  simp only [bv64_shl4_eq_16_mul]
  rw [bv64_eq_zero_iff b.2,
    show (a.2 != 0#64) = decide (a.2.toNat ≠ 0) by
      simp only [bne, bv64_eq_zero_iff]; by_cases h : a.2.toNat = 0 <;> simp [h]]
  by_cases ha0 : a.2.toNat = 0
  · simp only [ha0]
    have hRes := bytesLt_of_zero_left reader hValL hValR ha0
    by_cases hb0 : b.2.toNat = 0
    · simp only [hb0, decide_true, ↓reduceIte]
      exact hB25 false (by rw [hRes]; exact decide_eq_false (fun h => h hb0))
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hB25 true (by rw [hRes]; exact decide_eq_true hb0)
  · rw [decide_eq_true (by omega : a.2.toNat ≠ 0)]
    simp only [↓reduceIte]
    by_cases hb0 : b.2.toNat = 0
    · simp only [hb0, decide_true, ↓reduceIte]
      exact hB25 false (bytesLt_of_zero_right reader hValR hb0)
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := left) rfl hL hBound ?_ ?_
      · rfl
      refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := right) rfl hR hBound ?_ ?_
      · rfl
      prog_steps_block
      rw [bv64_sub1_init ha0, bv64_sub1_init hb0]
      refine Entails.trans ?_ (hLoop38 (a.2.toNat - 1 - 0) _)
      dsimp only [Inv38]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [a, b]

/-- Loop parent comparison `B27 → B31..B36/B28 → B21 / B29`: compares `xs[best]` against `v`.
    If `reader.lexLt xs[best] v = true`, jumps to `B21`; otherwise enters `B29`. -/
private theorem wpSift_B27_cmpParent
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64} {xs : List Pod16}
    {half hole best : Nat} {v : Pod16}
    (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hB : best < xs.length)
    (hValB : reader.valid (xs[best]'hB)) (hValV : reader.valid v)
    (hTrue : reader.lexLt (xs[best]'hB) v = true →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 21
          [ .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)), .int .w64 v.1 ])
    (hFalse : reader.lexLt (xs[best]'hB) v = false →
      let w13 : BitVec 64 := (if decide (v.2.toNat = 0) then (0#32 : BitVec 32) else 1#32).zeroExtend 64
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 29
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
            .int .w64 v.2, .int .w64 v.1, .int .w64 w13,
            .int .w64 (BitVec.ofNat 64 best),
            .int .w64 (first + BitVec.ofNat 64 (16 * best)) ]) :
    let w13 : BitVec 64 := (if decide (v.2.toNat = 0) then (0#32 : BitVec 32) else 1#32).zeroExtend 64
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
      wpSiftBlk P ext onExit ab post 27
        [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
          .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
          .int .w64 v.1, .int .w64 w13, .int .w64 (BitVec.ofNat 64 best) ] := by
  intro w13
  let a := xs[best]'hB
  have hB28 : ∀ (flag : Bool), reader.lexLt a v = flag →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 28
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 ((if flag then (1#32 : BitVec 32) else 0#32).zeroExtend 64),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
            .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
            .int .w64 v.1, .int .w64 w13, .int .w64 (BitVec.ofNat 64 best),
            .int .w64 (first + BitVec.ofNat 64 (16 * best)) ] := by
    intro flag hEq
    prog_enter; prog_steps_block
    cases flag with
    | true =>
      have hc : (((1#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = true := by decide
      simp only [↓reduceIte, hc]
      exact hTrue hEq
    | false =>
      have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = false := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, hc]
      exact hFalse hEq
  -- Byte loop at B32: compares `a` against `v` from offset `i`.
  let Inv32 : Nat → List Val → SepProp := fun remA args =>
    ∃ₛ (i : Nat),
      ⌜i < a.2.toNat ∧ i < v.2.toNat ∧ remA = a.2.toNat - 1 - i ∧
        reader.lexLt a v = bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf v).drop i) ∧
        args = [ .int .w64 first, .int .w64 (v.1 + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
          .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
          .int .w64 v.1, .int .w64 w13, .int .w64 (BitVec.ofNat 64 best),
          .int .w64 (a.1 + BitVec.ofNat 64 i),
          .int .w64 (first + BitVec.ofNat 64 (16 * best)),
          .int .w64 (BitVec.ofNat 64 (a.2.toNat - 1 - i)),
          .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - i)) ]⌝ ∗
      (reader.mem ∗ ptsTo first .full (pod16ListBytes xs))
  have hLoop32 := wpBlockTerm_loop_gen (A := siftArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdSiftDownPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    32 Inv32 (fun remA args ih => by
    refine sepExists_elim fun i => pure_sepConj_elim_left fun ⟨hiA, hiV, hRem, hDrop, hArgs⟩ => ?_
    subst hArgs
    have hLenA : (reader.bytesOf a).length = a.2.toNat := reader.len_eq a hValB
    have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hValV
    have hiA' : i < (reader.bytesOf a).length := by omega
    have hiV' : i < (reader.bytesOf v).length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := a) (i := i) rfl hValB hiA ?_ ?_
    · rfl
    prog_pure_n 3
    refine wpOps_load_reader_byte (A := siftArch P ext onExit) (s := v) (i := i) rfl hValV hiV ?_ ?_
    · rfl
    prog_steps_block
    rw [bv8_zext32_ult]
    by_cases hlt : (reader.bytesOf a)[i]'hiA' < (reader.bytesOf v)[i]'hiV'
    · simp only [hlt, decide_true, ↓reduceIte]
      have hRes : reader.lexLt a v = true := by
        rw [hDrop]; exact bytesLt_drop_true_of_lt hiA' hiV' hlt
      exact Entails.trans (by sep_perm) (hTrue hRes)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
      by_cases hgt : (reader.bytesOf v)[i]'hiV' < (reader.bytesOf a)[i]'hiA'
      · simp only [hgt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a v = false := by
          rw [hDrop]; exact bytesLt_drop_false_of_gt hiA' hiV' hlt hgt
        exact Entails.trans (by sep_perm) (hFalse hRes)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDropNext : reader.lexLt a v =
            bytesLt ((reader.bytesOf a).drop (i + 1)) ((reader.bytesOf v).drop (i + 1)) := by
          rw [hDrop]; exact bytesLt_drop_step_eq hiA' hiV' hlt hgt
        prog_enter; prog_steps_block
        rw [bv64_ofNat_eq_zero (by have := a.2.isLt; omega),
          bv64_ofNat_eq_zero (by have := v.2.isLt; omega)]
        by_cases hAend : a.2.toNat - 1 - i = 0
        · simp only [hAend, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a v = decide (i + 1 < v.2.toNat) := by
            rw [hDropNext, bytesLt_drop_eq_left_done _ _ _ (by omega), hLenV]
          by_cases hVend : v.2.toNat - 1 - i = 0
          · simp only [hVend, decide_true, ↓reduceIte]
            exact Entails.trans (by sep_perm)
              (hB28 false (by rw [hRes]; exact decide_eq_false (by omega)))
          · simp only [hVend, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm)
              (hB28 true (by rw [hRes]; exact decide_eq_true (by omega)))
        · simp only [hAend, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block
          rw [bv64_bne_zero_ofNat (by have := v.2.isLt; omega)]
          by_cases hVend : v.2.toNat - 1 - i = 0
          · rw [decide_eq_false (by omega : ¬(v.2.toNat - 1 - i ≠ 0))]
            simp only [Bool.false_eq_true, ↓reduceIte, hVend, decide_true]
            prog_enter; prog_steps_block
            have hc : (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) != 0#64) = false := by decide
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hF : reader.lexLt a v = false := by
              rw [hDropNext]; exact bytesLt_drop_eq_right_done _ _ _ (by omega)
            exact Entails.trans (by sep_perm) (hFalse hF)
          · rw [decide_eq_true (by omega : v.2.toNat - 1 - i ≠ 0)]
            simp only [↓reduceIte]
            rw [bv64_add_ofNat_succ, bv64_add_ofNat_succ,
              bv64_sub1_ofNat_pred hAend a.2.isLt, bv64_sub1_ofNat_pred hVend v.2.isLt]
            refine Entails.trans ?_ (ih (a.2.toNat - 1 - (i + 1)) _ (by omega))
            dsimp only [Inv32]
            refine Entails.trans ?_ (sepExists_intro _ (i + 1))
            exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hDropNext, rfl⟩ (Entails.refl _)
  )
  -- Entry B27 → B28 / (B31 → B32)
  prog_enter
  prog_pure_n 7
  refine wpOps_load_pod16_hi (A := siftArch P ext onExit) (i := best) rfl hB hBound ?_ ?_
  · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
  prog_steps_block
  simp only [bv64_shl4_eq_16_mul]
  rw [bv64_eq_zero_iff v.2,
    show (a.2 != 0#64) = decide (a.2.toNat ≠ 0) by
      simp only [bne, bv64_eq_zero_iff]; by_cases h : a.2.toNat = 0 <;> simp [h]]
  have hw13_rt : (w13.truncate 32).zeroExtend 64 = w13 := by
    dsimp only [w13]; cases decide (v.2.toNat = 0) <;> decide
  rw [hw13_rt]
  by_cases ha0 : a.2.toNat = 0
  · simp only [ha0]
    have hRes := bytesLt_of_zero_left reader hValB hValV ha0
    by_cases hv0 : v.2.toNat = 0
    · simp only [hv0, decide_true]
      have h28 := hB28 false (by rw [hRes]; exact decide_eq_false (fun h => h hv0))
      simpa [w13, hv0] using h28
    · simp only [hv0, decide_false]
      have h28 := hB28 true (by rw [hRes]; exact decide_eq_true hv0)
      simpa [w13, hv0] using h28
  · rw [decide_eq_true (by omega : a.2.toNat ≠ 0)]
    simp only [↓reduceIte]
    by_cases hv0 : v.2.toNat = 0
    · simp only [hv0, decide_true, ↓reduceIte]
      have h28 := hB28 false (bytesLt_of_zero_right reader hValV hv0)
      simpa [w13, hv0] using h28
    · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine wpOps_load_pod16_lo (A := siftArch P ext onExit) (i := best) rfl hB hBound ?_ ?_
      · rfl
      prog_steps_block
      rw [bv64_sub1_init ha0, bv64_sub1_init hv0]
      refine Entails.trans ?_ (hLoop32 (a.2.toNat - 1 - 0) _)
      dsimp only [Inv32]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine pure_sepConj_intro_left
        ⟨by omega, by omega, rfl, by simp [SliceBytesReader.lexLt], ?_⟩ (by sep_perm)
      simp [a]

/-! ## 4. Outer Heap Sift-Down Loop (`B23 → B24/B27 → B29 → B23/B30→B21`) -/

private theorem wpSift_B23_loop
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first : BitVec 64} {orig : List Pod16}
    {startIdx : Nat} {v : Pod16}
    (hBound48 : 16 * orig.length ≤ 2 ^ 48)
    (hLen2 : 2 ≤ orig.length)
    (hValV : reader.valid v)
    (hPost : ∀ xs' : List Pod16, xs'.Perm orig → IsMaxHeapFrom reader.lexLt xs' startIdx xs'.length →
      (ptsTo first .full (pod16ListBytes xs') ∗ reader.mem) ⊢ post []) :
    let half := (orig.length - 2) / 2
    let w13 : BitVec 64 := (if decide (v.2.toNat = 0) then (0#32 : BitVec 32) else 1#32).zeroExtend 64
    ∀ (xs : List Pod16) (hole : Nat),
      hole ≤ half →
      SiftDownHoleInv reader.lexLt orig xs startIdx orig.length hole v →
      (∀ x ∈ xs, reader.valid x) →
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
        wpSiftBlk P ext onExit ab post 23
          [ .int .w64 first, .int .w64 (BitVec.ofNat 64 orig.length),
            .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
            .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
            .int .w64 v.1, .int .w64 w13 ] := by
  intro half w13
  let Inv23 : Nat → List Val → SepProp := fun m args =>
    ∃ₛ (xs : List Pod16) (hole : Nat),
      ⌜m = orig.length - hole ∧ hole ≤ half ∧
        SiftDownHoleInv reader.lexLt orig xs startIdx orig.length hole v ∧
        (∀ x ∈ xs, reader.valid x) ∧
        args = [ .int .w64 first, .int .w64 (BitVec.ofNat 64 orig.length),
          .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
          .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
          .int .w64 v.1, .int .w64 w13 ]⌝ ∗
      (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
  have hLoop := wpBlockTerm_loop_gen (A := siftArch P ext onExit) (lm := .erased)
    (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := stdSiftDownPod16Lex_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    23 Inv23 (fun m args ih => by
    refine sepExists_elim fun xs => sepExists_elim fun hole =>
      pure_sepConj_elim_left fun ⟨hm, hHoleHalf, hInv, hValid, hArgs⟩ => ?_
    subst hArgs
    have hLen : xs.length = orig.length := hInv.1
    have hBound : 16 * xs.length ≤ 2 ^ 64 := by omega
    have hL : 2 * hole + 1 < orig.length := by omega
    have hLxs : 2 * hole + 1 < xs.length := by omega
    have hHoleXs : hole < xs.length := by have := hInv.2.2.1; omega
    -- Shared continuation at B27 once `best` is selected.
    have hB27 : ∀ (best : Nat) (hb : best < xs.length),
        best < orig.length →
        (best = 2 * hole + 1 ∨ best = 2 * hole + 2) →
        (∀ sib (hsib : sib < xs.length), sib < orig.length →
          (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
          reader.lexLt (xs[best]'hb) xs[sib] = false) →
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
          wpSiftBlk P ext onExit ab post 27
            [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
              .int .w64 (BitVec.ofNat 64 half), .int .w64 (BitVec.ofNat 64 hole),
              .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
              .int .w64 v.1, .int .w64 w13, .int .w64 (BitVec.ofNat 64 best) ] := by
      intro best hb hbn hch hmax
      refine wpSift_B27_cmpParent hBound hb (hValid _ (List.getElem_mem hb)) hValV ?_ ?_
      · intro hlt
        exact wpSift_B21 hBound hInv
          (dom_of_lt_best (strictWeakOrder_lexLt reader) hb hmax hlt) hPost
      · intro hle
        prog_enter
        refine wpOps_load_pod16_v128 (A := siftArch P ext onExit) (i := best) rfl hb hBound ?_ ?_
        · rfl
        prog_pure_n 5
        refine wpOps_store_pod16_v128 (A := siftArch P ext onExit) (i := hole)
          (v := xs[best]'hb) rfl hHoleXs hBound ?_ ?_ ?_
        · simp [envGet, Val.as64, bv64_shl4_eq_16_mul]
        · rfl
        prog_steps_block
        rw [bv64_ofNat_sle (by omega) (by omega)]
        have hInv' := siftDownHoleInv_step_le hInv hbn hch hmax hle
        have hValid' := valid_set_getElem hValid hole best hb
        by_cases hNext : best ≤ half
        · simp only [hNext, decide_true, ↓reduceIte]
          rw [hLen]
          refine Entails.trans ?_ (ih (orig.length - best) _ (by omega))
          dsimp only [Inv23]
          refine Entails.trans ?_ (sepExists_intro _ (xs.set hole (xs[best]'hb)))
          refine Entails.trans ?_ (sepExists_intro _ best)
          exact pure_sepConj_intro_left ⟨rfl, hNext, hInv', hValid', rfl⟩ (Entails.refl _)
        · simp only [hNext, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_term; prog_term
          exact wpSift_B21 (by simpa using hBound) hInv'
            (fun c _ hcn hch' => by omega) hPost
    -- Step B23: compute `left = 2*hole + 1`, `right = 2*hole + 2`, branch on `right ≥ len`.
    prog_enter; prog_steps_block
    have hAdd2 : BitVec.ofNat 64 hole <<< 1 + 2#64 = BitVec.ofNat 64 (2 * hole + 2) := by
      rw [bv64_ofNat_shl1]; bv_omega
    rw [bv64_insertBits_1_63 (by omega), hAdd2, bv64_ofNat_sle (by omega) (by omega), ← hLen]
    by_cases hR : 2 * hole + 2 < orig.length
    · simp only [show ¬ xs.length ≤ 2 * hole + 2 by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hRxs : 2 * hole + 2 < xs.length := by omega
      refine wpSift_B24_cmpSib hBound hLxs hRxs
        (hValid _ (List.getElem_mem hLxs)) (hValid _ (List.getElem_mem hRxs)) ?_
      intro best hBestEq
      have hb : best < xs.length := by
        rw [hBestEq]; split <;> omega
      have ⟨hbn, hch, hmax⟩ := bestChild_max (strictWeakOrder_lexLt reader) hL (by omega)
        best hb (Or.inr ⟨hR, hBestEq⟩)
      exact hB27 best hb hbn hch hmax
    · simp only [show xs.length ≤ 2 * hole + 2 by omega, decide_true, ↓reduceIte]
      have ⟨hbn, hch, hmax⟩ := bestChild_max (strictWeakOrder_lexLt reader) hL (by omega)
        (2 * hole + 1) hLxs (Or.inl ⟨by omega, rfl⟩)
      exact hB27 (2 * hole + 1) hLxs hbn hch hmax
  )
  intro xs hole hHoleHalf hInv hValid
  refine Entails.trans ?_ (hLoop (orig.length - hole) _)
  dsimp only [Inv23]
  refine Entails.trans ?_ (sepExists_intro _ xs)
  refine Entails.trans ?_ (sepExists_intro _ hole)
  exact pure_sepConj_intro_left ⟨rfl, hHoleHalf, hInv, hValid, rfl⟩ (Entails.refl _)

/-! ## 5. Entry (`B0..B2, B20`) & Public `FnSpecAt` / `AbiCallOk` Exports -/

private theorem wpSift_entry
    {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {reader : SliceBytesReader} {first compArg : BitVec 64} {xs : List Pod16} {startIdx : Nat}
    (hBound48 : 16 * xs.length ≤ 2 ^ 48)
    (hStart : startIdx < xs.length)
    (hHeap : IsMaxHeapFrom reader.lexLt xs (startIdx + 1) xs.length)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hPost : ∀ xs' : List Pod16, xs'.Perm xs → IsMaxHeapFrom reader.lexLt xs' startIdx xs'.length →
      (ptsTo first .full (pod16ListBytes xs') ∗ reader.mem) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
      wpSiftBlk P ext onExit ab post 0
        [ .int .w64 first, .int .w64 compArg,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 startIdx) ] := by
  have hBound : 16 * xs.length ≤ 2 ^ 64 := by omega
  prog_enter; prog_steps_block
  rw [bv64_ofNat_slt (by omega) (by omega)]
  by_cases hLen2 : xs.length < 2
  · simp only [hLen2, decide_true, ↓reduceIte]
    exact wpSift_B22 (hPost xs (List.Perm.refl _) (isMaxHeapFrom_vacuous _ _ (by omega)))
  · simp only [hLen2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hSub2 : BitVec.ofNat 64 xs.length - 2#64 = BitVec.ofNat 64 (xs.length - 2) :=
      bv64_ofNat_sub (by omega) (by omega)
    rw [hSub2]
    prog_enter; prog_steps_block
    rw [bv64_ofNat_lshr1 (by omega), bv64_ofNat_slt (by omega) (by omega)]
    let half := (xs.length - 2) / 2
    by_cases hHalf : half < startIdx
    · simp only [show (xs.length - 2) / 2 < startIdx from hHalf, decide_true, ↓reduceIte]
      exact wpSift_B22 (hPost xs (List.Perm.refl _) (isMaxHeapFrom_vacuous _ _ (by omega)))
    · simp only [show ¬ (xs.length - 2) / 2 < startIdx from hHalf, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hL : 2 * startIdx + 1 < xs.length := by omega
      have hInv0 := siftDownHoleInv_init (List.Perm.refl xs) hStart (Nat.le_refl _) hHeap
      -- Shared continuation at B12 once `best` is selected.
      have hB12 : ∀ (best : Nat) (hb : best < xs.length),
          (best = 2 * startIdx + 1 ∨ best = 2 * startIdx + 2) →
          (∀ sib (hsib : sib < xs.length), sib < xs.length →
            (sib = 2 * startIdx + 1 ∨ sib = 2 * startIdx + 2) →
            reader.lexLt (xs[best]'hb) xs[sib] = false) →
          (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ⊢
            wpSiftBlk P ext onExit ab post 12
              [ .int .w64 first, .int .w64 (BitVec.ofNat 64 xs.length),
                .int .w64 (BitVec.ofNat 64 startIdx),
                .int .w64 (BitVec.ofNat 64 ((xs.length - 2) / 2)),
                .int .w64 (BitVec.ofNat 64 best) ] := by
        intro best hb hch hmax
        refine wpSift_B12_cmpParent hBound hStart hb
          (hValid _ (List.getElem_mem hStart)) (hValid _ (List.getElem_mem hb)) ?_ ?_
        · intro hlt
          have hDom := dom_of_lt_best (strictWeakOrder_lexLt reader) hb hmax hlt
          have hFin := siftDownHoleInv_finish hInv0 hDom
          rw [List.set_getElem_self] at hFin
          exact hPost xs (List.Perm.refl _) hFin.2
        · intro hle
          prog_enter
          refine wpOps_load_pod16_v128 (A := siftArch P ext onExit) (i := best) rfl hb hBound ?_ ?_
          · rfl
          refine wpOps_store_pod16_v128 (A := siftArch P ext onExit) (i := startIdx)
            (v := xs[best]'hb) rfl hStart hBound ?_ ?_ ?_
          · rfl
          · rfl
          prog_steps_block
          rw [bv64_ofNat_sle (by omega) (by omega)]
          have hInv1 := siftDownHoleInv_step_le hInv0 hb hch hmax hle
          have hValid1 := valid_set_getElem hValid startIdx best hb
          by_cases hNext : best ≤ half
          · simp only [show best ≤ (xs.length - 2) / 2 from hNext, decide_true, ↓reduceIte]
            exact wpSift_B23_loop hBound48 (by omega)
              (hValid _ (List.getElem_mem hStart)) hPost
              (xs.set startIdx (xs[best]'hb)) best hNext hInv1 hValid1
          · simp only [show ¬ best ≤ (xs.length - 2) / 2 from hNext, decide_false,
              Bool.false_eq_true, ↓reduceIte]
            exact wpSift_B21 (by simpa using hBound) hInv1
              (fun c _ hcn hch' => by omega) hPost
      -- Step B2: compute `left = 2*startIdx + 1`, `right = 2*startIdx + 2`, branch on `right ≥ len`.
      prog_enter; prog_steps_block
      have hAdd2 : BitVec.ofNat 64 startIdx <<< 1 + 2#64 = BitVec.ofNat 64 (2 * startIdx + 2) := by
        rw [bv64_ofNat_shl1]; bv_omega
      rw [bv64_insertBits_1_63 (by omega), hAdd2, bv64_ofNat_sle (by omega) (by omega)]
      by_cases hR : 2 * startIdx + 2 < xs.length
      · simp only [show ¬ xs.length ≤ 2 * startIdx + 2 by omega, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        refine wpSift_B3_cmpSib hBound hL hR
          (hValid _ (List.getElem_mem hL)) (hValid _ (List.getElem_mem hR)) ?_
        intro best hBestEq
        have hb : best < xs.length := by rw [hBestEq]; split <;> omega
        have ⟨_, hch, hmax⟩ := bestChild_max (strictWeakOrder_lexLt reader) hL (Nat.le_refl _)
          best hb (Or.inr ⟨hR, hBestEq⟩)
        exact hB12 best hb hch hmax
      · simp only [show xs.length ≤ 2 * startIdx + 2 by omega, decide_true, ↓reduceIte]
        have ⟨_, hch, hmax⟩ := bestChild_max (strictWeakOrder_lexLt reader) hL (Nat.le_refl _)
          (2 * startIdx + 1) hL (Or.inl ⟨by omega, rfl⟩)
        exact hB12 (2 * startIdx + 1) hL hch hmax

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

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__sift_down<..., false, __less<void, void>&, Slice16*>`
    on an abstract `SliceBytesReader`. -/
theorem libcxx_std_sift_down_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16) (startIdx : Nat)
    {real : CodeAtom}
    (hMatch : isStdSiftDownPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (stdSiftDownPod16LexSpec reader xs startIdx) := by
  have hM : real.bytes = stdSiftDownPod16LexCanonAtom.bytes ∧
      real.relocs = [] ∧ Nat.max real.align 4 % 4 = 0 := by
    unfold isStdSiftDownPod16LexAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortIdMap1 canonStdSiftDownPod16LexId real.id) id
  have hCanonId : stdSiftDownPod16LexCanonAtom.id = canonStdSiftDownPod16LexId := rfl
  have hCanonRel : stdSiftDownPod16LexCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdSiftDownPod16LexCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdSiftDownPod16LexCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := sortIdMap1 canonStdSiftDownPod16LexId real.id) (symMap := id)
      (by rw [hCanonId]; simp [sortIdMap1])
      rfl hM.2.2 hM.1 (by rw [hCanonRel, hM.2.1]; rfl) rfl)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdSiftDownPod16LexCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs hCanonRel)
  refine fnSpecAt_of_midFn_ext
    (ccTable := stdSiftDownPod16Lex_ccTable)
    (sym := 0) (ccId := 0) (nArgs := 4) (nRets := 0) (sn := 0)
    (abPred := FrameChunksAbLayout stdSiftDownPod16Lex_hints.frameSize stdSiftDownPod16Lex_hints.chunks)
    stdSiftDownPod16Lex_l2 [] 0 rfl ?_ ?_
  · intro envCtx _ _ _ _
    have hL := stdSiftDownPod16Lex_lowerSoundWith onExit pl' ctx envCtx hCodeCanon hVenCanon
    rw [hAddr] at hL
    exact hL
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, stdSiftDownPod16LexSpec, CallSpec.fn4_void, mkV4GprSpec]
    refine Entails.trans (sepConj_mono (Entails.refl ctx) (matchGprList_elim 4 args _)) ?_
    refine Entails.trans (Q := ∃ₛ gprs : List (BitVec 64),
      ⌜gprs.length = 4 ∧ args = gprs.map (Val.int .w64)⌝ ∗
      (⌜CallSpec.a64 (gprs.map AbiVal.gpr) 2 = BitVec.ofNat 64 xs.length ∧
          CallSpec.a64 (gprs.map AbiVal.gpr) 3 = BitVec.ofNat 64 startIdx ∧
          startIdx < xs.length ∧
          IsMaxHeapFrom reader.lexLt xs (startIdx + 1) xs.length ∧
          (∀ x ∈ xs, reader.valid x)⌝ ∗
        ptsTo (CallSpec.a64 (gprs.map AbiVal.gpr) 0) .full (pod16ListBytes xs) ∗ reader.mem)) ?_ ?_
    · refine Entails.trans (sepConj_elim_right ctx _) (Entails.refl _)
    refine sepExists_elim fun gprs => pure_sepConj_elim_left fun ⟨hgLen, hArgsEq⟩ => ?_
    rcases gprs with _ | ⟨first, _ | ⟨compArg, _ | ⟨lenArg, _ | ⟨startArg, _ | _⟩⟩⟩⟩ <;>
      simp at hgLen
    subst hArgsEq
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLenArg, hStartArg, hStart, hHeap, hValid⟩ => ?_
    subst hLenArg; subst hStartArg
    refine Entails.trans (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)) ?_ ?_
    · refine Entails.trans (sepConj_mono (ptsTo_pod16List_len_bound first .full xs) (Entails.refl _)) ?_
      sep_perm
    refine pure_sepConj_elim_left fun hBound48 => ?_
    prog_inline
    intro ab _
    change _ ⊢ wpSiftBlk _ _ onExit ab _ 0 _
    refine wpSift_entry hBound48 hStart hHeap hValid (fun xs' hPerm hHeap' => ?_)
    dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine Entails.trans ?_ (sepExists_intro _ xs')
    exact pure_sepConj_intro_left ⟨hPerm, hHeap'⟩ (Entails.refl _)

/-- Placement-generic `AbiCallOk` for `std::__1::__sift_down<..., false, __less<void, void>&, Slice16*>`
    on an abstract `SliceBytesReader`. -/
theorem libcxx_std_sift_down_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16) (startIdx : Nat)
    {real : CodeAtom}
    (hMatch : isStdSiftDownPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdSiftDownPod16LexSpec reader xs startIdx).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sift_down_pod16_lex_fnSpecAt reader xs startIdx hMatch hCode)

end

end VerifiedLibraries.Libcxx.Sort
