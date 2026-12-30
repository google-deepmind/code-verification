/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp
import ProofLib.Arm64.IPM

/-!
# Shared V5 Helpers, Epilogue, & Base Cases for `std::__1::__stable_sort_move` (`Movable64Sp3`)

Internal proof module (imported **privately** by `StableSortMoveSmall`, `StableSortMoveMerge`, and
`StableSortMove`). Provides:
1. Pure `stableInsertRight` / `stableSort` lemmas for insertion-sort-move.
2. Pointer arithmetic and `Movable64Sp3At` / `ptsToUninit` open/close helpers for 64-byte
   move-construction and moved-from assignment.
3. Shared `MidProg`, `Arm64EnvCtx`, and `MidBlockCtx` setup for `stdStableSortMoveMov64Sp3_l2`.
4. Shared epilogue (`blk 49 -> 50 -> 51`) and base-case block proofs (`len = 1` in `blk 3`,
   `len = 2` in `blk 4/5/31/32`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp

/-! ## 1. Pure `stableInsertRight` & `stableSort` Lemmas -/

theorem stableSort_pair_eq {α : Type} (lt : α → α → Bool) (a b : α) :
    stableSort lt [a, b] = if lt b a then [b, a] else [a, b] := by
  simp only [stableSort, List.foldl_cons, List.foldl_nil, stableInsertRight]

theorem stableSort_snoc_eq {α : Type} (lt : α → α → Bool) (xs : List α) (x : α) :
    stableSort lt (xs ++ [x]) = stableInsertRight lt x (stableSort lt xs) := by
  simp only [stableSort, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem stableInsertRight_of_all_lt {α : Type} {lt : α → α → Bool} {x : α} {ys : List α}
    (hlt : ∀ z ∈ ys, lt x z = true) :
    stableInsertRight lt x ys = x :: ys := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    simp only [stableInsertRight, hlt y (List.mem_cons_self ..), ↓reduceIte]

theorem stableInsertRight_split_mid {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {x y : α} {pfx sfx : List α}
    (hsorted : SortedBy lt (pfx ++ y :: sfx))
    (hnotlt : lt x y = false)
    (hsfx : ∀ z ∈ sfx, lt x z = true) :
    stableInsertRight lt x (pfx ++ y :: sfx) = pfx ++ y :: x :: sfx := by
  induction pfx with
  | nil =>
    simp only [List.nil_append, stableInsertRight, hnotlt, Bool.false_eq_true, ↓reduceIte]
    rw [stableInsertRight_of_all_lt hsfx]
  | cons a pfx ih =>
    simp only [List.cons_append] at hsorted ⊢
    unfold SortedBy at hsorted
    rw [List.pairwise_cons] at hsorted
    have hya : lt y a = false := hsorted.1 y (List.mem_append_right _ (List.mem_cons_self ..))
    have hxa : lt x a = false := hord.le_trans hya hnotlt
    simp only [stableInsertRight, hxa, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact ih hsorted.2

theorem stableInsertRight_snoc_false {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {x y : α} {init : List α}
    (hsorted : SortedBy lt (init ++ [y])) (hnotlt : lt x y = false) :
    stableInsertRight lt x (init ++ [y]) = init ++ [y, x] := by
  simpa using stableInsertRight_split_mid hord (pfx := init) (sfx := []) hsorted hnotlt
    (fun _ hm => by cases hm)

/-! ## 2. Pointer Arithmetic & 64-Byte `Movable64Sp3` Spatial Helpers -/

theorem bv64_add_64_mul_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 (64 * b) =
      base + BitVec.ofNat 64 (64 * (a + b)) := by
  bv_omega

theorem bv64_add_64_mul_succ (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (64 * k) + 64#64 = base + BitVec.ofNat 64 (64 * (k + 1)) := by
  bv_omega

theorem bv64_add_64_mul_sub1 (base : BitVec 64) {k : Nat} (hk : 0 < k) :
    base + BitVec.ofNat 64 (64 * k) - 64#64 = base + BitVec.ofNat 64 (64 * (k - 1)) := by
  have h : 64 * k = 64 * (k - 1) + 64 := by omega
  rw [h]; bv_omega

theorem bv64_add_64_mul_ne {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 56) (hb : b < 2 ^ 56) (hne : a ≠ b) :
    base + BitVec.ofNat 64 (64 * a) ≠ base + BitVec.ofNat 64 (64 * b) := by
  intro heq
  have hsub : BitVec.ofNat 64 (64 * a) = BitVec.ofNat 64 (64 * b) := by bv_omega
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem bv64_add_64_mul_eq_iff {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 56) (hb : b < 2 ^ 56) :
    (base + BitVec.ofNat 64 (64 * a) == base + BitVec.ofNat 64 (64 * b)) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    exact bv64_add_64_mul_ne ha hb h

theorem mov64Sp3At_open8 (p : BitVec 64) (e : Movable64Sp3Val) :
    Movable64Sp3At p e =
      (ptsToU64 p .full e.p0 ∗
       ptsToU64 (p + 8#64) .full e.c0 ∗
       ptsToU64 (p + 16#64) .full e.w2 ∗
       ptsToU64 (p + 24#64) .full e.p3 ∗
       ptsToU64 (p + 32#64) .full e.c3 ∗
       ptsToU64 (p + 40#64) .full e.p5 ∗
       ptsToU64 (p + 48#64) .full e.c5 ∗
       ptsToU32 (p + 56#64) .full e.w7 ∗
       ptsToUninit (p + 60#64) 4) := rfl

theorem ptsToU64_pair_eq_ptsToU128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsToU128 p .full (b ++ a) := by
  have h := ptsToU128_split64 p .full (b ++ a)
  have hlo : (b ++ a).extractLsb' 0 64 = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have hhi : (b ++ a).extractLsb' 64 64 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    simp [hi, hge]
  rw [hlo, hhi] at h
  exact h.symm

theorem ptsTo_encodeLE_w128_zero (p : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 0#128)) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := by decide
  change ptsToU128 p .full 0#128 = _
  rw [← h0, ← ptsToU64_pair_eq_ptsToU128 p 0#64 0#64]

theorem ptsToU64_pair_off (p : BitVec 64) {o1 o2 : BitVec 64} (h : o1 + 8#64 = o2) (a b : BitVec 64) :
    (ptsToU64 (p + o1) .full a ∗ ptsToU64 (p + o2) .full b) =
      ptsToU128 (p + o1) .full (b ++ a) := by
  have heq : p + o2 = p + o1 + 8#64 := by rw [← h, BitVec.add_assoc]
  rw [heq]
  exact ptsToU64_pair_eq_ptsToU128 (p + o1) a b

theorem ptsToU64_pair_off_r (p : BitVec 64) {o1 o2 : BitVec 64} (h : o1 + 8#64 = o2)
    (a b : BitVec 64) (R : SepProp) :
    (ptsToU64 (p + o1) .full a ∗ ptsToU64 (p + o2) .full b ∗ R) =
      (ptsToU128 (p + o1) .full (b ++ a) ∗ R) := by
  rw [← sepConj_assoc, ptsToU64_pair_off p h a b]

theorem ptsTo_encodeLE_w128_pair (p a b : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 (b ++ a))) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  change ptsToU128 p .full (b ++ a) = _
  exact (ptsToU64_pair_eq_ptsToU128 p a b).symm

theorem ptsTo_leBytes128_pair (p a b : BitVec 64) :
    ptsTo p .full (leBytes128 (b ++ a)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  ptsTo_encodeLE_w128_pair p a b

theorem ptsToUninit32_split_guard (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 8) := by
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 8) (n := 16) (by omega),
      ← ptsToUninit_add (addr := p) (m := 24) (n := 8) (by omega)]

theorem ssm_bv64_and1_eq_zero_iff (r0 : BitVec 64) (b : Bool) (hb : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) == 0#64) = !b := by
  have hMod : (r0 &&& 1#64).toNat = r0.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by omega), Nat.and_one_is_mod]
  have hBit : (r0.toNat % 2 == 1) = b := by
    have h0 : r0.getLsbD 0 = (r0.toNat % 2 == 1) := by
      simp [BitVec.getLsbD, Nat.testBit_zero]
      by_cases hm : r0.toNat % 2 = 1 <;> simp [hm]
    rw [← h0, hb]
  have hEq : (r0 &&& 1#64) = if b then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hMod]
    cases b <;> simp_all <;> omega
  rw [hEq]
  cases b <;> decide

theorem val_encodeLE_w128_eq (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

theorem ptsTo_leBytes128_zero (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) :=
  ptsTo_encodeLE_w128_zero p

theorem ptsTo_leBytes128_zero_off (p : BitVec 64) {o1 o2 : BitVec 64} (h : o1 + 8#64 = o2) :
    ptsTo (p + o1) .full (leBytes128 0#128) =
      (ptsToU64 (p + o1) .full 0#64 ∗ ptsToU64 (p + o2) .full 0#64) := by
  have heq : p + o2 = p + o1 + 8#64 := by rw [← h, BitVec.add_assoc]
  rw [heq]
  exact ptsTo_encodeLE_w128_zero (p + o1)

theorem mov64Sp3At_movedFrom_of_zero128 (p : BitVec 64) (e : Movable64Sp3Val) :
    (ptsTo p .full (leBytes128 0#128) ∗
     ptsToU64 (p + 16#64) .full e.w2 ∗
     ptsTo (p + 24#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (p + 40#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsToU32 (p + 56#64) .full e.w7 ∗
     ptsToUninit (p + 60#64) 4) =
      Movable64Sp3At p e.movedFrom := by
  simp only [val_encodeLE_w128_eq]
  rw [ptsTo_leBytes128_zero p,
      ptsTo_leBytes128_zero_off p (by decide : 24#64 + 8#64 = 32#64),
      ptsTo_leBytes128_zero_off p (by decide : 40#64 + 8#64 = 48#64)]
  unfold Movable64Sp3At Movable64Sp3Val.movedFrom
  sep_perm

theorem ptsTo_encodeLE_w64_eq (p v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

theorem ptsTo_encodeLE_w32_eq (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 p .full v := rfl

theorem ptsToUninit64_split8 (p : BitVec 64) :
    ptsToUninit p 64 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 4 ∗
       ptsToUninit (p + 60#64) 4) := by
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 8) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 24) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 32) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 40) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 48) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 56) (n := 4) (by omega),
      ← ptsToUninit_add (addr := p) (m := 60) (n := 4) (by omega)]

theorem ptsToU64_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

theorem mov64Sp3MovedArray_of_single (p : BitVec 64) (e : Movable64Sp3Val) (hm : e.isMovedFrom) :
    Movable64Sp3At p e ⊢ Movable64Sp3MovedArray p 1 := by
  rw [mov64Sp3MovedArray_succ p 0, mov64Sp3MovedArray_zero, sepConj_emp]
  exact mov64Sp3MovedAt_of_at p e hm

theorem mov64Sp3MovedArray_snoc_at (base : BitVec 64) (n : Nat) (e : Movable64Sp3Val)
    (hm : e.isMovedFrom) :
    Movable64Sp3MovedArray base n ∗ Movable64Sp3At (base + BitVec.ofNat 64 (64 * n)) e ⊢
      Movable64Sp3MovedArray base (n + 1) := by
  rw [mov64Sp3MovedArray_append base n 1]
  exact sepConj_mono_right _ (mov64Sp3MovedArray_of_single _ e hm)

theorem mov64Sp3MovedArray_cons_at (base : BitVec 64) (e : Movable64Sp3Val) (n : Nat)
    (hm : e.isMovedFrom) :
    Movable64Sp3At base e ∗ Movable64Sp3MovedArray (base + 64#64) n ⊢
      Movable64Sp3MovedArray base (n + 1) := by
  rw [mov64Sp3MovedArray_succ base n]
  exact sepConj_mono_left _ (mov64Sp3MovedAt_of_at base e hm)

theorem ptsToUninit32_split4 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8) := by
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 8) (n := 8) (by omega),
      ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 24) (n := 8) (by omega)]

/-! ## 3. Shared `MidProg`, `Arm64EnvCtx`, & `MidBlockCtx` Setup -/

/-- Callee stack budget upper bound shared across all 3 callees (`cmp`, `stable_sort`, `destruct_n`). -/
@[expose] def stableSortMoveMaxCalleeStack (cmpStack depth : Nat) : Nat :=
  if depth = 0 then Nat.max cmpStack 48
  else mov64Sp3StableSortStack cmpStack (depth - 1)

theorem stableSortMoveMaxCalleeStack_fits (cmpStack depth : Nat) :
    112 + stableSortMoveMaxCalleeStack cmpStack depth ≤
      mov64Sp3StableSortStack cmpStack depth := by
  unfold stableSortMoveMaxCalleeStack mov64Sp3StableSortStack
  split <;> simp only [Nat.max_def] <;> split <;> (try split) <;> omega

theorem cmpStack_le_stableSortMoveMaxCalleeStack (cmpStack depth : Nat) :
    cmpStack ≤ stableSortMoveMaxCalleeStack cmpStack depth := by
  unfold stableSortMoveMaxCalleeStack mov64Sp3StableSortStack
  split <;> simp only [Nat.max_def] <;> split <;> omega

theorem dtorStack_le_stableSortMoveMaxCalleeStack (cmpStack depth : Nat) :
    48 ≤ stableSortMoveMaxCalleeStack cmpStack depth := by
  unfold stableSortMoveMaxCalleeStack mov64Sp3StableSortStack
  split <;> simp only [Nat.max_def] <;> split <;> omega

theorem sortStack_le_stableSortMoveMaxCalleeStack (cmpStack depth d : Nat) (hd : d < depth) :
    mov64Sp3StableSortStack cmpStack d ≤ stableSortMoveMaxCalleeStack cmpStack depth := by
  unfold stableSortMoveMaxCalleeStack mov64Sp3StableSortStack
  have hne : depth ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  omega

/-- Single-function `MidProg` holding `stdStableSortMoveMov64Sp3_l2` at `sym = 3`. -/
@[expose] def stableSortMoveProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := stdStableSortMoveMov64Sp3_l2, cc := 0 }

/-- V4 call spec for `~unique_ptr<Movable64Sp3, __destruct_n&>()` when `bufPtr = 0#64`. -/
@[expose, reducible] def dtorNullV4Spec : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact 3 1 0 (stdDestructNMov64Sp3Spec 0#64 0#64 .full 0)

/-- External environment binding `sym 0` (`cmp`), `sym 1` (`stable_sort` at `d < depth`), and
    `sym 2` (`destruct_n` at null `bufPtr`). -/
@[expose] def stableSortMoveExt (symAddr : SymId → BitVec 64)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth : Nat) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty symAddr stdStableSortMoveMov64Sp3_ccTable).withCallFam 0 1
      (fun (p : Movable64Sp3Val × Movable64Sp3Val) =>
        movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack p.1 p.2)).withCallFam 1 2
      (fun (p : { d : Nat // d < depth } × Nat × List Movable64Sp3Val) =>
        V4CallSpec.ofCallSpecExact 2 5 0
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack p.1.val p.2.1 p.2.2))).withCall
    2 3 dtorNullV4Spec

/-- Bundled `MidBlockCtx` for stepping `stdStableSortMoveMov64Sp3_l2`. -/
abbrev stableSortMoveCtx (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := stableSortMoveProg
    ext := stableSortMoveExt symAddr lt valid cmpMem cmpStack depth
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := stdStableSortMoveMov64Sp3_l2
    ab := ab
    post := post }

/-- Guard stack layout on `ab 0`: `[ab 0 + 0, +8)` unused uninit, `[ab 0 + 8, +16)` holds `ptr`,
    `[ab 0 + 16, +24)` holds `ab 0 + 24`, `[ab 0 + 24, +32)` holds `cnt`. -/
@[expose] def GuardStack (ab : AllocaId → BitVec 64) (ptr cnt : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (ab 0 + 8#64) .full ptr ∗
  ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗
  ptsToU64 (ab 0 + 24#64) .full cnt

theorem guardStack_to_uninit (ab : AllocaId → BitVec 64) (ptr cnt : BitVec 64) :
    GuardStack ab ptr cnt ⊢ |==> ptsToUninit (ab 0) 32 := by
  unfold GuardStack
  have h1 : ptsToUninit (ab 0) 8 ⊢ |==> ptsToUninit (ab 0) 8 := bupd_intro _
  have h2 : ptsToU64 (ab 0 + 8#64) .full ptr ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 :=
    ptsToU64_uninit _ _
  have h3 : ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 :=
    ptsToU64_uninit _ _
  have h4 : ptsToU64 (ab 0 + 24#64) .full cnt ⊢ |==> ptsToUninit (ab 0 + 24#64) 8 :=
    ptsToU64_uninit _ _
  have hall := ProofLib.Arm64.V5.bupd_pair h1
    (ProofLib.Arm64.V5.bupd_pair h2 (ProofLib.Arm64.V5.bupd_pair h3 h4))
  rw [← ptsToUninit32_split4 (ab 0)] at hall
  exact hall

/-! ## 4. Shared Epilogue (`blk 49 -> 50 -> 51`) & Base Cases (`blk 3`, `blk 4`) -/

/-- `blk 50 -> 51`: return immediately with empty return list. -/
theorem blk50_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} :
    post [] ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 50 [] := by
  prog_steps
  exact Entails.refl _

/-- `blk 49 -> 50 -> 51`: clear `[ab 0 + 8] := 0`, call `destruct_n(ab 0 + 8)`, and return. -/
theorem blk49_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} (ptr cnt : BitVec 64) :
    GuardStack ab ptr cnt ∗ (GuardStack ab 0#64 cnt -∗ post []) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 49 [] := by
  unfold GuardStack
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq]
  refine wpProgOps_call_ext_gpr0
    (F := (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗
           ptsToU64 (ab 0 + 24#64) .full cnt) ∗ (GuardStack ab 0#64 cnt -∗ post []))
    (xs := [ab 0 + 8#64]) rfl
    (Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [envGetList, envGet]) rfl ?_ ?_
  · dsimp only [dtorNullV4Spec, V4CallSpec.ofCallSpecExact, stdDestructNMov64Sp3Spec,
      CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    simp only [↓reduceIte, sepConj_emp]
    refine sepConj_mono_left _ (pure_sepConj_intro_left (by omega) (Entails.refl _))
  · dsimp only [dtorNullV4Spec, V4CallSpec.ofCallSpecExact, stdDestructNMov64Sp3Spec,
      CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    simp only [↓reduceIte, sepConj_emp]
    prog_steps
    refine Entails.trans (Entails.of_eq (by unfold GuardStack; sep_perm) : _ ⊢
      (GuardStack ab 0#64 cnt -∗ post []) ∗ GuardStack ab 0#64 cnt) ?_
    exact sepImp_elim (Entails.refl _)

/-- `blk 49` variant for `|==>` postconditions: also reclaims `GuardStack` into `ptsToUninit (ab 0) 32`. -/
theorem blk49_bupd_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (ptr cnt : BitVec 64) :
    GuardStack ab ptr cnt ∗ (ptsToUninit (ab 0) 32 -∗ |==> Q) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 49 [] := by
  refine Entails.trans ?_ (blk49_ok (ab := ab) (post := post) ptr cnt)
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [hPost]
  refine Entails.trans (sepConj_mono_right _ (guardStack_to_uninit ab 0#64 cnt)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine Entails.trans (bupd_mono (sepImp_elim (Entails.refl _))) ?_
  exact Entails.of_eq (bupd_trans Q)

/-- Step an external `cmp(pA, pB)` call (`sym = 0, cc = 1`) in `stableSortMoveCtx`. -/
theorem wpMove_call_cmp {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {rest : List Op} {argVars : List VarId} {env : List Val} {K : List Val → SepProp}
    {F : SepProp} (pA pB : BitVec 64) (eA eB : Movable64Sp3Val)
    (hArgs : envGetList env argVars = [.int .w64 pA, .int .w64 pB])
    (hvA : valid eA) (hvB : valid eB)
    (hCont : ∀ r0 : BitVec 64, r0.getLsbD 0 = lt eA eB →
      Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem ∗ F ⊢
        wpOps (progArch arm64V4Arch .erased stableSortMoveProg
            (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
            (fun o _ => onExit o))
          .erased (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
          ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) K) :
    Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem ∗ F ⊢
      wpOps (progArch arm64V4Arch .erased stableSortMoveProg
          (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
          (fun o _ => onExit o))
        .erased (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
        ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env K := by
  have hCall :
      (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth).calls 0 1
        (movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack eA eB) :=
    Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 0 1 _ (eA, eB)))
  refine wpProgOps_call_ext_gpr1 (F := F) (xs := [pA, pB]) rfl hCall hArgs rfl ?_ ?_
  · dsimp only [movable64Sp3CmpV4Spec, V4CallSpec.ofCallSpecExact, movable64Sp3CmpSpec,
      CallSpec.fn2, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
      (Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem) ∗ F) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hvA, hvB⟩ (Entails.refl _))
  · intro r0
    dsimp only [movable64Sp3CmpV4Spec, V4CallSpec.ofCallSpecExact, movable64Sp3CmpSpec,
      CallSpec.fn2, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _) : _ ⊢
      ⌜r0.getLsbD 0 = lt eA eB⌝ ∗ (Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem) ∗ F) ?_
    refine pure_sepConj_elim_left fun hRes => ?_
    refine Entails.trans (Entails.of_eq (by sep_perm)) (hCont r0 hRes)

/-- Step an external `stable_sort(first, last, len, buff, buffSize)` call (`sym = 1, cc = 2`)
    at depth `d < depth` in `stableSortMoveCtx`. -/
theorem wpMove_call_sort {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {rest : List Op} {argVars : List VarId} {env : List Val} {K : List Val → SepProp}
    {F : SepProp} (d : Nat) (hd : d < depth) (buffSize : Nat)
    (first last lenArg buff buffSizeArg : BitVec 64) (ys : List Movable64Sp3Val)
    (hArgs : envGetList env argVars =
      [.int .w64 first, .int .w64 last, .int .w64 lenArg, .int .w64 buff, .int .w64 buffSizeArg])
    (hPre : last = first + BitVec.ofNat 64 (64 * ys.length) ∧
      lenArg = BitVec.ofNat 64 ys.length ∧
      buffSizeArg = BitVec.ofNat 64 buffSize ∧
      ys.length < 2 ^ 56 ∧
      buffSize < 2 ^ 56 ∧
      ys.length ≤ 2 ^ d ∧
      (0 < buffSize → 0 < buff.toNat ∧ buff.toNat + 64 * buffSize ≤ 2 ^ 64) ∧
      (∀ y ∈ ys, valid y))
    (hCont :
      Movable64Sp3Array first (stableSort lt ys) ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F ⊢
        wpOps (progArch arm64V4Arch .erased stableSortMoveProg
            (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
            (fun o _ => onExit o))
          .erased (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
          ab (fun o _ => onExit o) rest env K) :
    Movable64Sp3Array first ys ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem ∗ F ⊢
      wpOps (progArch arm64V4Arch .erased stableSortMoveProg
          (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
          (fun o _ => onExit o))
        .erased (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth) { tlsBase := 0#64 }
        ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env K := by
  have hCall :
      (stableSortMoveExt symAddr lt valid cmpMem cmpStack depth).calls 1 2
        (V4CallSpec.ofCallSpecExact 2 5 0
          (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d buffSize ys)) :=
    Arm64EnvCtx.withCall_prev
      (Arm64EnvCtx.withCallFam_self _ 1 2 _ ((Subtype.mk d hd, buffSize, ys) :
        { d : Nat // d < depth } × Nat × List Movable64Sp3Val))
  refine wpProgOps_call_ext_gpr0 (F := F) (xs := [first, last, lenArg, buff, buffSizeArg])
    rfl hCall hArgs rfl ?_ ?_
  · dsimp only [V4CallSpec.ofCallSpecExact, stdStableSortMov64Sp3Spec, CallSpec.fn5_void,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
      (Movable64Sp3Array first ys ∗ ptsToUninit buff (64 * buffSize) ∗ cmpMem) ∗ F) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hPre (Entails.refl _))
  · dsimp only [V4CallSpec.ofCallSpecExact, stdStableSortMov64Sp3Spec, CallSpec.fn5_void,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    exact Entails.trans (Entails.of_eq (by sep_perm)) hCont

/-- `blk 3`: `len == 1` — move-construct `first` (`e0`) into uninitialized `buff`, leave
    `first` moved-from, and jump to `blk 50`. Parameter order in `stdStableSortMoveMov64Sp3_l2` is
    `[buff, first]`. -/
theorem blk3_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (first buff : BitVec 64) (e0 : Movable64Sp3Val) :
    Movable64Sp3At first e0 ∗ ptsToUninit buff 64 ∗
    (Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At buff e0 -∗ post []) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 3
        [.int .w64 buff, .int .w64 first] := by
  rw [mov64Sp3At_open8 first e0, ptsToUninit64_split8 buff]
  prog_steps_block
  rw [ptsToU64_pair_off_r first (by decide : 24#64 + 8#64 = 32#64)]
  prog_steps_block
  rw [ptsToU64_pair_off_r first (by decide : 40#64 + 8#64 = 48#64)]
  prog_steps_block
  prog_steps
  simp only [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq]
  have hClose :
      (ptsToU32 (buff + 56#64) .full e0.w7 ∗
       ptsTo (first + 40#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsToU64 (buff + 48#64) .full e0.c5 ∗
       ptsToU64 (buff + 40#64) .full e0.p5 ∗
       ptsTo (first + 24#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsToU64 (buff + 32#64) .full e0.c3 ∗
       ptsToU64 (buff + 24#64) .full e0.p3 ∗
       ptsToU64 (buff + 16#64) .full e0.w2 ∗
       ptsTo first .full (leBytes128 0#128) ∗
       ptsToU64 (buff + 8#64) .full e0.c0 ∗
       ptsToU64 buff .full e0.p0 ∗
       ptsToU64 (first + 16#64) .full e0.w2 ∗
       ptsToU32 (first + 56#64) .full e0.w7 ∗
       ptsToUninit (first + 60#64) 4 ∗
       ptsToUninit (buff + 60#64) 4) =
      (Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At buff e0) := by
    rw [← mov64Sp3At_movedFrom_of_zero128 first e0]
    unfold Movable64Sp3At
    sep_perm
  refine Entails.trans (Entails.of_eq (by
    rw [← hClose]; unfold ptsToU64; sep_perm) : _ ⊢
    (Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At buff e0 -∗ post []) ∗
    (Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At buff e0)) ?_
  exact sepImp_elim (Entails.refl _)

/-- `blk 4`: `len == 2` — compare `e1` and `e0`, move-construct `stableSort lt [e0, e1]` into
    `[buff, buff + 128)`, leave `[first, first + 128)` moved-from, and finish via `blk 32 -> 49`. -/
theorem blk4_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (first buff : BitVec 64) (e0 e1 : Movable64Sp3Val)
    (hv0 : valid e0) (hv1 : valid e1) :
    ptsToUninit (ab 0) 32 ∗
    Movable64Sp3At first e0 ∗ Movable64Sp3At (first + 64#64) e1 ∗
    ptsToUninit buff 64 ∗ ptsToUninit (buff + 64#64) 64 ∗ cmpMem ∗
    (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first 2 ∗
      Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem -∗ |==> Q) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 4
        [.int .w64 buff, .int .w64 first, .int .w64 (first + 128#64), .int .w64 (ab 0 + 32#64)] := by
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (ptsToUninit32_split_guard (ab 0)))) ?_
  prog_steps_block
  refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
    Movable64Sp3At (first + 64#64) e1 ∗ Movable64Sp3At first e0 ∗ cmpMem ∗ _) ?_
  refine wpMove_call_cmp (first + 64#64) first e1 e0
    (by simp [envGetList, envGet]) hv1 hv0 fun r0 hRes => ?_
  prog_steps_block
  rw [ssm_bv64_and1_eq_zero_iff r0 (lt e1 e0) hRes]
  have hAddOff : ∀ (base : BitVec 64) (a b c : BitVec 64), a + b = c →
      base + a + b = base + c := fun base a b c h => by rw [BitVec.add_assoc, h]
  have hOff16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
  rw [hOff16]
  have hPair1 : Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At (first + 64#64) e1.movedFrom ⊢
      Movable64Sp3MovedArray first 2 := by
    rw [mov64Sp3MovedArray_succ first 1, mov64Sp3MovedArray_succ (first + 64#64) 0,
        mov64Sp3MovedArray_zero, sepConj_emp]
    exact sepConj_mono (mov64Sp3MovedAt_of_at first e0.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom e0))
      (mov64Sp3MovedAt_of_at (first + 64#64) e1.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom e1))
  let W := ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first 2 ∗
    Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem -∗ |==> Q
  have hOpenLhs :
      Movable64Sp3At (first + 64#64) e1 ∗ Movable64Sp3At first e0 ∗ cmpMem ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (ab 0 + 24#64)) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 buff) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0) 8 ∗
      ptsToUninit buff 64 ∗ ptsToUninit (buff + 64#64) 64 ∗ W =
      ((ptsToU64 (first + 64#64) .full e1.p0 ∗ ptsToU64 (first + 72#64) .full e1.c0 ∗
        ptsToU64 (first + 80#64) .full e1.w2 ∗ ptsToU64 (first + 88#64) .full e1.p3 ∗
        ptsToU64 (first + 96#64) .full e1.c3 ∗ ptsToU64 (first + 104#64) .full e1.p5 ∗
        ptsToU64 (first + 112#64) .full e1.c5 ∗ ptsToU32 (first + 120#64) .full e1.w7 ∗
        ptsToUninit (first + 124#64) 4) ∗
       (ptsToU64 first .full e0.p0 ∗ ptsToU64 (first + 8#64) .full e0.c0 ∗
        ptsToU64 (first + 16#64) .full e0.w2 ∗ ptsToU64 (first + 24#64) .full e0.p3 ∗
        ptsToU64 (first + 32#64) .full e0.c3 ∗ ptsToU64 (first + 40#64) .full e0.p5 ∗
        ptsToU64 (first + 48#64) .full e0.c5 ∗ ptsToU32 (first + 56#64) .full e0.w7 ∗
        ptsToUninit (first + 60#64) 4) ∗
       cmpMem ∗
       ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗
       ptsToU64 (ab 0 + 8#64) .full buff ∗
       ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToUninit (ab 0) 8 ∗
       (ptsToUninit buff 8 ∗ ptsToUninit (buff + 8#64) 8 ∗ ptsToUninit (buff + 16#64) 8 ∗
        ptsToUninit (buff + 24#64) 8 ∗ ptsToUninit (buff + 32#64) 8 ∗ ptsToUninit (buff + 40#64) 8 ∗
        ptsToUninit (buff + 48#64) 8 ∗ ptsToUninit (buff + 56#64) 4 ∗ ptsToUninit (buff + 60#64) 4) ∗
       (ptsToUninit (buff + 64#64) 8 ∗ ptsToUninit (buff + 72#64) 8 ∗ ptsToUninit (buff + 80#64) 8 ∗
        ptsToUninit (buff + 88#64) 8 ∗ ptsToUninit (buff + 96#64) 8 ∗ ptsToUninit (buff + 104#64) 8 ∗
        ptsToUninit (buff + 112#64) 8 ∗ ptsToUninit (buff + 120#64) 4 ∗ ptsToUninit (buff + 124#64) 4) ∗ W) := by
    rw [mov64Sp3At_open8 (first + 64#64) e1, mov64Sp3At_open8 first e0,
        ptsToUninit64_split8 buff, ptsToUninit64_split8 (buff + 64#64)]
    simp only [hAddOff first 64#64 8#64 72#64 (by decide),
      hAddOff first 64#64 16#64 80#64 (by decide), hAddOff first 64#64 24#64 88#64 (by decide),
      hAddOff first 64#64 32#64 96#64 (by decide), hAddOff first 64#64 40#64 104#64 (by decide),
      hAddOff first 64#64 48#64 112#64 (by decide), hAddOff first 64#64 56#64 120#64 (by decide),
      hAddOff first 64#64 60#64 124#64 (by decide),
      hAddOff buff 64#64 8#64 72#64 (by decide), hAddOff buff 64#64 16#64 80#64 (by decide),
      hAddOff buff 64#64 24#64 88#64 (by decide), hAddOff buff 64#64 32#64 96#64 (by decide),
      hAddOff buff 64#64 40#64 104#64 (by decide), hAddOff buff 64#64 48#64 112#64 (by decide),
      hAddOff buff 64#64 56#64 120#64 (by decide), hAddOff buff 64#64 60#64 124#64 (by decide)]
    rfl
  refine Entails.trans (Entails.of_eq hOpenLhs) ?_
  cases hLt : lt e1 e0
  · -- `lt e1 e0 = false`: `blk 31 -> 32 -> 49`, output `[e0, e1]`
    simp only [Bool.not_false, ↓reduceIte]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 24#64 + 8#64 = 32#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 40#64 + 8#64 = 48#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 64#64 + 8#64 = 72#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 88#64 + 8#64 = 96#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 104#64 + 8#64 = 112#64)]
    prog_steps_block
    prog_steps_block
    refine Entails.trans ?_ (blk49_bupd_ok hPost buff 1#64)
    have hArr : Movable64Sp3At buff e0 ∗ Movable64Sp3At (buff + 64#64) e1 =
        Movable64Sp3Array buff (stableSort lt [e0, e1]) := by
      rw [stableSort_pair_eq, hLt]; simp [Movable64Sp3Array, sepConj_emp]
    refine Entails.trans (Entails.of_eq (Q := GuardStack ab buff 1#64 ∗
        ((Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At (first + 64#64) e1.movedFrom) ∗
         Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem ∗ W)) ?_)
      (sepConj_mono_right _ (sepImp_intro ?_))
    · rw [← hArr]
      simp only [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, val_encodeLE_w128_eq,
        ptsTo_leBytes128_zero first,
        ptsTo_leBytes128_zero_off first (by decide : 24#64 + 8#64 = 32#64),
        ptsTo_leBytes128_zero_off first (by decide : 40#64 + 8#64 = 48#64),
        ptsTo_leBytes128_zero_off first (by decide : 64#64 + 8#64 = 72#64),
        ptsTo_leBytes128_zero_off first (by decide : 88#64 + 8#64 = 96#64),
        ptsTo_leBytes128_zero_off first (by decide : 104#64 + 8#64 = 112#64)]
      unfold GuardStack Movable64Sp3At Movable64Sp3Val.movedFrom
      simp only [hAddOff first 64#64 8#64 72#64 (by decide),
        hAddOff first 64#64 16#64 80#64 (by decide), hAddOff first 64#64 24#64 88#64 (by decide),
        hAddOff first 64#64 32#64 96#64 (by decide), hAddOff first 64#64 40#64 104#64 (by decide),
        hAddOff first 64#64 48#64 112#64 (by decide), hAddOff first 64#64 56#64 120#64 (by decide),
        hAddOff first 64#64 60#64 124#64 (by decide),
        hAddOff buff 64#64 8#64 72#64 (by decide), hAddOff buff 64#64 16#64 80#64 (by decide),
        hAddOff buff 64#64 24#64 88#64 (by decide), hAddOff buff 64#64 32#64 96#64 (by decide),
        hAddOff buff 64#64 40#64 104#64 (by decide), hAddOff buff 64#64 48#64 112#64 (by decide),
        hAddOff buff 64#64 56#64 120#64 (by decide), hAddOff buff 64#64 60#64 124#64 (by decide)]
      unfold ptsToU64 ptsToU32; sep_perm
    · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hPair1)) ?_
      refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
        W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first 2 ∗
          Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem)) ?_
      exact sepImp_elim (Entails.refl _)
  · -- `lt e1 e0 = true`: `blk 5 -> 32 -> 49`, output `[e1, e0]`
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 64#64 + 8#64 = 72#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 88#64 + 8#64 = 96#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 104#64 + 8#64 = 112#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 24#64 + 8#64 = 32#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r first (by decide : 40#64 + 8#64 = 48#64)]
    prog_steps_block
    prog_steps_block
    refine Entails.trans ?_ (blk49_bupd_ok hPost buff 1#64)
    have hArr : Movable64Sp3At buff e1 ∗ Movable64Sp3At (buff + 64#64) e0 =
        Movable64Sp3Array buff (stableSort lt [e0, e1]) := by
      rw [stableSort_pair_eq, hLt]; simp [Movable64Sp3Array, sepConj_emp]
    refine Entails.trans (Entails.of_eq (Q := GuardStack ab buff 1#64 ∗
        ((Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3At (first + 64#64) e1.movedFrom) ∗
         Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem ∗ W)) ?_)
      (sepConj_mono_right _ (sepImp_intro ?_))
    · rw [← hArr]
      simp only [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, val_encodeLE_w128_eq,
        ptsTo_leBytes128_zero first,
        ptsTo_leBytes128_zero_off first (by decide : 24#64 + 8#64 = 32#64),
        ptsTo_leBytes128_zero_off first (by decide : 40#64 + 8#64 = 48#64),
        ptsTo_leBytes128_zero_off first (by decide : 64#64 + 8#64 = 72#64),
        ptsTo_leBytes128_zero_off first (by decide : 88#64 + 8#64 = 96#64),
        ptsTo_leBytes128_zero_off first (by decide : 104#64 + 8#64 = 112#64)]
      unfold GuardStack Movable64Sp3At Movable64Sp3Val.movedFrom
      simp only [hAddOff first 64#64 8#64 72#64 (by decide),
        hAddOff first 64#64 16#64 80#64 (by decide), hAddOff first 64#64 24#64 88#64 (by decide),
        hAddOff first 64#64 32#64 96#64 (by decide), hAddOff first 64#64 40#64 104#64 (by decide),
        hAddOff first 64#64 48#64 112#64 (by decide), hAddOff first 64#64 56#64 120#64 (by decide),
        hAddOff first 64#64 60#64 124#64 (by decide),
        hAddOff buff 64#64 8#64 72#64 (by decide), hAddOff buff 64#64 16#64 80#64 (by decide),
        hAddOff buff 64#64 24#64 88#64 (by decide), hAddOff buff 64#64 32#64 96#64 (by decide),
        hAddOff buff 64#64 40#64 104#64 (by decide), hAddOff buff 64#64 48#64 112#64 (by decide),
        hAddOff buff 64#64 56#64 120#64 (by decide), hAddOff buff 64#64 60#64 124#64 (by decide)]
      unfold ptsToU64 ptsToU32; sep_perm
    · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hPair1)) ?_
      refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
        W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first 2 ∗
          Movable64Sp3Array buff (stableSort lt [e0, e1]) ∗ cmpMem)) ?_
      exact sepImp_elim (Entails.refl _)

end VerifiedLibraries.Libcxx.Sort

end
