/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Sep.Tree
public meta import Lean
public meta import ProofLib.Core.Sep.Tree

/-!
# Compact Reflected Indexed Spatial Trees & Bitmask Verifier (`ProofLib.Core.Sep.IdxTree`)

- **Layer / Role**: Untrusted separation-logic proof automation (`ProofLib:Proof`, zero ISA-specific
  imports, strictly 0-TCB, standard axioms only).
- **Purpose**: Provides `SepIdxTree` (shape-mirroring indexed syntax tree with fused `cons` spine
  whose `eval` reduces by `rfl` to the original `∗`-expression without flatten/unflatten proofs),
  `SepEnv` (`O(log n)` LSB-indexed trie with flat `pair`/`quad`/`oct` leaves storing each atom once),
  `SepEnvPers` (`O(k)` witness for the `k` actually-duplicated persistent atoms), `SepEnvEq`
  (`O(k log n)` witness for non-`rfl` atom rewrites), and zero-`brecOn` native-GMP `Nat` bitmask
  permutation/entailment soundness theorems over any `SepAlgebra`.
-/

set_option autoImplicit false

public section

namespace AtomSep

/-- Indexed binary tree mirroring the exact syntactic shape of a separating conjunction so
    `SepIdxTree.eval` reduces definitionally (`rfl`) to the original `∗`-expression.
    `cons i r` fuses `node (leaf i) r` to halve recursion depth and shrink right-associated chains. -/
inductive SepIdxTree : Type where
  | emp : SepIdxTree
  | leaf (i : Nat) : SepIdxTree
  | cons (i : Nat) (r : SepIdxTree) : SepIdxTree
  | node (l r : SepIdxTree) : SepIdxTree
  deriving Inhabited, BEq

/-- LSB-indexed trie mapping `Nat` indices to spatial atoms in `O(log n)` kernel steps with
    flat `pair`/`quad`/`oct` leaves (0 recursion for `n ≤ 8`, ≤ 4 steps for `n ≤ 64`). -/
inductive SepEnv (P : Type) : Type where
  | empty : SepEnv P
  | leaf (p : P) : SepEnv P
  | pair (p0 p1 : P) : SepEnv P
  | quad (p0 p1 p2 p3 : P) : SepEnv P
  | oct (p0 p1 p2 p3 p4 p5 p6 p7 : P) : SepEnv P
  | node (l r : SepEnv P) : SepEnv P
  deriving Inhabited

/-- Look up index `i` in `SepEnv P` using direct `@SepEnv.rec` + `Nat.casesOn` (zero `brecOn`).
    Declared `abbrev` (`ReducibilityHints.abbrev` in the kernel, unlike `@[reducible] def` which
    still gets `regular 9`) so kernel `lazy_delta_reduction` ALWAYS unfolds `SepEnv.get` BEFORE
    any user-defined `SepProp` predicate (`u64ArraySep`, `edwardsOptPost`, `ptsTo`, etc.). -/
noncomputable abbrev SepEnv.get {P : Type} (emp : P) (e : SepEnv P) : Nat → P :=
  @SepEnv.rec P (fun _ => Nat → P)
    (fun _ => emp)
    (fun p _ => p)
    (fun p0 p1 i => Nat.casesOn (Nat.land i 1) p0 (fun _ => p1))
    (fun p0 p1 p2 p3 i =>
      Nat.casesOn (Nat.land i 2)
        (Nat.casesOn (Nat.land i 1) p0 (fun _ => p1))
        (fun _ => Nat.casesOn (Nat.land i 1) p2 (fun _ => p3)))
    (fun p0 p1 p2 p3 p4 p5 p6 p7 i =>
      Nat.casesOn (Nat.land i 4)
        (Nat.casesOn (Nat.land i 2)
          (Nat.casesOn (Nat.land i 1) p0 (fun _ => p1))
          (fun _ => Nat.casesOn (Nat.land i 1) p2 (fun _ => p3)))
        (fun _ => Nat.casesOn (Nat.land i 2)
          (Nat.casesOn (Nat.land i 1) p4 (fun _ => p5))
          (fun _ => Nat.casesOn (Nat.land i 1) p6 (fun _ => p7))))
    (fun _ _ ihl ihr i =>
      Nat.casesOn (Nat.land i 1) (ihl (Nat.shiftRight i 1)) (fun _ => ihr (Nat.shiftRight i 1)))
    e

/-- Evaluate a `SepIdxTree` directly to its `∗`-expression using direct `@SepIdxTree.rec`
    (zero `brecOn`; definitionally equal by `rfl` when the tree mirrors `emp` / `∗`).
    Declared `abbrev` (`ReducibilityHints.abbrev` in the kernel) so kernel `lazy_delta_reduction`
    always unfolds `SepIdxTree.eval` BEFORE any user-defined `SepProp` predicate. -/
noncomputable abbrev SepIdxTree.eval {P : Type} (emp : P) (sepConj : P → P → P)
    (env : SepEnv P) (t : SepIdxTree) : P :=
  @SepIdxTree.rec (fun _ => P)
    emp
    (env.get emp)
    (fun i _ ihr => sepConj (env.get emp i) ihr)
    (fun _ _ ihl ihr => sepConj ihl ihr)
    t

/-- Compact `O(k)` witness that every bit set in `mask` indexes a persistent atom in `env`. -/
inductive SepEnvPers (A : SepAlgebra) (env : SepEnv A.Prop_) : Nat → Prop where
  | zero : SepEnvPers A env 0
  | cons (i rest : Nat) (hp : A.Persistent (env.get A.emp i))
      (hrest : SepEnvPers A env rest) :
      SepEnvPers A env (Nat.lor (Nat.shiftLeft 1 i) rest)

/-- Structural equality witness between two `SepEnv`s (`O(k log n)` size for `k` changed leaves,
    with `refl` collapsing every unchanged subtree—including `pair`/`quad`/`oct`—in 1 node). -/
inductive SepEnvEq {P : Type} : SepEnv P → SepEnv P → Prop where
  | refl (e : SepEnv P) : SepEnvEq e e
  | leaf {p q : P} (h : p = q) : SepEnvEq (.leaf p) (.leaf q)
  | node {l1 l2 r1 r2 : SepEnv P} (hl : SepEnvEq l1 l2) (hr : SepEnvEq r1 r2) :
      SepEnvEq (.node l1 r1) (.node l2 r2)

theorem SepEnvEq.to_eq {P : Type} {e1 e2 : SepEnv P} (h : SepEnvEq e1 e2) : e1 = e2 := by
  induction h with
  | refl _ => rfl
  | leaf h => rw [h]
  | node _ _ ihl ihr => rw [ihl, ihr]

namespace SepIdxTree

/-- Accumulate distinct leaf bits of `t` into `acc` using direct `@SepIdxTree.rec` + `Nat.casesOn`
    (zero `brecOn`, zero intermediate `Option.some` allocations along `cons` spines). -/
@[expose] noncomputable def treeMask (t : SepIdxTree) : Nat → Option Nat :=
  @SepIdxTree.rec (fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun i acc =>
      let b := Nat.shiftLeft 1 i
      Nat.casesOn (Nat.land acc b) (some (Nat.lor acc b)) (fun _ => none))
    (fun i _ ihr acc =>
      let b := Nat.shiftLeft 1 i
      Nat.casesOn (Nat.land acc b) (ihr (Nat.lor acc b)) (fun _ => none))
    (fun _ _ ihl ihr acc =>
      @Option.casesOn Nat (fun _ => Option Nat) (ihl acc) none ihr)
    t

/-- Bitwise OR of `1 <<< i` over all leaves `i` in `t` using direct `@SepIdxTree.rec`
    (zero `brecOn`; used for affine LHS). -/
@[expose] noncomputable def orMask (t : SepIdxTree) : Nat → Nat :=
  @SepIdxTree.rec (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun i acc => Nat.lor acc (Nat.shiftLeft 1 i))
    (fun i _ ihr acc => ihr (Nat.lor acc (Nat.shiftLeft 1 i)))
    (fun _ _ ihl ihr acc => ihr (ihl acc))
    t

/-- Traverse `t` using direct `@SepIdxTree.rec`, returning `(seen, dup)` where bit `i` is in
    `seen` iff `i` appears ≥ 1 time and in `dup` iff `i` appears ≥ 2 times (zero intermediate
    `Prod.mk` allocations along `cons` spines). -/
@[expose] noncomputable def scanMask (t : SepIdxTree) : Nat → Nat → Nat × Nat :=
  @SepIdxTree.rec (fun _ => Nat → Nat → Nat × Nat)
    (fun seen dup => (seen, dup))
    (fun i seen dup =>
      let b := Nat.shiftLeft 1 i
      (Nat.lor seen b, Nat.lor dup (Nat.land seen b)))
    (fun i _ ihr seen dup =>
      let b := Nat.shiftLeft 1 i
      ihr (Nat.lor seen b) (Nat.lor dup (Nat.land seen b)))
    (fun _ _ ihl ihr seen dup =>
      @Prod.casesOn Nat Nat (fun _ => Nat × Nat) (ihl seen dup) ihr)
    t

@[expose] def maskSubset (sub sup : Nat) : Bool :=
  Nat.beq (Nat.lor sub sup) sup

/-- Check linear permutation equality: `tL` and `tR` have identical duplicate-free leaf sets. -/
@[expose] noncomputable def checkEq (tL tR : SepIdxTree) : Bool :=
  @Option.casesOn Nat (fun _ => Bool) (tL.treeMask 0) false fun mL =>
    @Option.casesOn Nat (fun _ => Bool) (tR.treeMask 0) false fun mR =>
      Nat.beq mL mR

/-- Check persistent-aware permutation equality: `tL` and `tR` have the same leaf set and every
    duplicated leaf on either side is marked in `persMask`. -/
@[expose] noncomputable def checkEqPers (tL tR : SepIdxTree) (persMask : Nat) : Bool :=
  @Prod.casesOn Nat Nat (fun _ => Bool) (tL.scanMask 0 0) fun sL dL =>
    @Prod.casesOn Nat Nat (fun _ => Bool) (tR.scanMask 0 0) fun sR dR =>
      Bool.and (Bool.and (Nat.beq sL sR) (maskSubset dL persMask)) (maskSubset dR persMask)

/-- Check linear affine entailment: `tR` is duplicate-free and every leaf of `tR` appears in `tL`. -/
@[expose] noncomputable def checkEntailsLinear (tL tR : SepIdxTree) : Bool :=
  @Option.casesOn Nat (fun _ => Bool) (tR.treeMask 0) false fun mR =>
    maskSubset mR (tL.orMask 0)

/-- Check persistent-aware affine entailment: every leaf of `tR` appears in `tL` and every
    duplicated leaf of `tR` is marked in `persMask`. -/
@[expose] noncomputable def checkEntailsPers (tL tR : SepIdxTree) (persMask : Nat) : Bool :=
  @Prod.casesOn Nat Nat (fun _ => Bool) (tR.scanMask 0 0) fun sR dR =>
    Bool.and (maskSubset sR (tL.orMask 0)) (maskSubset dR persMask)

/-! ### Bitmask Semantics & Soundness Proofs (Private) -/

private def maxIdx : SepIdxTree → Nat
  | .emp => 0
  | .leaf i => i + 1
  | .cons i r => Nat.max (i + 1) r.maxIdx
  | .node l r => Nat.max l.maxIdx r.maxIdx

private def maskSepUpTo (A : SepAlgebra) (f : Nat → A.Prop_) (m : Nat) : Nat → A.Prop_
  | 0 => A.emp
  | k + 1 =>
    if Nat.testBit m k then
      A.sepConj (f k) (maskSepUpTo A f m k)
    else
      maskSepUpTo A f m k

private theorem maskSepUpTo_zero (A : SepAlgebra) (f : Nat → A.Prop_) (k : Nat) :
    maskSepUpTo A f 0 k = A.emp := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [maskSepUpTo]
    simp [ih]

private theorem maskSepUpTo_congr (A : SepAlgebra) (f : Nat → A.Prop_) (m1 m2 k : Nat)
    (h : ∀ j < k, Nat.testBit m1 j = Nat.testBit m2 j) :
    maskSepUpTo A f m1 k = maskSepUpTo A f m2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [maskSepUpTo]
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem testBit_lor (a b j : Nat) :
    Nat.testBit (Nat.lor a b) j = (Nat.testBit a j || Nat.testBit b j) :=
  Nat.testBit_or a b j

private theorem testBit_land (a b j : Nat) :
    Nat.testBit (Nat.land a b) j = (Nat.testBit a j && Nat.testBit b j) :=
  Nat.testBit_and a b j

private theorem testBit_one_shiftLeft (i j : Nat) :
    Nat.testBit (Nat.shiftLeft 1 i) j = decide (j = i) := by
  change (1 <<< i).testBit j = decide (j = i)
  rw [Nat.testBit_shiftLeft]
  by_cases h : j = i
  · subst h
    simp
  · by_cases hge : i ≤ j
    · have hne : j - i ≠ 0 := by omega
      have hdiv : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hne)
      have htb : Nat.testBit 1 (j - i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rfl
      simp [h, htb]
    · simp [h, hge]

private theorem testBit_lor_shiftLeft (m i j : Nat) :
    Nat.testBit (Nat.lor m (Nat.shiftLeft 1 i)) j = (Nat.testBit m j || decide (j = i)) := by
  rw [testBit_lor, testBit_one_shiftLeft]

private theorem land_shiftLeft_eq_zero_iff (m i : Nat) :
    Nat.land m (Nat.shiftLeft 1 i) = 0 ↔ Nat.testBit m i = false := by
  constructor
  · intro h
    have ht := congrArg (fun x => Nat.testBit x i) h
    rw [testBit_land, testBit_one_shiftLeft] at ht
    simpa using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_land, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hji]

private theorem lor_shiftLeft_eq_self {m i : Nat} (h : Nat.testBit m i = true) :
    Nat.lor m (Nat.shiftLeft 1 i) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_lor_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [h]
  · simp [hji]

private theorem maskSubset_iff (sub sup : Nat) :
    maskSubset sub sup = true ↔ ∀ j, Nat.testBit sub j = true → Nat.testBit sup j = true := by
  dsimp only [maskSubset]
  rw [Nat.beq_eq]
  constructor
  · intro h j hj
    have ht := congrArg (fun x => Nat.testBit x j) h
    rw [testBit_lor, hj] at ht
    simpa using ht.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_lor]
    cases hsub : Nat.testBit sub j
    · simp
    · simp [h j hsub]

private theorem maskSepUpTo_setBit (A : SepAlgebra) (f : Nat → A.Prop_) (m i k : Nat)
    (hik : i < k) (hclear : Nat.testBit m i = false) :
    maskSepUpTo A f (Nat.lor m (Nat.shiftLeft 1 i)) k = A.sepConj (f i) (maskSepUpTo A f m k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [maskSepUpTo]
    rw [testBit_lor_shiftLeft]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, Bool.or_true, ↓reduceIte, hclear, Bool.false_eq_true]
      congr 1
      apply maskSepUpTo_congr
      intro j hj
      rw [testBit_lor_shiftLeft]
      have hne : j ≠ k := by omega
      simp [hne]
    · have hik' : i < k := by omega
      simp only [hki, decide_false, Bool.or_false]
      cases hmk : Nat.testBit m k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hik'
      · simp only [↓reduceIte]
        rw [ih hik', A.sepConj_left_comm]

private theorem maskSepUpTo_dupBit (A : SepAlgebra) (f : Nat → A.Prop_) (m i k : Nat)
    (hik : i < k) (hset : Nat.testBit m i = true) (hp : A.Persistent (f i)) :
    maskSepUpTo A f m k = A.sepConj (f i) (maskSepUpTo A f m k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [maskSepUpTo]
    by_cases hki : k = i
    · subst hki
      simp only [hset, ↓reduceIte]
      exact A.pers_dup_left (f k) (maskSepUpTo A f m k) hp
    · have hik' : i < k := by omega
      cases hmk : Nat.testBit m k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hik'
      · simp only [↓reduceIte]
        conv => lhs; rw [ih hik']
        exact A.sepConj_left_comm (f k) (f i) (maskSepUpTo A f m k)

private theorem maskSepUpTo_mono (A : SepAlgebra) (f : Nat → A.Prop_) (m1 m2 k : Nat)
    (hsub : ∀ j < k, Nat.testBit m2 j = true → Nat.testBit m1 j = true) :
    A.Entails (maskSepUpTo A f m1 k) (maskSepUpTo A f m2 k) := by
  induction k with
  | zero => exact A.entails_refl A.emp
  | succ k ih =>
    dsimp only [maskSepUpTo]
    have ih' := ih (fun j hj => hsub j (Nat.lt_succ_of_lt hj))
    cases h2 : Nat.testBit m2 k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : Nat.testBit m1 k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'
      · simp only [↓reduceIte]
        rw [A.sepConj_comm]
        exact A.entails_trans (A.sepConj_elim_left (maskSepUpTo A f m1 k) (f k)) ih'
    · have h1 : Nat.testBit m1 k = true := hsub k (Nat.lt_succ_self k) h2
      simp only [h1, ↓reduceIte]
      exact A.sepConj_mono_right (f k) ih'

private theorem sepEnvPers_testBit {A : SepAlgebra} {env : SepEnv A.Prop_} {m : Nat}
    (h : SepEnvPers A env m) :
    ∀ j, Nat.testBit m j = true → A.Persistent (env.get A.emp j) := by
  induction h with
  | zero => intro j hj; simp at hj
  | cons i rest hp _ ih =>
    intro j hj
    rw [testBit_lor, testBit_one_shiftLeft, Bool.or_eq_true] at hj
    cases hj with
    | inl hji =>
      have heq : j = i := of_decide_eq_true hji
      subst heq
      exact hp
    | inr hrest => exact ih j hrest

private theorem treeMask_sound (A : SepAlgebra) (env : SepEnv A.Prop_) (t : SepIdxTree)
    (acc out k : Nat) (hk : t.maxIdx ≤ k) (h : t.treeMask acc = some out) :
    A.sepConj (t.eval A.emp A.sepConj env) (maskSepUpTo A (env.get A.emp) acc k) =
      maskSepUpTo A (env.get A.emp) out k := by
  induction t generalizing acc out with
  | emp =>
    change some acc = some out at h
    cases h
    change A.sepConj A.emp (maskSepUpTo A (env.get A.emp) acc k) =
      maskSepUpTo A (env.get A.emp) acc k
    exact A.emp_sepConj _
  | leaf i =>
    dsimp only [maxIdx] at hk
    change Nat.casesOn (Nat.land acc (Nat.shiftLeft 1 i))
        (some (Nat.lor acc (Nat.shiftLeft 1 i))) (fun _ => none) = some out at h
    cases hland : Nat.land acc (Nat.shiftLeft 1 i) with
    | zero =>
      rw [hland] at h
      cases h
      have hclear : Nat.testBit acc i = false := (land_shiftLeft_eq_zero_iff acc i).mp hland
      change A.sepConj (env.get A.emp i) (maskSepUpTo A (env.get A.emp) acc k) =
        maskSepUpTo A (env.get A.emp) (Nat.lor acc (Nat.shiftLeft 1 i)) k
      exact (maskSepUpTo_setBit A (env.get A.emp) acc i k (by omega) hclear).symm
    | succ _ =>
      rw [hland] at h
      cases h
  | cons i r ihr =>
    dsimp only [maxIdx] at hk
    change Nat.casesOn (Nat.land acc (Nat.shiftLeft 1 i))
        (r.treeMask (Nat.lor acc (Nat.shiftLeft 1 i))) (fun _ => none) = some out at h
    cases hland : Nat.land acc (Nat.shiftLeft 1 i) with
    | zero =>
      rw [hland] at h
      have hclear : Nat.testBit acc i = false := (land_shiftLeft_eq_zero_iff acc i).mp hland
      have hi : i < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans (Nat.le_max_left _ _) hk)
      have hR := ihr (Nat.lor acc (Nat.shiftLeft 1 i)) out (Nat.le_trans (Nat.le_max_right _ _) hk) h
      have hL := (maskSepUpTo_setBit A (env.get A.emp) acc i k hi hclear).symm
      change A.sepConj (A.sepConj (env.get A.emp i) (r.eval A.emp A.sepConj env))
        (maskSepUpTo A (env.get A.emp) acc k) = maskSepUpTo A (env.get A.emp) out k
      rw [A.sepConj_comm (env.get A.emp i) (r.eval A.emp A.sepConj env), A.sepConj_assoc, hL, hR]
    | succ _ =>
      rw [hland] at h
      cases h
  | node l r ihl ihr =>
    dsimp only [maxIdx] at hk
    change @Option.casesOn Nat (fun _ => Option Nat) (l.treeMask acc) none r.treeMask = some out at h
    cases hl : l.treeMask acc with
    | none => rw [hl] at h; cases h
    | some mid =>
      rw [hl] at h
      have hL := ihl acc mid (Nat.le_trans (Nat.le_max_left _ _) hk) hl
      have hR := ihr mid out (Nat.le_trans (Nat.le_max_right _ _) hk) h
      change A.sepConj (A.sepConj (l.eval A.emp A.sepConj env) (r.eval A.emp A.sepConj env))
        (maskSepUpTo A (env.get A.emp) acc k) = maskSepUpTo A (env.get A.emp) out k
      rw [A.sepConj_comm (l.eval A.emp A.sepConj env) (r.eval A.emp A.sepConj env),
          A.sepConj_assoc, hL, hR]

private theorem orMask_sound (A : SepAlgebra) (env : SepEnv A.Prop_) (t : SepIdxTree)
    (acc k : Nat) (hk : t.maxIdx ≤ k) :
    A.Entails (A.sepConj (t.eval A.emp A.sepConj env) (maskSepUpTo A (env.get A.emp) acc k))
      (maskSepUpTo A (env.get A.emp) (t.orMask acc) k) := by
  induction t generalizing acc with
  | emp =>
    change A.Entails (A.sepConj A.emp (maskSepUpTo A (env.get A.emp) acc k))
      (maskSepUpTo A (env.get A.emp) acc k)
    rw [A.emp_sepConj]
    exact A.entails_refl _
  | leaf i =>
    dsimp only [maxIdx] at hk
    change A.Entails (A.sepConj (env.get A.emp i) (maskSepUpTo A (env.get A.emp) acc k))
      (maskSepUpTo A (env.get A.emp) (Nat.lor acc (Nat.shiftLeft 1 i)) k)
    cases htb : Nat.testBit acc i
    · rw [maskSepUpTo_setBit A (env.get A.emp) acc i k (by omega) htb]
      exact A.entails_refl _
    · rw [lor_shiftLeft_eq_self htb, A.sepConj_comm]
      exact A.sepConj_elim_left _ _
  | cons i r ihr =>
    dsimp only [maxIdx] at hk
    have hi : i < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans (Nat.le_max_left _ _) hk)
    change A.Entails
      (A.sepConj (A.sepConj (env.get A.emp i) (r.eval A.emp A.sepConj env))
        (maskSepUpTo A (env.get A.emp) acc k))
      (maskSepUpTo A (env.get A.emp) (r.orMask (Nat.lor acc (Nat.shiftLeft 1 i))) k)
    rw [A.sepConj_comm (env.get A.emp i) (r.eval A.emp A.sepConj env), A.sepConj_assoc]
    have hL : A.Entails (A.sepConj (env.get A.emp i) (maskSepUpTo A (env.get A.emp) acc k))
        (maskSepUpTo A (env.get A.emp) (Nat.lor acc (Nat.shiftLeft 1 i)) k) := by
      cases htb : Nat.testBit acc i
      · rw [maskSepUpTo_setBit A (env.get A.emp) acc i k hi htb]
        exact A.entails_refl _
      · rw [lor_shiftLeft_eq_self htb, A.sepConj_comm]
        exact A.sepConj_elim_left _ _
    exact A.entails_trans
      (A.sepConj_mono_right (r.eval A.emp A.sepConj env) hL)
      (ihr (Nat.lor acc (Nat.shiftLeft 1 i)) (Nat.le_trans (Nat.le_max_right _ _) hk))
  | node l r ihl ihr =>
    dsimp only [maxIdx] at hk
    change A.Entails
      (A.sepConj (A.sepConj (l.eval A.emp A.sepConj env) (r.eval A.emp A.sepConj env))
        (maskSepUpTo A (env.get A.emp) acc k))
      (maskSepUpTo A (env.get A.emp) (r.orMask (l.orMask acc)) k)
    rw [A.sepConj_comm (l.eval A.emp A.sepConj env) (r.eval A.emp A.sepConj env),
        A.sepConj_assoc]
    exact A.entails_trans
      (A.sepConj_mono_right (r.eval A.emp A.sepConj env) (ihl acc (Nat.le_trans (Nat.le_max_left _ _) hk)))
      (ihr (l.orMask acc) (Nat.le_trans (Nat.le_max_right _ _) hk))

private theorem scanMask_dup_mono (t : SepIdxTree) (seen dup j : Nat)
    (hj : Nat.testBit dup j = true) :
    Nat.testBit (t.scanMask seen dup).2 j = true := by
  induction t generalizing seen dup with
  | emp => exact hj
  | leaf i =>
    change Nat.testBit (Nat.lor dup (Nat.land seen (Nat.shiftLeft 1 i))) j = true
    rw [testBit_lor, hj]
    rfl
  | cons i r ihr =>
    change Nat.testBit (r.scanMask (Nat.lor seen (Nat.shiftLeft 1 i))
      (Nat.lor dup (Nat.land seen (Nat.shiftLeft 1 i)))).2 j = true
    apply ihr
    rw [testBit_lor, hj]
    rfl
  | node l r ihl ihr =>
    change Nat.testBit (@Prod.casesOn Nat Nat (fun _ => Nat × Nat) (l.scanMask seen dup) r.scanMask).2 j = true
    cases hl : l.scanMask seen dup with
    | mk s1 d1 =>
      have hd1 : Nat.testBit d1 j = true := by
        have := ihl seen dup hj
        rw [hl] at this
        exact this
      exact ihr s1 d1 hd1

private theorem scanMask_sound (A : SepAlgebra) (env : SepEnv A.Prop_) (persMask : Nat)
    (hPers : ∀ i, Nat.testBit persMask i = true → A.Persistent (env.get A.emp i))
    (t : SepIdxTree) (seen dup k : Nat) (hk : t.maxIdx ≤ k)
    (hDup : ∀ i, Nat.testBit (t.scanMask seen dup).2 i = true → Nat.testBit persMask i = true) :
    A.sepConj (t.eval A.emp A.sepConj env) (maskSepUpTo A (env.get A.emp) seen k) =
      maskSepUpTo A (env.get A.emp) (t.scanMask seen dup).1 k := by
  induction t generalizing seen dup with
  | emp =>
    change A.sepConj A.emp (maskSepUpTo A (env.get A.emp) seen k) =
      maskSepUpTo A (env.get A.emp) seen k
    exact A.emp_sepConj _
  | leaf i =>
    dsimp only [maxIdx] at hk
    change ∀ x, Nat.testBit (Nat.lor dup (Nat.land seen (Nat.shiftLeft 1 i))) x = true →
      Nat.testBit persMask x = true at hDup
    change A.sepConj (env.get A.emp i) (maskSepUpTo A (env.get A.emp) seen k) =
      maskSepUpTo A (env.get A.emp) (Nat.lor seen (Nat.shiftLeft 1 i)) k
    cases htb : Nat.testBit seen i
    · exact (maskSepUpTo_setBit A (env.get A.emp) seen i k (by omega) htb).symm
    · have hdupBit : Nat.testBit (Nat.lor dup (Nat.land seen (Nat.shiftLeft 1 i))) i = true := by
        rw [testBit_lor, testBit_land, testBit_one_shiftLeft, htb]
        simp
      have hp : A.Persistent (env.get A.emp i) := hPers i (hDup i hdupBit)
      rw [lor_shiftLeft_eq_self htb]
      exact (maskSepUpTo_dupBit A (env.get A.emp) seen i k (by omega) htb hp).symm
  | cons i r ihr =>
    dsimp only [maxIdx] at hk
    have hi : i < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans (Nat.le_max_left _ _) hk)
    let seen1 := Nat.lor seen (Nat.shiftLeft 1 i)
    let dup1 := Nat.lor dup (Nat.land seen (Nat.shiftLeft 1 i))
    change ∀ x, Nat.testBit (r.scanMask seen1 dup1).2 x = true → Nat.testBit persMask x = true at hDup
    change A.sepConj (A.sepConj (env.get A.emp i) (r.eval A.emp A.sepConj env))
        (maskSepUpTo A (env.get A.emp) seen k) =
      maskSepUpTo A (env.get A.emp) (r.scanMask seen1 dup1).1 k
    have hL : A.sepConj (env.get A.emp i) (maskSepUpTo A (env.get A.emp) seen k) =
        maskSepUpTo A (env.get A.emp) seen1 k := by
      dsimp only [seen1]
      cases htb : Nat.testBit seen i
      · exact (maskSepUpTo_setBit A (env.get A.emp) seen i k hi htb).symm
      · have hdup1 : Nat.testBit dup1 i = true := by
          dsimp only [dup1]
          rw [testBit_lor, testBit_land, testBit_one_shiftLeft, htb]
          simp
        have hp : A.Persistent (env.get A.emp i) :=
          hPers i (hDup i (scanMask_dup_mono r seen1 dup1 i hdup1))
        rw [lor_shiftLeft_eq_self htb]
        exact (maskSepUpTo_dupBit A (env.get A.emp) seen i k hi htb hp).symm
    have hR := ihr seen1 dup1 (Nat.le_trans (Nat.le_max_right _ _) hk) hDup
    rw [A.sepConj_comm (env.get A.emp i) (r.eval A.emp A.sepConj env), A.sepConj_assoc, hL, hR]
  | node l r ihl ihr =>
    dsimp only [maxIdx] at hk
    change ∀ x, Nat.testBit (@Prod.casesOn Nat Nat (fun _ => Nat × Nat) (l.scanMask seen dup) r.scanMask).2 x = true →
      Nat.testBit persMask x = true at hDup
    change A.sepConj (A.sepConj (l.eval A.emp A.sepConj env) (r.eval A.emp A.sepConj env))
        (maskSepUpTo A (env.get A.emp) seen k) =
      maskSepUpTo A (env.get A.emp)
        (@Prod.casesOn Nat Nat (fun _ => Nat × Nat) (l.scanMask seen dup) r.scanMask).1 k
    cases hl : l.scanMask seen dup with
    | mk s1 d1 =>
      rw [hl] at hDup
      have hDupL : ∀ x, Nat.testBit (l.scanMask seen dup).2 x = true → Nat.testBit persMask x = true := by
        intro x hx
        rw [hl] at hx
        exact hDup x (scanMask_dup_mono r s1 d1 x hx)
      have hL := ihl seen dup (Nat.le_trans (Nat.le_max_left _ _) hk) hDupL
      rw [hl] at hL
      have hR := ihr s1 d1 (Nat.le_trans (Nat.le_max_right _ _) hk) hDup
      rw [A.sepConj_comm (l.eval A.emp A.sepConj env) (r.eval A.emp A.sepConj env),
          A.sepConj_assoc, hL, hR]

/-! ### Exported Public Soundness Theorems -/

/-- Linear permutation equality from `checkEq tL tR = true`. -/
theorem eval_eq_of_check (A : SepAlgebra) (env : SepEnv A.Prop_) (tL tR : SepIdxTree)
    (h : checkEq tL tR = true) :
    tL.eval A.emp A.sepConj env = tR.eval A.emp A.sepConj env := by
  dsimp only [checkEq] at h
  cases hL : tL.treeMask 0 with
  | none => rw [hL] at h; cases h
  | some mL =>
    cases hR : tR.treeMask 0 with
    | none => rw [hL, hR] at h; cases h
    | some mR =>
      rw [hL, hR] at h
      have hmEq : mL = mR := Nat.beq_eq.mp h
      subst hmEq
      let k := Nat.max tL.maxIdx tR.maxIdx
      have eL := treeMask_sound A env tL 0 mL k (Nat.le_max_left _ _) hL
      have eR := treeMask_sound A env tR 0 mL k (Nat.le_max_right _ _) hR
      rw [maskSepUpTo_zero, A.sepConj_emp] at eL eR
      exact eL.trans eR.symm

/-- Linear permutation equality with `SepEnvEq` for non-`rfl` atom rewrites. -/
theorem eval_eq_of_check_envEq (A : SepAlgebra) (envL envR : SepEnv A.Prop_) (tL tR : SepIdxTree)
    (hEnv : SepEnvEq envL envR) (h : checkEq tL tR = true) :
    tL.eval A.emp A.sepConj envL = tR.eval A.emp A.sepConj envR := by
  cases hEnv.to_eq
  exact eval_eq_of_check A envL tL tR h

/-- Persistent-aware permutation equality from `checkEqPers tL tR persMask = true`. -/
theorem eval_eq_of_checkPers (A : SepAlgebra) (env : SepEnv A.Prop_) (tL tR : SepIdxTree)
    (persMask : Nat) (hPers : SepEnvPers A env persMask)
    (h : checkEqPers tL tR persMask = true) :
    tL.eval A.emp A.sepConj env = tR.eval A.emp A.sepConj env := by
  dsimp only [checkEqPers] at h
  cases hL : tL.scanMask 0 0 with
  | mk sL dL =>
    cases hR : tR.scanMask 0 0 with
    | mk sR dR =>
      rw [hL, hR] at h
      have h1 := Bool.and_eq_true_iff.mp h
      have h2 := Bool.and_eq_true_iff.mp h1.1
      have hsEq : sL = sR := Nat.beq_eq.mp h2.1
      have hdL : ∀ j, Nat.testBit (tL.scanMask 0 0).2 j = true → Nat.testBit persMask j = true := by
        rw [hL]; exact (maskSubset_iff _ _).mp h2.2
      have hdR : ∀ j, Nat.testBit (tR.scanMask 0 0).2 j = true → Nat.testBit persMask j = true := by
        rw [hR]; exact (maskSubset_iff _ _).mp h1.2
      have hpFn := sepEnvPers_testBit hPers
      let k := Nat.max tL.maxIdx tR.maxIdx
      have eL := scanMask_sound A env persMask hpFn tL 0 0 k (Nat.le_max_left _ _) hdL
      have eR := scanMask_sound A env persMask hpFn tR 0 0 k (Nat.le_max_right _ _) hdR
      rw [maskSepUpTo_zero, A.sepConj_emp, hL] at eL
      rw [maskSepUpTo_zero, A.sepConj_emp, hR] at eR
      rw [eL, eR, hsEq]

/-- Persistent-aware permutation equality with `SepEnvEq`. -/
theorem eval_eq_of_checkPers_envEq (A : SepAlgebra) (envL envR : SepEnv A.Prop_) (tL tR : SepIdxTree)
    (persMask : Nat) (hEnv : SepEnvEq envL envR) (hPers : SepEnvPers A envL persMask)
    (h : checkEqPers tL tR persMask = true) :
    tL.eval A.emp A.sepConj envL = tR.eval A.emp A.sepConj envR := by
  cases hEnv.to_eq
  exact eval_eq_of_checkPers A envL tL tR persMask hPers h

/-- Linear affine entailment from `checkEntailsLinear tL tR = true`. -/
theorem eval_entails_of_checkLinear (A : SepAlgebra) (env : SepEnv A.Prop_) (tL tR : SepIdxTree)
    (h : checkEntailsLinear tL tR = true) :
    A.Entails (tL.eval A.emp A.sepConj env) (tR.eval A.emp A.sepConj env) := by
  dsimp only [checkEntailsLinear] at h
  cases hR : tR.treeMask 0 with
  | none => rw [hR] at h; cases h
  | some mR =>
    rw [hR] at h
    have hsub := (maskSubset_iff _ _).mp h
    let k := Nat.max tL.maxIdx tR.maxIdx
    have hL := orMask_sound A env tL 0 k (Nat.le_max_left _ _)
    have eR := treeMask_sound A env tR 0 mR k (Nat.le_max_right _ _) hR
    rw [maskSepUpTo_zero, A.sepConj_emp] at hL eR
    rw [eR]
    exact A.entails_trans hL (maskSepUpTo_mono A (env.get A.emp) (tL.orMask 0) mR k (fun j _ hj => hsub j hj))

/-- Linear affine entailment with `SepEnvEq`. -/
theorem eval_entails_of_checkLinear_envEq (A : SepAlgebra) (envL envR : SepEnv A.Prop_)
    (tL tR : SepIdxTree) (hEnv : SepEnvEq envL envR) (h : checkEntailsLinear tL tR = true) :
    A.Entails (tL.eval A.emp A.sepConj envL) (tR.eval A.emp A.sepConj envR) := by
  cases hEnv.to_eq
  exact eval_entails_of_checkLinear A envL tL tR h

/-- Persistent-aware affine entailment from `checkEntailsPers tL tR persMask = true`. -/
theorem eval_entails_of_checkPers (A : SepAlgebra) (env : SepEnv A.Prop_) (tL tR : SepIdxTree)
    (persMask : Nat) (hPers : SepEnvPers A env persMask)
    (h : checkEntailsPers tL tR persMask = true) :
    A.Entails (tL.eval A.emp A.sepConj env) (tR.eval A.emp A.sepConj env) := by
  dsimp only [checkEntailsPers] at h
  cases hR : tR.scanMask 0 0 with
  | mk sR dR =>
    rw [hR] at h
    have h1 := Bool.and_eq_true_iff.mp h
    have hsub := (maskSubset_iff _ _).mp h1.1
    have hdup : ∀ j, Nat.testBit (tR.scanMask 0 0).2 j = true → Nat.testBit persMask j = true := by
      rw [hR]; exact (maskSubset_iff _ _).mp h1.2
    have hpFn := sepEnvPers_testBit hPers
    let k := Nat.max tL.maxIdx tR.maxIdx
    have hL := orMask_sound A env tL 0 k (Nat.le_max_left _ _)
    have eR := scanMask_sound A env persMask hpFn tR 0 0 k (Nat.le_max_right _ _) hdup
    rw [maskSepUpTo_zero, A.sepConj_emp] at hL
    rw [maskSepUpTo_zero, A.sepConj_emp, hR] at eR
    rw [eR]
    exact A.entails_trans hL
      (maskSepUpTo_mono A (env.get A.emp) (tL.orMask 0) sR k (fun j _ hj => hsub j hj))

/-- Persistent-aware affine entailment with `SepEnvEq`. -/
theorem eval_entails_of_checkPers_envEq (A : SepAlgebra) (envL envR : SepEnv A.Prop_)
    (tL tR : SepIdxTree) (persMask : Nat) (hEnv : SepEnvEq envL envR)
    (hPers : SepEnvPers A envL persMask) (h : checkEntailsPers tL tR persMask = true) :
    A.Entails (tL.eval A.emp A.sepConj envL) (tR.eval A.emp A.sepConj envR) := by
  cases hEnv.to_eq
  exact eval_entails_of_checkPers A envL tL tR persMask hPers h

end SepIdxTree

/-! ### Minimal `sep_frame` / `sep_cancel` Pure & Residual Combinators Over `SepAlgebra` -/

namespace SepAlgebra

theorem sepIdx_extract_false (A : SepAlgebra) (lhs rest rhs : A.Prop_)
    (hL : lhs = A.sepConj (A.pure False) rest) : A.Entails lhs rhs := by
  rw [hL]; exact A.pure_false_elim rest rhs

theorem sepIdx_drop_true_lhs (A : SepAlgebra) (P Q : A.Prop_) (h : A.Entails P Q) :
    A.Entails (A.sepConj (A.pure True) P) Q := by
  rw [A.pure_true, A.emp_sepConj]; exact h

theorem sepIdx_intro_true_rhs (A : SepAlgebra) (P Q : A.Prop_) (h : A.Entails P Q) :
    A.Entails P (A.sepConj (A.pure True) Q) :=
  A.pure_sepConj_intro_left trivial h

theorem sepIdx_intro_pure_rhs (A : SepAlgebra) (φ : Prop) (P Q : A.Prop_)
    (hφ : φ) (h : A.Entails P Q) :
    A.Entails P (A.sepConj (A.pure φ) Q) :=
  A.pure_sepConj_intro_left hφ h

theorem sepIdx_intro_true_rhs_bupd (A : SepAlgebra) (P Q : A.Prop_)
    (h : A.Entails P (A.bupd Q)) :
    A.Entails P (A.bupd (A.sepConj (A.pure True) Q)) :=
  A.entails_trans h (A.bupd_mono (A.pure_sepConj_intro_left trivial (A.entails_refl Q)))

theorem sepIdx_intro_pure_rhs_bupd (A : SepAlgebra) (φ : Prop) (P Q : A.Prop_)
    (hφ : φ) (h : A.Entails P (A.bupd Q)) :
    A.Entails P (A.bupd (A.sepConj (A.pure φ) Q)) :=
  A.entails_trans h (A.bupd_mono (A.pure_sepConj_intro_left hφ (A.entails_refl Q)))

theorem sepIdx_entails_rhs_eq (A : SepAlgebra) (lhs rhs rhs' : A.Prop_)
    (hR : rhs = rhs') (h : A.Entails lhs rhs') : A.Entails lhs rhs := by
  rw [hR]; exact h

theorem sepIdx_entails_bupd_rhs_eq (A : SepAlgebra) (lhs rhs rhs' : A.Prop_)
    (hR : rhs = rhs') (h : A.Entails lhs (A.bupd rhs')) : A.Entails lhs (A.bupd rhs) := by
  rw [hR]; exact h

theorem sepIdx_finish_residual_plain (A : SepAlgebra) (lhs rhs qAct lhsRem qUnm : A.Prop_)
    (hR : rhs = A.sepConj qAct qUnm)
    (hAct : A.Entails lhs (A.sepConj qAct lhsRem))
    (hRes : A.Entails lhsRem qUnm) :
    A.Entails lhs rhs := by
  rw [hR]
  exact A.entails_trans hAct (A.sepConj_mono_right qAct hRes)

theorem sepIdx_finish_residual_bupd (A : SepAlgebra) (lhs rhs qAct lhsRem qUnm : A.Prop_)
    (hR : rhs = A.sepConj qAct qUnm)
    (hAct : A.Entails lhs (A.sepConj qAct lhsRem))
    (hRes : A.Entails lhsRem (A.bupd qUnm)) :
    A.Entails lhs (A.bupd rhs) := by
  rw [hR]
  exact A.entails_trans hAct
    (A.entails_trans (A.sepConj_mono_right qAct hRes) (A.bupd_frame_l qAct qUnm))

theorem sepIdx_extract_pure_lhs (A : SepAlgebra) (φ : Prop) (P Q : A.Prop_)
    (h : φ → A.Entails P Q) :
    A.Entails (A.sepConj (A.pure φ) P) Q :=
  A.pure_sepConj_elim_left h

end SepAlgebra

end AtomSep

end

/-! ## `MetaM` `SepIdxTree` / `SepEnv` Reflection & Proof-Term Builders -/

public meta section

namespace AtomSep.SepTacImpl

open Lean Meta

/-- Maximum number of atoms handled by `Nat`-bitmask `SepIdxTree` reflection before falling back
    to `SepTree`. (512 bits = 8 GMP limbs; covers every real spatial frame with margin.) -/
def sepIdxMaxAtoms : Nat := 512

/-- Meta-level mirror of `AtomSep.SepIdxTree` tracking exact `emp` / `∗` syntax structure. -/
inductive SepIdxMetaTree where
  | emp : SepIdxMetaTree
  | leaf (idx : Nat) : SepIdxMetaTree
  | node (l r : SepIdxMetaTree) : SepIdxMetaTree
  deriving Inhabited, BEq

private partial def mirrorSepExprAux (e : Expr) (ops : SepOpsNames) (atoms : Array Expr) :
    SepIdxMetaTree × Array Expr :=
  let c := e.cleanupAnnotations
  if c.isConstOf ops.emp then
    (.emp, atoms)
  else if c.isAppOfArity ops.sepConj 2 then
    let (lT, atoms1) := mirrorSepExprAux (c.getArg! 0) ops atoms
    let (rT, atoms2) := mirrorSepExprAux (c.getArg! 1) ops atoms1
    (.node lT rT, atoms2)
  else
    let idx := atoms.size
    (.leaf idx, atoms.push e)

/-- Mirror `e`'s exact `emp` / `∗` syntax tree into `(tree, atoms)` in `O(n)` with zero proof
    terms, assigning sequential leaf indices `0 .. atoms.size - 1` left-to-right. -/
def mirrorSepExpr (e : Expr) (ops : SepOpsNames) : SepIdxMetaTree × Array Expr :=
  mirrorSepExprAux e ops #[]

/-- Return `true` if `e` contains a `sepBig` literal along its `emp`/`∗` spine. -/
partial def hasSepBigOnSpine (e : Expr) (ops : SepOpsNames) : Bool :=
  let c := e.cleanupAnnotations
  if c.isConstOf ops.emp then
    false
  else if c.isAppOfArity ops.sepConj 2 then
    hasSepBigOnSpine (c.getArg! 0) ops || hasSepBigOnSpine (c.getArg! 1) ops
  else
    (ops.extractSepBigArg? c).isSome

/-- Remap leaf indices `j ↦ map[j]!`. -/
partial def SepIdxMetaTree.remap (t : SepIdxMetaTree) (map : Array Nat) : SepIdxMetaTree :=
  match t with
  | .emp => .emp
  | .leaf j => .leaf map[j]!
  | .node l r => .node (l.remap map) (r.remap map)

/-- Reify `SepIdxMetaTree` into a Lean `Expr` of type `AtomSep.SepIdxTree`, automatically fusing
    `.node (.leaf i) r` into `SepIdxTree.cons i r`. -/
partial def SepIdxMetaTree.toExpr : SepIdxMetaTree → Expr
  | .emp => mkConst ``SepIdxTree.emp
  | .leaf i => mkApp (mkConst ``SepIdxTree.leaf) (mkNatLit i)
  | .node (.leaf i) r => mkApp2 (mkConst ``SepIdxTree.cons) (mkNatLit i) r.toExpr
  | .node l r => mkApp2 (mkConst ``SepIdxTree.node) l.toExpr r.toExpr

/-- Build a clean right-associated `∗`-conjunction (`emp` if empty) together with its exact
    mirroring `SepIdxMetaTree`. -/
def mkRightAssocWithTree (items : Array (Nat × Expr)) (ops : SepOpsNames) :
    Expr × SepIdxMetaTree := Id.run do
  if items.isEmpty then
    return (mkConst ops.emp, .emp)
  let (lastIdx, lastAtom) := items[items.size - 1]!
  let mut curE := lastAtom
  let mut curT := SepIdxMetaTree.leaf lastIdx
  let mut i := items.size - 1
  while i > 0 do
    i := i - 1
    let (idx, atom) := items[i]!
    curE := mkApp2 (mkConst ops.sepConj) atom curE
    curT := .node (.leaf idx) curT
  return (curE, curT)

private partial def buildBalancedMetaTreeWithIdxAux
    (slots : Array (Nat × Expr)) (lo hi : Nat) (curPath : Array Bool)
    (pathsRef : Array (Array Bool)) (ops : SepOpsNames) :
    MetaSepTree × SepIdxMetaTree × Array (Array Bool) :=
  let len := hi - lo
  if len == 0 then
    (.empty, .emp, pathsRef)
  else if len == 1 then
    let (origIdx, atom) := slots[lo]!
    (mkSepTreeLeaf atom ops, .leaf origIdx, pathsRef.set! lo curPath)
  else
    let mid := lo + len / 2
    let (lT, lIdx, paths1) :=
      buildBalancedMetaTreeWithIdxAux slots lo mid (curPath.push false) pathsRef ops
    let (rT, rIdx, paths2) :=
      buildBalancedMetaTreeWithIdxAux slots mid hi (curPath.push true) paths1 ops
    (mkSepTreeNode lT rT ops, .node lIdx rIdx, paths2)

/-- Build a balanced `MetaSepTree` over `(origIdx, atom)` slots alongside per-local-slot paths
    and a mirroring `SepIdxMetaTree` whose `eval` equals `tree.eval` by `rfl`. -/
def buildBalancedMetaTreeWithIdx (slots : Array (Nat × Expr)) (ops : SepOpsNames) :
    MetaSepTree × SepIdxMetaTree × Array (Array Bool) :=
  let initPaths := Array.replicate slots.size #[]
  buildBalancedMetaTreeWithIdxAux slots 0 slots.size #[] initPaths ops

private def findSlotAtom (items : Array (Nat × Expr × Option (Expr × Expr))) (empExpr : Expr)
    (k : Nat) : Expr :=
  match items.find? (fun (idx, _, _) => idx == k) with
  | some (_, p, _) => p
  | none => empExpr

private partial def buildSepEnvAux (propTy empExpr : Expr)
    (items : Array (Nat × Expr × Option (Expr × Expr))) :
    Expr × Expr × Option Expr :=
  if items.isEmpty then
    let e := mkApp (mkConst ``SepEnv.empty) propTy
    (e, e, none)
  else if items.size == 1 then
    let (_, p, ov?) := items[0]!
    let eL := mkApp2 (mkConst ``SepEnv.leaf) propTy p
    match ov? with
    | none => (eL, eL, none)
    | some (q, heq) =>
      let eR := mkApp2 (mkConst ``SepEnv.leaf) propTy q
      let h := mkApp4 (mkConst ``SepEnvEq.leaf) propTy p q heq
      (eL, eR, some h)
  else
    let allPure := items.all (fun (_, _, ov?) => ov?.isNone)
    if allPure && items.all (fun (idx, _, _) => idx < 2) then
      let e := mkApp3 (mkConst ``SepEnv.pair) propTy
        (findSlotAtom items empExpr 0) (findSlotAtom items empExpr 1)
      (e, e, none)
    else if allPure && items.all (fun (idx, _, _) => idx < 4) then
      let e := mkApp5 (mkConst ``SepEnv.quad) propTy
        (findSlotAtom items empExpr 0) (findSlotAtom items empExpr 1)
        (findSlotAtom items empExpr 2) (findSlotAtom items empExpr 3)
      (e, e, none)
    else if allPure && items.all (fun (idx, _, _) => idx < 8) then
      let e := mkApp9 (mkConst ``SepEnv.oct) propTy
        (findSlotAtom items empExpr 0) (findSlotAtom items empExpr 1)
        (findSlotAtom items empExpr 2) (findSlotAtom items empExpr 3)
        (findSlotAtom items empExpr 4) (findSlotAtom items empExpr 5)
        (findSlotAtom items empExpr 6) (findSlotAtom items empExpr 7)
      (e, e, none)
    else
      let (evens, odds) := Id.run do
        let mut ev : Array (Nat × Expr × Option (Expr × Expr)) := Array.mkEmpty ((items.size + 1) / 2)
        let mut od : Array (Nat × Expr × Option (Expr × Expr)) := Array.mkEmpty (items.size / 2)
        for (idx, p, ov?) in items do
          if idx &&& 1 == 0 then
            ev := ev.push (idx >>> 1, p, ov?)
          else
            od := od.push (idx >>> 1, p, ov?)
        return (ev, od)
      let (l1, l2, hL?) := buildSepEnvAux propTy empExpr evens
      let (r1, r2, hR?) := buildSepEnvAux propTy empExpr odds
      let n1 := mkApp3 (mkConst ``SepEnv.node) propTy l1 r1
      match hL?, hR? with
      | none, none => (n1, n1, none)
      | _, _ =>
        let n2 := mkApp3 (mkConst ``SepEnv.node) propTy l2 r2
        let hL := hL?.getD (mkApp2 (mkConst ``SepEnvEq.refl) propTy l1)
        let hR := hR?.getD (mkApp2 (mkConst ``SepEnvEq.refl) propTy r1)
        let h := mkApp7 (mkConst ``SepEnvEq.node) propTy l1 l2 r1 r2 hL hR
        (n1, n2, some h)

/-- Build LSB-indexed `(envL, envR, hEnvEq?)` for `atoms[0..n)` with optional per-slot non-`rfl`
    equality overrides `overrides[i] = some (q_i, heq_i : atoms[i] = q_i)`. -/
def buildSepEnvAndEq (atoms : Array Expr) (overrides : Array (Option (Expr × Expr)))
    (ops : SepOpsNames) : Expr × Expr × Option Expr :=
  let items := Id.run do
    let mut arr : Array (Nat × Expr × Option (Expr × Expr)) := Array.mkEmpty atoms.size
    for i in [0 : atoms.size] do
      arr := arr.push (i, atoms[i]!, overrides.getD i none)
    return arr
  buildSepEnvAux (mkConst ops.propTy) (mkConst ops.emp) items

/-- Build `(persMask, hPers)` witnessing persistence of ONLY the duplicated `persEntries`
    (`O(k)` nodes for `k` duplicated persistent atoms). -/
def buildSepEnvPers (iops : SepIdxOpsNames) (envExpr : Expr)
    (persEntries : Array (Nat × Expr)) : Nat × Expr := Id.run do
  let mut mask : Nat := 0
  let mut prf : Expr := mkApp (iops.mkComb iops.persZero) envExpr
  let mut i := persEntries.size
  while i > 0 do
    i := i - 1
    let (slotIdx, inst) := persEntries[i]!
    let restLit := mkNatLit mask
    let idxLit := mkNatLit slotIdx
    prf := mkApp5 (iops.mkComb iops.persCons) envExpr idxLit restLit inst prf
    mask := mask ||| (1 <<< slotIdx)
  return (mask, prf)

private def boolTrueRfl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Emit a single compact `SepIdxTree` equality proof `tL.eval envL = tR.eval envR`
    (linear when `persEntries.isEmpty`, persistent-aware otherwise; with or without `SepEnvEq`). -/
def mkSepIdxEqProof (iops : SepIdxOpsNames) (atoms : Array Expr)
    (overrides : Array (Option (Expr × Expr)))
    (tL tR : SepIdxMetaTree) (persEntries : Array (Nat × Expr))
    (ops : SepOpsNames) : Expr :=
  let (envL, envR, hEnvEq?) := buildSepEnvAndEq atoms overrides ops
  let tLE := tL.toExpr
  let tRE := tR.toExpr
  if persEntries.isEmpty then
    match hEnvEq? with
    | none =>
      mkApp4 (iops.mkComb iops.eqCheck) envL tLE tRE boolTrueRfl
    | some hEnv =>
      mkApp6 (iops.mkComb iops.eqCheckEnvEq) envL envR tLE tRE hEnv boolTrueRfl
  else
    let (mask, hPers) := buildSepEnvPers iops envL persEntries
    let maskE := mkNatLit mask
    match hEnvEq? with
    | none =>
      mkApp6 (iops.mkComb iops.eqPers) envL tLE tRE maskE hPers boolTrueRfl
    | some hEnv =>
      mkApp8 (iops.mkComb iops.eqPersEnvEq) envL envR tLE tRE maskE hEnv hPers boolTrueRfl

/-- Emit a single compact `SepIdxTree` entailment proof `tL.eval envL ⊢ tR.eval envR`
    (linear when `persEntries.isEmpty`, persistent-aware otherwise; with or without `SepEnvEq`). -/
def mkSepIdxEntailsProof (iops : SepIdxOpsNames) (atoms : Array Expr)
    (overrides : Array (Option (Expr × Expr)))
    (tL tR : SepIdxMetaTree) (persEntries : Array (Nat × Expr))
    (ops : SepOpsNames) : Expr :=
  let (envL, envR, hEnvEq?) := buildSepEnvAndEq atoms overrides ops
  let tLE := tL.toExpr
  let tRE := tR.toExpr
  if persEntries.isEmpty then
    match hEnvEq? with
    | none =>
      mkApp4 (iops.mkComb iops.entailsLin) envL tLE tRE boolTrueRfl
    | some hEnv =>
      mkApp6 (iops.mkComb iops.entailsLinEnvEq) envL envR tLE tRE hEnv boolTrueRfl
  else
    let (mask, hPers) := buildSepEnvPers iops envL persEntries
    let maskE := mkNatLit mask
    match hEnvEq? with
    | none =>
      mkApp6 (iops.mkComb iops.entailsPers) envL tLE tRE maskE hPers boolTrueRfl
    | some hEnv =>
      mkApp8 (iops.mkComb iops.entailsPersEnvEq) envL envR tLE tRE maskE hEnv hPers boolTrueRfl

end AtomSep.SepTacImpl

end
