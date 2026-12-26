/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`embedTy`, `embedCtx`, `embedVar` in exported fast-eval signatures)
public import Computational.Proofs.SignalPqxdh.AtomicLift
-- proof-setup: allow-public-import (`evalCompR`, `REnv`, `WorkP`, `RShp`, `checkWp1` etc. in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms

/-!
# Shared Kernel-Fast Abstract-Interpreter Lattice & Checker Base (`PqFastEvalBase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the shared `@[expose]`d kernel-fast primitives used by `PqFastEvalLegBase`,
`PqFastEvalAtBase`, `PqFastEvalHooks`, and `PqFastEvalGdh` across the PQXDH `WordRAM/Form1`
certification modules:

1. Strict-match `Bool`/`Option` combinators (`bAnd`, `bGuard`, `optB`, `bIf`) and congruence lemmas;
2. Fast `Nat`/`LinB`/`NatB`/`WorkP` operations (`fMax`, `fMin`, `fLin*`, `fNat*`, `fWork*`, `fPbIo`,
   `fWpOkG`) avoiding `Decidable.decide` overhead inside `krfl` certificates;
3. Legacy `LShp` and `FEnv`/`REnvP` lattice operations (`lToR`, `lOfR`, `lBot`, `lJoinF`, `lLeF`,
   `lLeStepF`, `lBumpI`, `lBumpDiffF`, `lCollapseI`, `lNoI`) with `*_toR` soundness lemmas;
4. Atomic `RShp` and `FAtEnv` lattice operations (`aBot`, `aJoinF`, `aLeF`, `aLeStepF`, `aBumpI`,
   `aBumpDiffF`, `aCollapseI`, `aNoI`) with `*_eq` soundness lemmas;
5. Shared legacy (`check*L`) and atomic (`check*A`) certificate checkers and `check*_map_toR` /
   `check*_eq_A` transfer theorems.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase

open _root_.ReductionDsl (Ty Var pqAtomicSig)
open _root_.SignalPqxdh.LegacyCosted (pqSig)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy embedVar)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (checkFin checkHon1 checkHon2 checkShort checkWp1 checkWp2 checkWpM wpOk wpOkFin wpOkG
   wpOkM wpOkQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
  (FuelTag LinB NatB REnv RShp WorkP boolLeB optLeB sumLeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (linLeAtMaxM)

/-! ## §1. Strict-Match `Bool` / `Option` Combinators & Congruence Helpers -/

/-- Short-circuiting `Bool` conjunction using a direct `match` for fast kernel reduction. -/
@[expose] def bAnd (a b : Bool) : Bool :=
  match a with
  | false => false
  | true => b

/-- Direct-match `Option` guard returning `some x` when `c = true` and `none` otherwise. -/
@[expose] def bGuard {α : Type} (c : Bool) (x : α) : Option α :=
  match c with
  | false => none
  | true => some x

/-- Direct-match `Option` bind avoiding typeclass dispatch during kernel reduction. -/
@[expose] def optB {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

/-- Direct-match `Bool` conditional avoiding `Decidable` dispatch during kernel reduction. -/
@[expose] def bIf {α : Type} : Bool → α → α → α
  | true, t, _ => t
  | false, _, e => e

theorem bAnd_eq (a b : Bool) : bAnd a b = (a && b) := by
  cases a <;> rfl

theorem bAnd2_eq {a1 a2 b1 b2 : Bool} (h1 : a1 = b1) (h2 : a2 = b2) :
    bAnd a1 a2 = (b1 && b2) :=
  (bAnd_eq a1 a2).trans (congrArg₂ (· && ·) h1 h2)

theorem bAnd_true_r (a : Bool) : bAnd a true = a := by
  cases a <;> rfl

theorem optB_map_eq_bind {α β γ δ : Type} (fα : α → γ) (fβ : β → δ)
    (x : Option α) (y : Option γ) (h : x.map fα = y)
    (k₁ : α → Option β) (k₂ : γ → Option δ) (hk : ∀ a, (k₁ a).map fβ = k₂ (fα a)) :
    (optB x k₁).map fβ = (y >>= k₂) := by
  subst h
  cases x with
  | none => rfl
  | some a => exact hk a

theorem optB_eq_bind {α β : Type} {x y : Option α} (h : x = y)
    {k₁ k₂ : α → Option β} (hk : ∀ a, k₁ a = k₂ a) : optB x k₁ = (y >>= k₂) := by
  subst h
  cases x with
  | none => rfl
  | some a => exact hk a

theorem bIf_map_eq_ite {α β : Type} (f : α → β) {c1 c2 : Bool} (hc : c1 = c2)
    {t1 : Option α} {t2 : Option β} (ht : t1.map f = t2)
    {e1 : Option α} {e2 : Option β} (he : e1.map f = e2) :
    (bIf c1 t1 e1).map f = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he
  cases c1 <;> rfl

theorem bIf_eq_ite {α : Type} {c1 c2 : Bool} (hc : c1 = c2) {t1 t2 e1 e2 : α}
    (ht : t1 = t2) (he : e1 = e2) : bIf c1 t1 e1 = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he
  cases c1 <;> rfl

theorem optBind_congr {α β : Type} {a b : Option α} {f g : α → Option β}
    (hab : a = b) (hfg : ∀ x, f x = g x) : Option.bind a f = Option.bind b g := by
  subst hab
  cases a with
  | none => rfl
  | some x => exact hfg x

theorem optBind2_congr {α β γ : Type} {a b : Option α} {f g : α → Option β}
    {h : α → β → Option γ} (hab : a = b) (hfg : ∀ x, f x = g x) :
    Option.bind a (fun x => Option.bind (f x) (h x)) =
      Option.bind b (fun x => Option.bind (g x) (h x)) := by
  subst hab
  cases a with
  | none => rfl
  | some x =>
      dsimp only [Option.bind]
      rw [hfg x]

theorem optBind_id3 {α β γ : Type} : ∀ x : Option (α × β × γ),
    Option.bind x (fun q => some (q.1, q.2.1, q.2.2)) = x
  | none => rfl
  | some (_, _, _) => rfl

theorem optMap_id_apply {α β : Type} {f : α → Option β} {x : Option β} {a : α}
    (h : x = f a) : x.map id = f a := by
  cases x <;> exact h

theorem optMap_guard {α β : Type} (f : α → β) {c1 c2 : Bool} (hc : c1 = c2)
    {x : α} {y : β} (hxy : f x = y) :
    (bGuard c1 x).map f = (if c2 = true then some y else none) := by
  subst hc; subst hxy
  cases c1 <;> rfl

theorem fSome_eq_ite_true {α : Type} {c : Bool} (hc : c = true) (x : α) :
    some x = if c = true then some x else none := by
  rw [hc]
  rfl

theorem match1_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | false => none | true => some v) =
      (if c = true then some w else none) := by
  subst h; subst hv
  cases b <;> rfl

theorem match2_ite2 {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) (v : α) :
    (match (generalizing := false) b1 with
      | false => none
      | true => match (generalizing := false) b2 with | false => none | true => some v) =
      (if c1 = true then if c2 = true then some v else none else none) := by
  subst h1; subst h2
  cases b1 <;> cases b2 <;> rfl

theorem match3_eq_ite {α : Type} {b1 b2 b3 c1 c2 c3 : Bool}
    (h1 : b1 = c1) (h2 : b2 = c2) (h3 : b3 = c3) (v : α) :
    (match (generalizing := false) b1 with
      | false => none
      | true => match (generalizing := false) b2 with
        | false => none
        | true => match (generalizing := false) b3 with | false => none | true => some v) =
      (if c1 = true then if (c2 && c3) = true then some v else none else none) := by
  subst h1; subst h2; subst h3
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem beq0_iff (a : ℕ) : (Nat.beq a 0 = true) ↔ a = 0 :=
  Nat.beq_eq.to_iff

theorem fLe_raw (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b :=
  Nat.ble_eq.to_iff

theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem matchBool_eq_if {α : Type} (c : Bool) (t e : α) :
    (match c with | true => t | false => e) = (if c = true then t else e) := by
  cases c <;> rfl

theorem matchBool_none {α : Type} (c : Bool) (t : Option α) :
    (match c with | false => none | true => t) = (if c = true then t else none) := by
  cases c <;> rfl

theorem matchBool_and_true (a b : Bool) :
    ((match a with | true => b | false => false) = true) ↔ (a = true ∧ b = true) := by
  cases a <;> simp

theorem matchBool_or_true (a b : Bool) :
    ((match a with | true => true | false => b) = true) ↔ (a = true ∨ b = true) := by
  cases a <;> simp

theorem workP_add_zero_r (w : WorkP) : WorkP.add w WorkP.zero = w := by
  cases w
  simp only [WorkP.add, WorkP.zero, Nat.add_zero]

/-! ## §2. Fast `Nat`, `LinB`, `NatB`, & `WorkP` Operations -/

/-- Kernel-fast `max` on `ℕ` via `Nat.ble`. -/
@[expose] def fMax (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

/-- Kernel-fast `min` on `ℕ` via `Nat.ble`. -/
@[expose] def fMin (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]
    exact (Nat.max_eq_right h).symm
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]
    exact (Nat.max_eq_left (Nat.le_of_not_ge h)).symm

theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]
    exact (Nat.min_eq_left h).symm
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]
    exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

/-- Kernel-fast `LinB.add` using primitive `Nat.add`. -/
@[expose] def fLinAdd (a b : LinB) : LinB :=
  ⟨Nat.add a.c b.c, Nat.add a.aM b.aM⟩

/-- Kernel-fast `NatB.add` using primitive `Nat.add`. -/
@[expose] def fNatAdd (a b : NatB) : NatB :=
  ⟨Nat.add a.c b.c, Nat.add a.aI b.aI, Nat.add a.aN b.aN⟩

/-- Kernel-fast `NatB.smul` using primitive `Nat.mul`. -/
@[expose] def fNatSmul (k : ℕ) (a : NatB) : NatB :=
  ⟨Nat.mul k a.c, Nat.mul k a.aI, Nat.mul k a.aN⟩

/-- Kernel-fast `WorkP.add` using primitive `Nat.add`. -/
@[expose] def fWorkAdd (a b : WorkP) : WorkP :=
  ⟨Nat.add a.c0 b.c0, Nat.add a.cM b.cM, Nat.add a.cOn b.cOn, Nat.add a.cOnM b.cOnM,
   Nat.add a.cOn2 b.cOn2, Nat.add a.cRo b.cRo, Nat.add a.cRoM b.cRoM, Nat.add a.cCap b.cCap,
   Nat.add a.cCapM b.cCapM⟩

/-- Kernel-fast `WorkP.smul` using primitive `Nat.mul`. -/
@[expose] def fWorkSmul (k : ℕ) (a : WorkP) : WorkP :=
  ⟨Nat.mul k a.c0, Nat.mul k a.cM, Nat.mul k a.cOn, Nat.mul k a.cOnM,
   Nat.mul k a.cOn2, Nat.mul k a.cRo, Nat.mul k a.cRoM, Nat.mul k a.cCap, Nat.mul k a.cCapM⟩

theorem fWorkAdd_eq (a b : WorkP) : fWorkAdd a b = a.add b := rfl
theorem fWorkSmul_eq (k : ℕ) (a : WorkP) : fWorkSmul k a = a.smul k := rfl

/-- Fast-path check for whether `a` dominates `b` when joining linear bounds (`a.aM = 0` and
`b.c + 1048576 * b.aM ≤ a.c`). -/
@[expose] def fLinJoinCond (a b : LinB) : Bool :=
  match Nat.beq a.aM 0 with
  | true => Nat.ble (Nat.add b.c (Nat.mul 1048576 b.aM)) a.c
  | false => false

/-- Kernel-fast `LinB.join`. -/
@[expose] def fLinJoin (a b : LinB) : LinB :=
  match fLinJoinCond a b with
  | true => a
  | false => match fLinJoinCond b a with | true => b | false => ⟨fMax a.c b.c, fMax a.aM b.aM⟩

theorem fLinJoinCond_eq (a b : LinB) :
    fLinJoinCond a b = decide (a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinJoinCond, matchBool_and_true, beq0_iff, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 1048576 b.aM, decide_eq_true_eq, show (2 : ℕ) ^ 20 = 1048576 from rfl]

theorem fLinJoin_eq (a b : LinB) : fLinJoin a b = a.join b := by
  unfold fLinJoin LinB.join
  rw [fLinJoinCond_eq, fLinJoinCond_eq, fMax_eq, fMax_eq]
  by_cases h1 : a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c
  · rw [decide_eq_true h1]
    exact (ite_eq_left_iff.mpr fun hc => absurd h1 hc).symm
  · rw [decide_eq_false h1]
    refine Eq.trans ?_ (ite_eq_right_iff.mpr fun hc => absurd hc h1).symm
    by_cases h2 : b.aM = 0 ∧ a.c + a.aM * 2 ^ 20 ≤ b.c
    · rw [decide_eq_true h2]
      exact (ite_eq_left_iff.mpr fun hc => absurd h2 hc).symm
    · rw [decide_eq_false h2]
      exact (ite_eq_right_iff.mpr fun hc => absurd hc h2).symm

/-- Kernel-fast `LinB.le`. -/
@[expose] def fLinLe (a b : LinB) : Bool :=
  match Nat.ble a.c b.c with | true => Nat.ble a.aM b.aM | false => false

theorem fLinLe_eq (a b : LinB) : fLinLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLe, LinB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq]

/-- Kernel-fast `LinB.pick`. -/
@[expose] def fLinPick (a b : LinB) : LinB :=
  match Nat.ble (Nat.add a.aM 1) b.aM with
  | true => a
  | false => match Nat.ble (Nat.add b.aM 1) a.aM with
      | true => b
      | false => match Nat.ble a.c b.c with | true => a | false => b

theorem fLinPick_eq (a b : LinB) : fLinPick a b = a.pick b := by
  unfold fLinPick LinB.pick
  simp only [matchBool_eq_if, fLe_raw, nat_add_eq]
  split_ifs <;> first | rfl | omega

/-- Kernel-fast `LinB.fitsOk`. -/
@[expose] def fLinFitsOk (b : LinB) : Bool :=
  match Nat.ble b.c 16777216 with | true => Nat.ble b.aM 16 | false => false

theorem fLinFitsOk_eq (b : LinB) : fLinFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinFitsOk, LinB.fitsOk, matchBool_and_true, Bool.and_eq_true, fLe_raw,
    decide_eq_true_eq, show (2 : ℕ) ^ 24 = 16777216 from rfl]

theorem linFitsOk_const_true {c : ℕ} (hc : c ≤ 16777216) : LinB.fitsOk (LinB.const c) = true := by
  rw [← fLinFitsOk_eq]
  simp only [fLinFitsOk, LinB.const, matchBool_and_true, fLe_raw]
  exact ⟨hc, by omega⟩

/-- Kernel-fast `linLeAtMaxM`. -/
@[expose] def fLinLeAtMaxM (B : ℕ) (b : LinB) : Bool :=
  Nat.ble (Nat.add b.c (Nat.mul 116508 b.aM)) B

theorem fLinLeAtMaxM_eq (B : ℕ) (b : LinB) : fLinLeAtMaxM B b = linLeAtMaxM B b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLeAtMaxM, linLeAtMaxM, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 116508 b.aM, decide_eq_true_eq]

/-- Kernel-fast `NatB.join`. -/
@[expose] def fNatJoin (a b : NatB) : NatB :=
  ⟨fMax a.c b.c, fMax a.aI b.aI, fMax a.aN b.aN⟩

theorem fNatJoin_eq (a b : NatB) : fNatJoin a b = a.join b := by
  unfold fNatJoin NatB.join
  simp only [fMax_eq]

/-- Kernel-fast `NatB.le`. -/
@[expose] def fNatLe (a b : NatB) : Bool :=
  match Nat.ble a.c b.c with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

theorem fNatLe_eq (a b : NatB) : fNatLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLe, NatB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq,
    and_assoc]

/-- Kernel-fast `NatB.leStep`. -/
@[expose] def fNatLeStep (a b : NatB) : Bool :=
  match Nat.ble a.c (Nat.add b.c b.aI) with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

theorem fNatLeStep_eq (a b : NatB) : fNatLeStep a b = a.leStep b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLeStep, NatB.leStep, matchBool_and_true, Bool.and_eq_true, fLe_raw, nat_add_eq,
    decide_eq_true_eq, and_assoc]

/-- Kernel-fast `NatB.bumpDiff`. -/
@[expose] def fNatBumpDiff (s a : NatB) : NatB :=
  match fNatLe s a with
  | true => a
  | false => ⟨a.c, Nat.add a.aI (fMin 2 (fMax 1 (Nat.sub s.c a.c))), a.aN⟩

theorem fNatBumpDiff_eq (s a : NatB) : fNatBumpDiff s a = NatB.bumpDiff s a := by
  unfold fNatBumpDiff NatB.bumpDiff NatB.bumpI
  rw [fNatLe_eq, fMin_eq, fMax_eq]
  cases s.le a <;> rfl

/-- Kernel-fast `NatB.fitsOk`. -/
@[expose] def fNatFitsOk (b : NatB) : Bool :=
  match (match Nat.beq b.aI 0 with
    | true => match Nat.beq b.aN 0 with
      | true => Nat.ble (Nat.add b.c 1) 18446744073709551616
      | false => false
    | false => false) with
  | true => true
  | false =>
      match Nat.ble b.c 8589934592 with
      | true => match Nat.ble b.aI 5000 with | true => Nat.ble b.aN 10000 | false => false
      | false => false

theorem fNatFitsOk_eq (b : NatB) : fNatFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatFitsOk, NatB.fitsOk, matchBool_or_true, matchBool_and_true, Bool.or_eq_true,
    Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, decide_eq_true_eq,
    show (2 : ℕ) ^ 64 = 18446744073709551616 from rfl,
    show (2 : ℕ) ^ 33 = 8589934592 from rfl]
  omega

/-- Kernel-fast `WorkP.join`. -/
@[expose] def fWorkJoin (a b : WorkP) : WorkP :=
  ⟨fMax a.c0 b.c0, fMax a.cM b.cM, fMax a.cOn b.cOn, fMax a.cOnM b.cOnM, fMax a.cOn2 b.cOn2,
   fMax a.cRo b.cRo, fMax a.cRoM b.cRoM, fMax a.cCap b.cCap, fMax a.cCapM b.cCapM⟩

theorem fWorkJoin_eq (a b : WorkP) : fWorkJoin a b = a.join b := by
  unfold fWorkJoin WorkP.join
  simp only [fMax_eq]

/-- Kernel-fast `WorkP.mulTag`. -/
@[expose] def fWorkMulTag : FuelTag → WorkP → Option WorkP
  | .const k, p => some (fWorkSmul k p)
  | .kOn m c, p =>
      bGuard
        (bAnd (Nat.beq p.cOnM 0)
          (bAnd (Nat.beq p.cOn2 0)
            (bAnd (Nat.beq p.cRo 0)
              (bAnd (Nat.beq p.cRoM 0) (bAnd (Nat.beq p.cCap 0) (Nat.beq p.cCapM 0))))))
        (fWorkAdd (fWorkSmul c p) ⟨0, 0, Nat.mul m p.c0, Nat.mul m p.cM, Nat.mul m p.cOn, 0, 0, 0, 0⟩)
  | .kRo m c, p =>
      bGuard
        (bAnd (Nat.beq p.cOn 0)
          (bAnd (Nat.beq p.cOnM 0)
            (bAnd (Nat.beq p.cOn2 0)
              (bAnd (Nat.beq p.cRo 0)
                (bAnd (Nat.beq p.cRoM 0) (bAnd (Nat.beq p.cCap 0) (Nat.beq p.cCapM 0)))))))
        (fWorkAdd (fWorkSmul c p) ⟨0, 0, 0, 0, 0, Nat.mul m p.c0, Nat.mul m p.cM, 0, 0⟩)
  | .kCap, p =>
      bGuard
        (bAnd (Nat.beq p.cOn 0)
          (bAnd (Nat.beq p.cOnM 0)
            (bAnd (Nat.beq p.cOn2 0)
              (bAnd (Nat.beq p.cRo 0)
                (bAnd (Nat.beq p.cRoM 0) (bAnd (Nat.beq p.cCap 0) (Nat.beq p.cCapM 0)))))))
        ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.cM⟩

theorem fWorkMulTag_eq (tg : FuelTag) (p : WorkP) : fWorkMulTag tg p = WorkP.mulTag tg p := by
  cases tg with
  | const k => rfl
  | kOn m c | kRo m c =>
      unfold fWorkMulTag WorkP.mulTag bGuard
      simp only [matchBool_none, bAnd_eq, Bool.and_eq_true, beq0_iff, fWorkAdd_eq, fWorkSmul_eq]
      split_ifs
      · rfl
      · rfl
  | kCap =>
      unfold fWorkMulTag WorkP.mulTag bGuard
      simp only [matchBool_none, bAnd_eq, Bool.and_eq_true, beq0_iff]

/-- Kernel-fast `pbytes` I/O word-length bound matching `PqAuthRegimeDomain.baseIoCap`. -/
@[expose] def fPbIo (s : LinB) : LinB :=
  ⟨Nat.add (Nat.div (Nat.add s.c 62) 32) 1, Nat.div (Nat.add s.aM 31) 32⟩

/-- Kernel-fast `PqAuthRegimeArms.wpOkG`. -/
@[expose] def fWpOkG (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) : Bool :=
  bAnd (Nat.ble w.c0 c0)
    (bAnd (Nat.ble w.cM cM)
      (bAnd (Nat.ble w.cOn cOn)
        (bAnd (Nat.beq w.cOnM 0)
          (bAnd (Nat.ble w.cRo cRo)
            (bAnd (Nat.ble w.cCap cCap)
              (bAnd (Nat.ble w.cOn2 cOn2) (bAnd (Nat.beq w.cRoM 0) (Nat.beq w.cCapM 0))))))))

theorem fWpOkG_eq (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) :
    fWpOkG c0 cM cOn cOn2 cRo cCap w = wpOkG c0 cM cOn cOn2 cRo cCap w := by
  apply Bool.eq_iff_iff.mpr
  simp only [fWpOkG, wpOkG, bAnd_eq, Bool.and_eq_true, fLe_raw, beq0_iff, beq_iff_eq,
    decide_eq_true_eq, and_assoc]

/-! ## §3. Legacy `LShp`, `REnvP`, & `FEnv` Fast Lattice -/

/-- Legacy PQXDH DSL type abbreviation. -/
abbrev PT := Ty pqSig

/-- Fast-reducing shape family indexed directly by legacy `pqSig` types. -/
@[expose, reducible] noncomputable def LShp (t : PT) : Type :=
  @Ty.rec pqSig (fun _ => Type)
    (fun s => match s with | .bytes _ => LinB | .u32 => Unit)
    Unit BoolAbs NatB (fun _ r => OptTag × r) (fun _ _ r1 r2 => r1 × r2)
    (fun _ _ r1 r2 => SumTag × r1 × r2) (fun _ r => NatB × r) (fun _ r => r) t

/-- Convert a legacy `LShp t` into `RShp (embedTy t)`. -/
@[expose] noncomputable def lToR (t : PT) : LShp t → RShp (embedTy t) :=
  @Ty.rec pqSig (fun t => LShp t → RShp (embedTy t))
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

/-- Convert an `RShp (embedTy t)` into a legacy `LShp t`. -/
@[expose] noncomputable def lOfR (t : PT) : RShp (embedTy t) → LShp t :=
  @Ty.rec pqSig (fun t => RShp (embedTy t) → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

theorem lToR_ofR (t : PT) (s : RShp (embedTy t)) : lToR t (lOfR t s) = s := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih s.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1) (ih2 s.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1) (ih2 s.2.2))
  | list _ ih => exact Prod.ext rfl (ih s.2)
  | tbl _ ih => exact ih s

theorem lOfR_toR (t : PT) (a : LShp t) : lOfR t (lToR t a) = a := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

theorem lToR_bool (x : BoolAbs) : lToR .bool x = x := rfl
theorem lToR_prod (a b : PT) (x : LShp (.prod a b)) : lToR (.prod a b) x = (lToR a x.1, lToR b x.2) := rfl
theorem lToR_sum (a b : PT) (x : LShp (.sum a b)) : lToR (.sum a b) x = (x.1, lToR a x.2.1, lToR b x.2.2) := rfl
theorem lToR_list (a : PT) (x : LShp (.list a)) : lToR (.list a) x = (x.1, lToR a x.2) := rfl
theorem lToR_tbl (a : PT) (x : LShp (.tbl a)) : lToR (.tbl a) x = lToR a x := rfl

theorem lShp_eq_rShp (t : PT) : RShp (embedTy t) = LShp t := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact congrArg (OptTag × ·) ih
  | prod _ _ ih1 ih2 => exact congrArg₂ Prod ih1 ih2
  | sum _ _ ih1 ih2 => exact congrArg₂ (fun x y => SumTag × x × y) ih1 ih2
  | list _ ih => exact congrArg (NatB × ·) ih
  | tbl _ ih => exact ih

private theorem prod_heq_l {α α' β β' : Type} (hα : α = α') (hβ : β = β')
    {a : α} {a' : α'} {b : β} {b' : β'} (ha : HEq a a') (hb : HEq b b') :
    HEq (a, b) (a', b') := by
  subst hα; subst hβ; cases ha; cases hb
  exact HEq.rfl

theorem lOfR_heq (t : PT) (s : RShp (embedTy t)) : HEq (lOfR t s) s := by
  induction t with
  | base b => cases b <;> exact HEq.rfl
  | unit | bool | nat => exact HEq.rfl
  | opt t ih => exact prod_heq_l rfl (lShp_eq_rShp t).symm HEq.rfl (ih s.2)
  | prod t1 t2 ih1 ih2 =>
      exact prod_heq_l (lShp_eq_rShp t1).symm (lShp_eq_rShp t2).symm (ih1 s.1) (ih2 s.2)
  | sum t1 t2 ih1 ih2 =>
      exact prod_heq_l rfl (congrArg₂ Prod (lShp_eq_rShp t1).symm (lShp_eq_rShp t2).symm) HEq.rfl
        (prod_heq_l (lShp_eq_rShp t1).symm (lShp_eq_rShp t2).symm (ih1 s.2.1) (ih2 s.2.2))
  | list t ih => exact prod_heq_l rfl (lShp_eq_rShp t).symm HEq.rfl (ih s.2)
  | tbl _ ih => exact ih s

theorem lOfR_id {t : PT} (s : RShp (embedTy t)) (h : RShp (embedTy t) = LShp t := by rfl) :
    lOfR t s = cast h s :=
  eq_of_heq ((lOfR_heq t s).trans (cast_heq h s).symm)

/-- Bottom legacy shape. -/
@[expose] noncomputable def lBot (t : PT) : LShp t :=
  @Ty.rec pqSig LShp
    (fun s => match s with | .bytes _ => LinB.const 0 | .u32 => ()) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

theorem lBot_toR (t : PT) : lToR t (lBot t) = RShp.bot (embedTy t) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

/-- Bump induction-variable coefficient `aI` by `k` on a legacy shape. -/
@[expose] noncomputable def lBumpI (k : ℕ) (t : PT) : LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (NatB.bumpI k)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI k a.1, r a.2))
    (fun _ r => r) t

theorem lBumpI_toR (k : ℕ) (t : PT) (a : LShp t) :
    lToR t (lBumpI k t a) = RShp.bumpI k (embedTy t) (lToR t a) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

/-- Collapse induction-variable coefficient `aI` via `tg` on a legacy shape. -/
@[expose] noncomputable def lCollapseI (tg : FuelTag) (t : PT) : LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (FuelTag.collapseI tg)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tg a.1, r a.2))
    (fun _ r => r) t

theorem lCollapseI_toR (tg : FuelTag) (t : PT) (a : LShp t) :
    lToR t (lCollapseI tg t a) = RShp.collapseI tg (embedTy t) (lToR t a) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

/-- Fast legacy shape join. -/
@[expose] noncomputable def lJoinF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fLinJoin | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2)) (fun _ r => r) t

theorem lJoinF_toR (t : PT) (a b : LShp t) :
    lToR t (lJoinF t a b) = RShp.join (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinJoin_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

/-- Fast legacy shape order check (`RShp.le`). -/
@[expose] noncomputable def lLeF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) boolLeB fNatLe
    (fun _ r a b => bAnd (optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLe a.1 b.1) (r a.2 b.2)) (fun _ r => r) t

theorem lLeF_toR (t : PT) (a b : LShp t) :
    lLeF t a b = RShp.le (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinLe_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact ((bAnd_eq _ _).trans (congrArg (sumLeB a.1 b.1 && ·)
        ((bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))))).trans
        (Bool.and_assoc _ _ _).symm
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

/-- Fast legacy shape step-order check (`RShp.leStep`). -/
@[expose] noncomputable def lLeStepF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) boolLeB fNatLeStep
    (fun _ r a b => bAnd (optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLeStep a.1 b.1) (r a.2 b.2)) (fun _ r => r) t

theorem lLeStepF_toR (t : PT) (a b : LShp t) :
    lLeStepF t a b = RShp.leStep (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinLe_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact ((bAnd_eq _ _).trans (congrArg (sumLeB a.1 b.1 && ·)
        ((bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))))).trans
        (Bool.and_assoc _ _ _).symm
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

/-- Fast legacy shape `bumpDiff`. -/
@[expose] noncomputable def lBumpDiffF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ a => a)
    (fun _ a => a) (fun _ a => a) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

theorem lBumpDiffF_toR (t : PT) (s a : LShp t) :
    lToR t (lBumpDiffF t s a) = RShp.bumpDiff (embedTy t) (lToR t s) (lToR t a) := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

/-- Fast legacy shape `noI` check (zero `aI` on all `NatB` components). -/
@[expose] noncomputable def lNoI (t : PT) : LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → Bool)
    (fun _ _ => true) (fun _ => true) (fun _ => true) (fun a => Nat.beq a.aI 0)
    (fun _ r a => r a.2)
    (fun _ _ r1 r2 a => bAnd (r1 a.1) (r2 a.2))
    (fun _ _ r1 r2 a => bAnd (r1 a.2.1) (r2 a.2.2))
    (fun _ r a => bAnd (Nat.beq a.1.aI 0) (r a.2)) (fun _ r => r) t

theorem lNoI_toR (t : PT) (a : LShp t) :
    lNoI t a = RShp.le (embedTy t) (lToR t a) (RShp.collapseI (.const 0) (embedTy t) (lToR t a)) := by
  rw [← lCollapseI_toR, ← lLeF_toR]
  induction t with
  | base s =>
      cases s with
      | bytes _ =>
          dsimp only [lNoI, lLeF, lCollapseI, id]
          symm
          rw [fLinLe_eq]
          simp only [LinB.le, le_refl, decide_true, Bool.and_self]
      | u32 => rfl
  | unit => rfl
  | bool => cases a <;> rfl
  | nat =>
      dsimp only [lNoI, lLeF]
      apply Bool.eq_iff_iff.mpr
      simp only [lCollapseI, FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]
      omega
  | opt _ ih =>
      have h : optLeB a.1 a.1 = true := by cases a.1 <;> rfl
      dsimp only [lNoI, lLeF, lCollapseI]
      rw [bAnd_eq, h, Bool.true_and]
      exact ih a.2
  | prod _ _ ih1 ih2 =>
      exact (bAnd_eq _ _).trans ((congrArg₂ (· && ·) (ih1 a.1) (ih2 a.2)).trans (bAnd_eq _ _).symm)
  | sum _ _ ih1 ih2 =>
      have h : sumLeB a.1 a.1 = true := by cases a.1 <;> rfl
      dsimp only [lNoI, lLeF, lCollapseI]
      rw [bAnd_eq, bAnd_eq, bAnd_eq, h, Bool.true_and]
      exact congrArg₂ (· && ·) (ih1 a.2.1) (ih2 a.2.2)
  | list _ ih =>
      have h : Nat.beq a.1.aI 0 = fNatLe a.1 (FuelTag.collapseI (.const 0) a.1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]
        omega
      exact (bAnd_eq _ _).trans ((congrArg₂ (· && ·) h (ih a.2)).trans (bAnd_eq _ _).symm)
  | tbl _ ih => exact ih a

/-- Relational shape environment indexed by a legacy `pqSig` context. -/
inductive REnvP : List PT → Type
  | nil : REnvP []
  | cons {t Γ} : RShp (embedTy t) → REnvP Γ → REnvP (t :: Γ)

/-- Lookup of a legacy `pqSig` variable in an `REnvP` environment. -/
@[expose] def REnvP.get : ∀ {Γ t}, REnvP Γ → Var Γ t → RShp (embedTy t)
  | _, _, .cons a _, .zero => a
  | _, _, .cons _ ε, .succ v => ε.get v

/-- Embed a legacy `REnvP Γ` into an atomic `REnv (embedCtx Γ)`. -/
@[expose] def REnvP.toREnv : ∀ {Γ}, REnvP Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons a ε.toREnv

/-- Check that every binding in an `REnvP` environment has zero iteration-index (`I`) coefficient. -/
@[expose] def REnvP.noI : ∀ {Γ}, REnvP Γ → Bool
  | _, .nil => true
  | t :: _, .cons a ε => RShp.le (embedTy t) a (RShp.collapseI (.const 0) (embedTy t) a) && ε.noI

theorem REnvP.get_toREnv : ∀ {Γ t} (ε : REnvP Γ) (v : Var Γ t),
    ε.toREnv.get (embedVar v) = ε.get v
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ε, .succ v => REnvP.get_toREnv ε v

theorem REnvP.noI_toREnv : ∀ {Γ} (ε : REnvP Γ), ε.toREnv.noI = ε.noI
  | _, .nil => rfl
  | _ :: _, .cons _ ε => by
      simp only [REnvP.toREnv, REnv.noI, REnvP.noI, REnvP.noI_toREnv ε]

/-- Right-nested tuple representation of a legacy shape environment for zero-overhead projection. -/
@[expose, reducible] noncomputable def FEnv : List PT → Type
  | [] => Unit
  | t :: Γ => LShp t × FEnv Γ

/-- Fast `@Var.rec` variable lookup in a tuple-encoded `FEnv Γ`. -/
@[expose] noncomputable def fEnvGet {Γ : List PT} {t : PT} (v : Var Γ t) : FEnv Γ → LShp t :=
  @Var.rec pqSig (fun Γ t _ => FEnv Γ → LShp t) (fun ε => ε.1) (fun _ r ε => r ε.2) Γ t v

/-- Convert an `REnvP Γ` into a tuple-encoded fast environment `FEnv Γ`. -/
@[expose] noncomputable def fEnvOfREnvP : ∀ {Γ : List PT}, REnvP Γ → FEnv Γ
  | [], .nil => ()
  | t :: _, .cons a ε => (lOfR t a, fEnvOfREnvP ε)

/-- Convert a tuple-encoded fast environment `FEnv Γ` back to `REnvP Γ`. -/
@[expose] noncomputable def fEnvToREnvP : ∀ {Γ : List PT}, FEnv Γ → REnvP Γ
  | [], _ => .nil
  | t :: _, (a, ε) => .cons (lToR t a) (fEnvToREnvP ε)

theorem fEnvOfREnvP_cons {Γ : List PT} {t : PT} (x : LShp t) (ε : REnvP Γ) :
    (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR t x) ε) :=
  Prod.ext (lOfR_toR t x).symm rfl

theorem fEnvOfREnvP_toREnvP : ∀ {Γ : List PT} (ε : FEnv Γ), fEnvOfREnvP (fEnvToREnvP ε) = ε
  | [], () => rfl
  | t :: _, (a, ε) => Prod.ext (lOfR_toR t a) (fEnvOfREnvP_toREnvP ε)

theorem fEnvGet_ofREnvP : ∀ {Γ : List PT} {t : PT} (ε : REnvP Γ) (v : Var Γ t),
    lToR t (fEnvGet v (fEnvOfREnvP ε)) = ε.get v
  | _ :: _, _, .cons a _, .zero => lToR_ofR _ a
  | _ :: _, _, .cons _ ε, .succ v => by
      dsimp only [fEnvGet, fEnvOfREnvP, REnvP.get]
      exact fEnvGet_ofREnvP ε v

/-- Fast check that every entry of `FEnv Γ` has zero iteration-index (`I`) coefficient. -/
@[expose] noncomputable def fEnvNoI : ∀ {Γ : List PT}, FEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => bAnd (lNoI t a) (fEnvNoI ε)

theorem fEnvNoI_ofREnvP : ∀ {Γ : List PT} (ε : REnvP Γ), fEnvNoI (fEnvOfREnvP ε) = ε.noI
  | [], .nil => rfl
  | t :: _, .cons a ε => by
      change bAnd (lNoI t (lOfR t a)) (fEnvNoI (fEnvOfREnvP ε)) = _
      rw [bAnd_eq, lNoI_toR, lToR_ofR, fEnvNoI_ofREnvP ε]
      rfl

/-! ## §4. Atomic `RShp` & `FAtEnv` Fast Lattice -/

/-- Atomic PQXDH DSL type abbreviation. -/
abbrev AtT := Ty pqAtomicSig

/-- Fast atomic bottom shape (`RShp.bot`). -/
@[expose] noncomputable def aBot (t : AtT) : RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t)
    (fun s => match s with
      | .pbytes _ | .bytes _ => ⟨0, 0⟩
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => ())
    () BoolAbs.bot ⟨0, 0, 0⟩ (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (⟨0, 0, 0⟩, r)) (fun _ r => r) t

theorem aBot_eq (t : AtT) : aBot t = RShp.bot t := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

/-- Fast atomic shape join (`RShp.join`). -/
@[expose] noncomputable def aJoinF (t : AtT) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun s => match s with
      | .pbytes _ | .bytes _ => fLinJoin
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2)) (fun _ r => r) t

theorem aJoinF_eq (t : AtT) (a b : RShp t) : aJoinF t a b = RShp.join t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinJoin_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

/-- Fast atomic shape order check (`RShp.le`). -/
@[expose] noncomputable def aLeF (t : AtT) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun s => match s with
      | .pbytes _ | .bytes _ => fLinLe
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => fun _ _ => true)
    (fun _ _ => true) boolLeB fNatLe
    (fun _ r a b => bAnd (optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLe a.1 b.1) (r a.2 b.2)) (fun _ r => r) t

theorem aLeF_eq (t : AtT) (a b : RShp t) : aLeF t a b = RShp.le t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinLe_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact ((bAnd_eq _ _).trans (congrArg (sumLeB a.1 b.1 && ·)
        ((bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))))).trans
        (Bool.and_assoc _ _ _).symm
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

/-- Fast atomic shape step-order check (`RShp.leStep`). -/
@[expose] noncomputable def aLeStepF (t : AtT) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun s => match s with
      | .pbytes _ | .bytes _ => fLinLe
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => fun _ _ => true)
    (fun _ _ => true) boolLeB fNatLeStep
    (fun _ r a b => bAnd (optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLeStep a.1 b.1) (r a.2 b.2)) (fun _ r => r) t

theorem aLeStepF_eq (t : AtT) (a b : RShp t) : aLeStepF t a b = RShp.leStep t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinLe_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact ((bAnd_eq _ _).trans (congrArg (sumLeB a.1 b.1 && ·)
        ((bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))))).trans
        (Bool.and_assoc _ _ _).symm
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

/-- Fast atomic `RShp.bumpI`. -/
@[expose] noncomputable def aBumpI (k : ℕ) (t : AtT) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ x => x) (fun x => x) (fun x => x) (fun b => ⟨b.c, Nat.add b.aI k, b.aN⟩)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (⟨a.1.c, Nat.add a.1.aI k, a.1.aN⟩, r a.2)) (fun _ r => r) t

theorem aBumpI_eq (k : ℕ) (t : AtT) (a : RShp t) : aBumpI k t a = RShp.bumpI k t a := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

/-- Fast atomic `RShp.bumpDiff`. -/
@[expose] noncomputable def aBumpDiffF (t : AtT) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun _ _ a => a) (fun _ a => a) (fun _ a => a) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

theorem aBumpDiffF_eq (t : AtT) (s a : RShp t) : aBumpDiffF t s a = RShp.bumpDiff t s a := by
  induction t with
  | base s' => cases s' <;> rfl
  | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

/-- Fast atomic `RShp.collapseI`. -/
@[expose] noncomputable def aCollapseI (tg : FuelTag) (t : AtT) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ x => x) (fun x => x) (fun x => x) (FuelTag.collapseI tg)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (FuelTag.collapseI tg a.1, r a.2)) (fun _ r => r) t

theorem aCollapseI_eq (tg : FuelTag) (t : AtT) (a : RShp t) :
    aCollapseI tg t a = RShp.collapseI tg t a := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

/-- Fast atomic `noI` check. -/
@[expose] noncomputable def aNoI (t : AtT) : RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → Bool)
    (fun _ _ => true) (fun _ => true) (fun _ => true) (fun b => Nat.beq b.aI 0)
    (fun _ r a => r a.2) (fun _ _ r1 r2 a => bAnd (r1 a.1) (r2 a.2))
    (fun _ _ r1 r2 a => bAnd (r1 a.2.1) (r2 a.2.2))
    (fun _ r a => bAnd (Nat.beq a.1.aI 0) (r a.2)) (fun _ r => r) t

theorem aNoI_eq (t : AtT) (a : RShp t) :
    aNoI t a = RShp.le t a (RShp.collapseI (.const 0) t a) := by
  have hLin : ∀ x : LinB, LinB.le x x = true := fun x => by
    simp only [LinB.le, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hNat : ∀ x : NatB, Nat.beq x.aI 0 = NatB.le x (FuelTag.collapseI (.const 0) x) := fun x => by
    rw [← fNatLe_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]
    omega
  have hOpt : ∀ x : OptTag, optLeB x x = true := fun x => by cases x <;> rfl
  have hSum : ∀ x : SumTag, sumLeB x x = true := fun x => by cases x <;> rfl
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact (hLin a).symm | _ => rfl
  | unit => rfl
  | bool => cases a <;> rfl
  | nat => exact hNat a
  | opt _ ih => exact (ih a.2).trans (by rw [RShp.le, RShp.collapseI, hOpt, Bool.true_and])
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1) (ih2 a.2))
  | sum _ _ ih1 ih2 =>
      exact (bAnd_eq _ _).trans ((congrArg₂ (· && ·) (ih1 a.2.1) (ih2 a.2.2)).trans
        (by rw [RShp.le, RShp.collapseI, hSum, Bool.true_and]))
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (hNat a.1) (ih a.2))
  | tbl _ ih => exact ih a

/-- Right-nested tuple representation of an atomic shape environment. -/
@[expose, reducible] noncomputable def FAtEnv : List AtT → Type
  | [] => Unit
  | t :: Γ => RShp t × FAtEnv Γ

/-- Convert an atomic `REnv Γ` into a tuple-encoded `FAtEnv Γ`. -/
@[expose] noncomputable def fAtEnvOfREnv : ∀ {Γ : List AtT}, REnv Γ → FAtEnv Γ
  | [], .nil => ()
  | _ :: _, .cons a ε => (a, fAtEnvOfREnv ε)

/-- Fast `@Var.rec` variable lookup in a tuple-encoded atomic `FAtEnv Γ`. -/
@[expose] noncomputable def fAtEnvGet {Γ : List AtT} {t : AtT} (v : Var Γ t) : FAtEnv Γ → RShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => FAtEnv Γ → RShp t)
    (fun ε => ε.1) (fun _ ih ε => ih ε.2) Γ t v

theorem fAtEnvGet_ofREnv : ∀ {Γ : List AtT} {t : AtT} (v : Var Γ t) (ε : REnv Γ),
    fAtEnvGet v (fAtEnvOfREnv ε) = ε.get v
  | _ :: _, _, .zero, .cons _ _ => rfl
  | _ :: _, _, .succ v, .cons _ ε => fAtEnvGet_ofREnv v ε

/-- Fast check that every entry of an atomic `FAtEnv Γ` has zero iteration-index (`I`) coefficient. -/
@[expose] noncomputable def fAtEnvNoI : ∀ {Γ : List AtT}, FAtEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => bAnd (aNoI t a) (fAtEnvNoI ε)

theorem fAtEnvNoI_ofREnv : ∀ {Γ : List AtT} (ε : REnv Γ),
    fAtEnvNoI (fAtEnvOfREnv ε) = ε.noI
  | [], .nil => rfl
  | t :: _, .cons a ε => by
      change bAnd (aNoI t a) (fAtEnvNoI (fAtEnvOfREnv ε)) =
        (RShp.le t a (RShp.collapseI (.const 0) t a) && ε.noI)
      rw [bAnd_eq, aNoI_eq, fAtEnvNoI_ofREnv ε]

/-! ## §5. Fast Legacy & Atomic Certificate Checkers -/

/-- Fast legacy single-output shape & work checker matching `checkWp1`. -/
@[expose] noncomputable def checkWp1L {t : PT} (outS : LShp t) (c0 cOn cRo cCap : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => bAnd (lLeF t s outS) (fWpOkG c0 0 cOn 0 cRo cCap wp)
  | _ => false

/-- Fast legacy paired-output shape & work checker matching `checkWp2`. -/
@[expose] noncomputable def checkWp2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2)
    (c0 cOn cRo cCap : ℕ) : Option ((LShp t1 × LShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      bAnd (lLeF t1 s1 out1) (bAnd (lLeF t2 s2 out2) (fWpOkG c0 0 cOn 0 cRo cCap wp))
  | _ => false

/-- Fast legacy single-output checker with linear `M` work bound matching `checkWpM`. -/
@[expose] noncomputable def checkWpML {t : PT} (outS : LShp t) (c0 cM cOn cRo cCap : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => bAnd (lLeF t s outS) (fWpOkG c0 cM cOn 0 cRo cCap wp)
  | _ => false

/-- Fast legacy single-output quadratic-work checker matching `checkWp1Q`. -/
@[expose] noncomputable def checkWp1QL {t : PT} (outS : LShp t) (c0 cOn cOn2 cRo cCap : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => bAnd (lLeF t s outS) (fWpOkG c0 0 cOn cOn2 cRo cCap wp)
  | _ => false

/-- Fast legacy short-answer checker matching `checkShort`. -/
@[expose] noncomputable def checkShortL {t : PT} : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

/-- Fast legacy single-output honest-shape checker matching `checkHon1`. -/
@[expose] noncomputable def checkHon1L {t : PT} (outS : LShp t) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => lLeF t s outS
  | _ => false

/-- Fast legacy paired-output honest-shape checker matching `checkHon2`. -/
@[expose] noncomputable def checkHon2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2) :
    Option ((LShp t1 × LShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => bAnd (lLeF t1 s1 out1) (lLeF t2 s2 out2)
  | _ => false

/-- Fast legacy finish-phase checker matching `checkFin`. -/
@[expose] noncomputable def checkFinL (c0 cOn cOn2 : ℕ) :
    Option (LShp .bool × WorkP × List FuelTag) → Bool
  | some (_, wp, []) => fWpOkG c0 0 cOn cOn2 0 0 wp
  | _ => false

theorem checkWp1_map_toR {t : PT} (outS : RShp (embedTy t)) (c0 c1 c2 c3 : ℕ)
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkWp1 outS c0 c1 c2 c3 (x.map (fun r => (lToR t r.1, r.2))) =
      checkWp1L (lOfR t outS) c0 c1 c2 c3 x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkWp1, checkWp1L, wpOk, ← fWpOkG_eq, bAnd_eq]
    rw [← lToR_ofR t outS, ← lLeF_toR, lOfR_toR]
  · rfl

theorem checkWp2_map_toR {t1 t2 : PT} (out1 : RShp (embedTy t1)) (out2 : RShp (embedTy t2))
    (c0 c1 c2 c3 : ℕ) (x : Option (LShp (.prod t1 t2) × WorkP × List FuelTag)) :
    checkWp2 out1 out2 c0 c1 c2 c3 (x.map (fun r => (lToR (.prod t1 t2) r.1, r.2))) =
      checkWp2L (lOfR t1 out1) (lOfR t2 out2) c0 c1 c2 c3 x := by
  rcases x with _ | ⟨⟨s1, s2⟩, wp, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkWp2, checkWp2L, wpOk, lToR_prod, ← fWpOkG_eq, bAnd_eq, Bool.and_assoc]
    rw [← lToR_ofR t1 out1, ← lToR_ofR t2 out2, ← lLeF_toR, ← lLeF_toR, lOfR_toR, lOfR_toR]
  · rfl

theorem checkWpM_map_toR {t : PT} (outS : RShp (embedTy t)) (c0 cM cOn cRo cCap : ℕ)
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkWpM outS c0 cM cOn cRo cCap (x.map (fun r => (lToR t r.1, r.2))) =
      checkWpML (lOfR t outS) c0 cM cOn cRo cCap x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkWpM, checkWpML, wpOkM, ← fWpOkG_eq, bAnd_eq]
    rw [← lToR_ofR t outS, ← lLeF_toR, lOfR_toR]
  · rfl

theorem checkWp1Q_map_toR {t : PT} (outS : RShp (embedTy t)) (c0 cOn cOn2 cRo cCap : ℕ)
    (x : Option (LShp t × WorkP × List FuelTag)) :
    (match x.map (fun r => (lToR t r.1, r.2)) with
      | some (s, wp, []) => RShp.le (embedTy t) s outS && wpOkQ c0 cOn cOn2 cRo cCap wp
      | _ => false) = checkWp1QL (lOfR t outS) c0 cOn cOn2 cRo cCap x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkWp1QL, wpOkQ, ← fWpOkG_eq, bAnd_eq]
    rw [← lToR_ofR t outS, ← lLeF_toR, lOfR_toR]
  · rfl

theorem checkShort_map_toR {t : PT} (x : Option (LShp t × WorkP × List FuelTag)) :
    checkShort (x.map (fun r => (lToR t r.1, r.2))) = checkShortL x := by
  rcases x with _ | ⟨_, _, _ | ⟨_, _⟩⟩ <;> rfl

theorem checkHon1_map_toR {t : PT} (outS : RShp (embedTy t))
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkHon1 outS (x.map (fun r => (lToR t r.1, r.2))) = checkHon1L (lOfR t outS) x := by
  rcases x with _ | ⟨s, _, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkHon1, checkHon1L]
    rw [← lToR_ofR t outS, ← lLeF_toR, lOfR_toR]
  · rfl

theorem checkHon2_map_toR {t1 t2 : PT} (out1 : RShp (embedTy t1)) (out2 : RShp (embedTy t2))
    (x : Option (LShp (.prod t1 t2) × WorkP × List FuelTag)) :
    checkHon2 out1 out2 (x.map (fun r => (lToR (.prod t1 t2) r.1, r.2))) =
      checkHon2L (lOfR t1 out1) (lOfR t2 out2) x := by
  rcases x with _ | ⟨⟨s1, s2⟩, _, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkHon2, checkHon2L, lToR_prod, bAnd_eq]
    rw [← lToR_ofR t1 out1, ← lToR_ofR t2 out2, ← lLeF_toR, ← lLeF_toR, lOfR_toR, lOfR_toR]
  · rfl

theorem checkFin_map_toR (c0 cOn cOn2 : ℕ) (x : Option (LShp .bool × WorkP × List FuelTag)) :
    checkFin c0 cOn cOn2 (x.map (fun r => (lToR .bool r.1, r.2))) = checkFinL c0 cOn cOn2 x := by
  rcases x with _ | ⟨_, wp, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [Option.map, checkFin, checkFinL, wpOkFin, ← fWpOkG_eq]
  · rfl

/-- Fast atomic single-output shape & work checker matching `checkWp1`. -/
@[expose] noncomputable def checkWp1A {t : AtT} (outS : RShp t) (c0 cOn cRo cCap : ℕ) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => bAnd (aLeF t s outS) (fWpOkG c0 0 cOn 0 cRo cCap wp)
  | _ => false

/-- Fast atomic paired-output shape & work checker matching `checkWp2`. -/
@[expose] noncomputable def checkWp2A {t1 t2 : AtT} (out1 : RShp t1) (out2 : RShp t2)
    (c0 cOn cRo cCap : ℕ) : Option ((RShp t1 × RShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      bAnd (aLeF t1 s1 out1) (bAnd (aLeF t2 s2 out2) (fWpOkG c0 0 cOn 0 cRo cCap wp))
  | _ => false

/-- Fast atomic short-answer checker matching `checkShort`. -/
@[expose] noncomputable def checkShortA {t : AtT} : Option (RShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

/-- Fast atomic single-output honest-shape checker matching `checkHon1`. -/
@[expose] noncomputable def checkHon1A {t : AtT} (outS : RShp t) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => aLeF t s outS
  | _ => false

/-- Fast atomic paired-output honest-shape checker matching `checkHon2`. -/
@[expose] noncomputable def checkHon2A {t1 t2 : AtT} (out1 : RShp t1) (out2 : RShp t2) :
    Option ((RShp t1 × RShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => bAnd (aLeF t1 s1 out1) (aLeF t2 s2 out2)
  | _ => false

theorem checkWp1_eq_A {t : AtT} (outS : RShp t) (c0 c1 c2 c3 : ℕ)
    (x : Option (RShp t × WorkP × List FuelTag)) :
    checkWp1 outS c0 c1 c2 c3 x = checkWp1A outS c0 c1 c2 c3 x := by
  rcases x with _ | ⟨_, _, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [checkWp1, checkWp1A, wpOk, ← fWpOkG_eq, ← aLeF_eq, bAnd_eq]
  · rfl

theorem checkWp2_eq_A {t1 t2 : AtT} (out1 : RShp t1) (out2 : RShp t2) (c0 c1 c2 c3 : ℕ)
    (x : Option (RShp (.prod t1 t2) × WorkP × List FuelTag)) :
    checkWp2 out1 out2 c0 c1 c2 c3 x = checkWp2A out1 out2 c0 c1 c2 c3 x := by
  rcases x with _ | ⟨⟨_, _⟩, _, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [checkWp2, checkWp2A, wpOk, ← fWpOkG_eq, ← aLeF_eq, bAnd_eq, Bool.and_assoc]
  · rfl

theorem checkShort_eq_A {t : AtT} (x : Option (RShp t × WorkP × List FuelTag)) :
    checkShort x = checkShortA x := by
  rcases x with _ | ⟨_, _, _ | ⟨_, _⟩⟩ <;> rfl

theorem checkHon1_eq_A {t : AtT} (outS : RShp t) (x : Option (RShp t × WorkP × List FuelTag)) :
    checkHon1 outS x = checkHon1A outS x := by
  rcases x with _ | ⟨_, _, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [checkHon1, checkHon1A, ← aLeF_eq]
  · rfl

theorem checkHon2_eq_A {t1 t2 : AtT} (out1 : RShp t1) (out2 : RShp t2)
    (x : Option (RShp (.prod t1 t2) × WorkP × List FuelTag)) :
    checkHon2 out1 out2 x = checkHon2A out1 out2 x := by
  rcases x with _ | ⟨⟨_, _⟩, _, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [checkHon2, checkHon2A, ← aLeF_eq, bAnd_eq]
  · rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
