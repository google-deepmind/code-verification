/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastHelpers
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers

/-!
# `StepStateEquiv`-Congruence for Fast AArch64 Atom Bridge Checkers (`ProofLib.Arm64.V4.Arm64AtomBridge.StepStateEquiv`)

Proves `StepStateEquiv` (pointwise `LocMap` lookup equivalence with identical `spOffset`,
`savedMap`, `retState`, and `spills`) congruence for `checkArm64AtomBlockInsnsFastLoop` and its
constituent instruction, terminator, fallthrough, memory-extension, and non-reloc step checkers.

- **Layer / Role**: AArch64 V4 L0 → L1 fast checker congruence (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep.ObjLink

public section

/-! ## 1. Equivalence Relations & Core Combinators -/

/-- Equivalence of two `Option Arm64StepState` results up to `StepStateEquiv`. -/
inductive OptStEquiv : Option Arm64StepState → Option Arm64StepState → Prop where
  | none : OptStEquiv none none
  | some {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2) : OptStEquiv (some s1) (some s2)

/-- Equivalence of two `Option (Arm64StepState × α)` results up to `StepStateEquiv` with equal
    payload. -/
inductive OptStateEquiv {α : Type} :
    Option (Arm64StepState × α) → Option (Arm64StepState × α) → Prop where
  | none : OptStateEquiv none none
  | some {s1 s2 : Arm64StepState} {a : α} (h : StepStateEquiv s1 s2) :
      OptStateEquiv (some (s1, a)) (some (s2, a))

/-- Equivalence of two `NonRelocStepRes` results up to `StepStateEquiv`. -/
inductive NonRelocStepResEquiv : NonRelocStepRes → NonRelocStepRes → Prop where
  | step1 {st1 st2 : Arm64StepState} {fs : List Int} {d64 : List (Arm64Loc × Int)} {ops : List Op}
      (h : StepStateEquiv st1 st2) :
      NonRelocStepResEquiv (.step1 st1 fs d64 ops) (.step1 st2 fs d64 ops)
  | probe5 {rem : List (BitVec 8)} {st1 st2 : Arm64StepState} {ops : List Op}
      (h : StepStateEquiv st1 st2) :
      NonRelocStepResEquiv (.probe5 rem st1 ops) (.probe5 rem st2 ops)
  | goMulti {extra : Nat} {rem : List (BitVec 8)} {st1 st2 : Arm64StepState} {fs : List Int}
      (h : StepStateEquiv st1 st2) :
      NonRelocStepResEquiv (.goMulti extra rem st1 fs) (.goMulti extra rem st2 fs)
  | fail : NonRelocStepResEquiv .fail .fail

private inductive OptLocEquiv : Option (LocMap Arm64Loc) → Option (LocMap Arm64Loc) → Prop where
  | none : OptLocEquiv none none
  | some {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) : OptLocEquiv (some m1) (some m2)

private inductive OptLocPairEquiv {α : Type} :
    Option (LocMap Arm64Loc × α) → Option (LocMap Arm64Loc × α) → Prop where
  | none : OptLocPairEquiv none none
  | some {m1 m2 : LocMap Arm64Loc} {a : α} (h : LocMapEquiv m1 m2) :
      OptLocPairEquiv (some (m1, a)) (some (m2, a))

private inductive OptPayloadStEquiv {α : Type} :
    Option (α × Arm64StepState) → Option (α × Arm64StepState) → Prop where
  | none : OptPayloadStEquiv none none
  | some {a : α} {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2) :
      OptPayloadStEquiv (some (a, s1)) (some (a, s2))

private theorem decEq_eq {α : Type} (d1 d2 : DecidableEq α) : d1 = d2 :=
  funext fun a => funext fun b => Subsingleton.elim (d1 a b) (d2 a b)

private theorem LocMapEquiv.lookup {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq m1 l =
    @LocMap.lookup Arm64Loc arm64LocDecEq m2 l := by
  have hr := h.resolveLocs [l]
  simp only [ProofLib.V4.L1.resolveLocs] at hr
  cases h1 : @LocMap.lookup Arm64Loc arm64LocDecEq m1 l <;>
    cases h2 : @LocMap.lookup Arm64Loc arm64LocDecEq m2 l <;>
    simp [h1, h2] at hr ⊢
  exact hr

private theorem LocMapEquiv.of_lookup {m1 m2 : LocMap Arm64Loc}
    (h : ∀ l : Arm64Loc, @LocMap.lookup Arm64Loc arm64LocDecEq m1 l =
      @LocMap.lookup Arm64Loc arm64LocDecEq m2 l) : LocMapEquiv m1 m2 := by
  let s1 : Arm64StepState := ⟨m1, 0, [], .inReg, []⟩
  let s2 : Arm64StepState := ⟨m2, 0, [], .inReg, []⟩
  let fst := FastStepState.ofStepState s1
  have hRel1 : FastStepState.Rel fst s1 := FastStepState.rel_ofStepState s1
  have hRel2 : FastStepState.Rel fst s2 := by
    rcases hRel1 with ⟨⟨hWf, hL⟩, hSp, hSaved, hMask, hRet, hSpills⟩
    exact ⟨⟨hWf, fun l => (hL l).trans (h l)⟩, hSp, hSaved, hMask, hRet, hSpills⟩
  exact (FastStepState.toStepState_equiv hRel1).locEq.symm.trans
    (FastStepState.toStepState_equiv hRel2).locEq

private theorem LocMapEquiv.lookup_inst {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (d : DecidableEq Arm64Loc) (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc d m1 l = @LocMap.lookup Arm64Loc d m2 l := by
  rw [decEq_eq d arm64LocDecEq]; exact h.lookup l

private theorem LocMapEquiv.set_inst {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (d : DecidableEq Arm64Loc) (l : Arm64Loc) (v : VarId) :
    LocMapEquiv (@LocMap.set Arm64Loc d m1 l v) (@LocMap.set Arm64Loc d m2 l v) := by
  rw [decEq_eq d arm64LocDecEq]; exact h.set l v

private theorem LocMapEquiv.kill_inst {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (d : DecidableEq Arm64Loc) (l : Arm64Loc) :
    LocMapEquiv (@LocMap.kill Arm64Loc d m1 l) (@LocMap.kill Arm64Loc d m2 l) := by
  rw [decEq_eq d arm64LocDecEq]; exact h.kill l

private theorem StepStateEquiv.refl (s : Arm64StepState) : StepStateEquiv s s :=
  ⟨LocMapEquiv.refl _, rfl, rfl, rfl, rfl⟩

private theorem StepStateEquiv.symm {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2) :
    StepStateEquiv s2 s1 :=
  ⟨h.locEq.symm, h.spEq.symm, h.savedEq.symm, h.retEq.symm, h.spillsEq.symm⟩

private theorem StepStateEquiv.trans {s1 s2 s3 : Arm64StepState}
    (h1 : StepStateEquiv s1 s2) (h2 : StepStateEquiv s2 s3) : StepStateEquiv s1 s3 :=
  ⟨h1.locEq.trans h2.locEq, h1.spEq.trans h2.spEq, h1.savedEq.trans h2.savedEq,
   h1.retEq.trans h2.retEq, h1.spillsEq.trans h2.spillsEq⟩

private theorem OptStEquiv.orElse {o1 o2 p1 p2 : Option Arm64StepState}
    (ho : OptStEquiv o1 o2) (hp : OptStEquiv p1 p2) :
    OptStEquiv (match o1 with | Option.some s => Option.some s | Option.none => p1)
               (match o2 with | Option.some s => Option.some s | Option.none => p2) := by
  cases ho with
  | some h => exact .some h
  | none => exact hp

private theorem OptStateEquiv.orElse {α : Type} {o1 o2 p1 p2 : Option (Arm64StepState × α)}
    (ho : OptStateEquiv o1 o2) (hp : OptStateEquiv p1 p2) :
    OptStateEquiv (match o1 with | Option.some x => Option.some x | Option.none => p1)
                  (match o2 with | Option.some x => Option.some x | Option.none => p2) := by
  cases ho with
  | some h => exact .some h
  | none => exact hp

private theorem ite_rel {α : Type} {R : α → α → Prop} {b : Bool} {a1 a2 c1 c2 : α}
    (ht : b = true → R a1 a2) (hf : b = false → R c1 c2) :
    R (if b then a1 else c1) (if b then a2 else c2) := by
  cases hb : b
  · exact hf hb
  · exact ht hb

private theorem dite_rel {α : Type} {R : α → α → Prop} {p : Prop} [Decidable p]
    {a1 a2 : p → α} {c1 c2 : ¬p → α}
    (ht : ∀ h, R (a1 h) (a2 h)) (hf : ∀ h, R (c1 h) (c2 h)) :
    R (if h : p then a1 h else c1 h) (if h : p then a2 h else c2 h) := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact hf h

private theorem ite_prop {α : Type} {R : α → α → Prop} {p : Prop} [Decidable p]
    {a1 a2 c1 c2 : α} (ht : p → R a1 a2) (hf : ¬p → R c1 c2) :
    R (if p then a1 else c1) (if p then a2 else c2) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

private theorem ite_st {b : Bool} {a1 a2 : Option Arm64StepState}
    (ht : b = true → OptStEquiv a1 a2) :
    OptStEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem ite_state {α : Type} {b : Bool} {a1 a2 : Option (Arm64StepState × α)}
    (ht : b = true → OptStateEquiv a1 a2) :
    OptStateEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem ite_payloadSt {α : Type} {b : Bool} {a1 a2 : Option (α × Arm64StepState)}
    (ht : b = true → OptPayloadStEquiv a1 a2) :
    OptPayloadStEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem ite_loc {b : Bool} {a1 a2 : Option (LocMap Arm64Loc)}
    (ht : b = true → OptLocEquiv a1 a2) :
    OptLocEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem OptLocEquiv.of_left_none {o1 o2} (h : OptLocEquiv o1 o2)
    (h1 : o1 = Option.none) : o2 = Option.none := by cases h <;> simp_all
private theorem OptLocEquiv.of_left_some {o1 o2 m1} (h : OptLocEquiv o1 o2)
    (h1 : o1 = Option.some m1) : ∃ m2, o2 = Option.some m2 ∧ LocMapEquiv m1 m2 := by
  cases h with | none => cases h1 | some hm => cases h1; exact ⟨_, rfl, hm⟩

private theorem OptLocPairEquiv.of_left_none {α} {o1 o2 : Option (LocMap Arm64Loc × α)}
    (h : OptLocPairEquiv o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  cases h <;> simp_all
private theorem OptLocPairEquiv.of_left_some {α} {o1 o2 : Option (LocMap Arm64Loc × α)}
    {p1 : LocMap Arm64Loc × α} (h : OptLocPairEquiv o1 o2) (h1 : o1 = Option.some p1) :
    ∃ m2, o2 = Option.some (m2, p1.2) ∧ LocMapEquiv p1.1 m2 := by
  cases h with | none => cases h1 | some hm => cases h1; exact ⟨_, rfl, hm⟩

private theorem OptStEquiv.of_left_none {o1 o2} (h : OptStEquiv o1 o2)
    (h1 : o1 = Option.none) : o2 = Option.none := by cases h <;> simp_all
private theorem OptStEquiv.of_left_some {o1 o2 s1} (h : OptStEquiv o1 o2)
    (h1 : o1 = Option.some s1) : ∃ s2, o2 = Option.some s2 ∧ StepStateEquiv s1 s2 := by
  cases h with | none => cases h1 | some hs => cases h1; exact ⟨_, rfl, hs⟩

private theorem OptStateEquiv.of_left_none {α} {o1 o2 : Option (Arm64StepState × α)}
    (h : OptStateEquiv o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  cases h <;> simp_all
private theorem OptStateEquiv.of_left_some {α} {o1 o2 : Option (Arm64StepState × α)}
    {p1 : Arm64StepState × α} (h : OptStateEquiv o1 o2) (h1 : o1 = Option.some p1) :
    ∃ s2, o2 = Option.some (s2, p1.2) ∧ StepStateEquiv p1.1 s2 := by
  cases h with | none => cases h1 | some hs => cases h1; exact ⟨_, rfl, hs⟩

private theorem OptPayloadStEquiv.of_left_none {α} {o1 o2 : Option (α × Arm64StepState)}
    (h : OptPayloadStEquiv o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  cases h <;> simp_all
private theorem OptPayloadStEquiv.of_left_some {α} {o1 o2 : Option (α × Arm64StepState)}
    {p1 : α × Arm64StepState} (h : OptPayloadStEquiv o1 o2) (h1 : o1 = Option.some p1) :
    ∃ s2, o2 = Option.some (p1.1, s2) ∧ StepStateEquiv p1.2 s2 := by
  cases h with | none => cases h1 | some hs => cases h1; exact ⟨_, rfl, hs⟩

private theorem OptLocEquiv.cases_eq {o1 o2 : Option (LocMap Arm64Loc)}
    (h : OptLocEquiv o1 o2) :
    (o1 = Option.none ∧ o2 = Option.none) ∨
      (∃ m1 m2, o1 = Option.some m1 ∧ o2 = Option.some m2 ∧ LocMapEquiv m1 m2) := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some hm => exact Or.inr ⟨_, _, rfl, rfl, hm⟩

private theorem OptLocPairEquiv.cases_eq {α : Type} {o1 o2 : Option (LocMap Arm64Loc × α)}
    (h : OptLocPairEquiv o1 o2) :
    (o1 = Option.none ∧ o2 = Option.none) ∨
      (∃ m1 m2 a, o1 = Option.some (m1, a) ∧ o2 = Option.some (m2, a) ∧ LocMapEquiv m1 m2) := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some hm => exact Or.inr ⟨_, _, _, rfl, rfl, hm⟩

private theorem OptStEquiv.cases_eq {o1 o2 : Option Arm64StepState}
    (h : OptStEquiv o1 o2) :
    (o1 = Option.none ∧ o2 = Option.none) ∨
      (∃ s1 s2, o1 = Option.some s1 ∧ o2 = Option.some s2 ∧ StepStateEquiv s1 s2) := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some hs => exact Or.inr ⟨_, _, rfl, rfl, hs⟩

private theorem OptStateEquiv.cases_eq {α : Type} {o1 o2 : Option (Arm64StepState × α)}
    (h : OptStateEquiv o1 o2) :
    (o1 = Option.none ∧ o2 = Option.none) ∨
      (∃ s1 s2 a, o1 = Option.some (s1, a) ∧ o2 = Option.some (s2, a) ∧ StepStateEquiv s1 s2) := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some hs => exact Or.inr ⟨_, _, _, rfl, rfl, hs⟩

private theorem OptPayloadStEquiv.cases_eq {α : Type} {o1 o2 : Option (α × Arm64StepState)}
    (h : OptPayloadStEquiv o1 o2) :
    (o1 = Option.none ∧ o2 = Option.none) ∨
      (∃ a s1 s2, o1 = Option.some (a, s1) ∧ o2 = Option.some (a, s2) ∧ StepStateEquiv s1 s2) := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some hs => exact Or.inr ⟨_, _, _, rfl, rfl, hs⟩

local macro "elim_opt " e:term " as " x:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             generalize $e = o_
             rcases o_ with _ | $x
             · first | exact .none | exact .fail | rfl
             simp only))

local macro "close_st " h:ident "," hloc:term : tactic =>
  `(tactic| exact .some ⟨$hloc, by first | rfl | exact ($h).spEq,
      by first | rfl | exact ($h).savedEq, by first | rfl | exact ($h).retEq,
      by first | rfl | exact ($h).spillsEq⟩)

local macro "elim_loc " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, h1_, h2_, $h⟩
             · simp only [h1_, h2_]; first | exact .none | exact .fail | rfl
             simp only [h1_, h2_]))

local macro "elim_locPair " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, _, h1_, h2_, $h⟩
             · simp only [h1_, h2_]; first | exact .none | exact .fail | rfl
             simp only [h1_, h2_]))

local macro "elim_st " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, h1_, h2_, $h⟩
             · simp only [h1_, h2_]; first | exact .none | exact .fail | rfl
             simp only [h1_, h2_]))

local macro "elim_state " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, _, h1_, h2_, $h⟩
             · simp only [h1_, h2_]; first | exact .none | exact .fail | rfl
             simp only [h1_, h2_]))

local macro "elim_payloadSt " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, _, h1_, h2_, $h⟩
             · simp only [h1_, h2_]; first | exact .none | exact .fail | rfl
             simp only [h1_, h2_]))

local macro "split_st " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, h1_, h2_, $h⟩ <;> simp only [h1_, h2_]))

local macro "split_state " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, _, h1_, h2_, $h⟩ <;> simp only [h1_, h2_]))

local macro "split_payloadSt " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             rcases ($e).cases_eq with ⟨h1_, h2_⟩ | ⟨_, _, _, h1_, h2_, $h⟩ <;> simp only [h1_, h2_]))

local macro "split_same" : tactic =>
  `(tactic| (try dsimp +zetaHave only
             split
             all_goals (
               (try (rename_i heq_; simp only [heq_]))
               (try first | exact .none | exact .fail | rfl))))

local macro "step_opt " e:term " as " h:ident : tactic =>
  `(tactic| (try dsimp +zetaHave only
             split
             all_goals (
               rename_i heq_
               first
               | (have h2_ := ($e).of_left_none heq_
                  simp only [h2_]
                  (try first | exact .none | exact .fail | rfl))
               | (obtain ⟨_, h2_, $h⟩ := ($e).of_left_some heq_
                  (try dsimp only at h2_ $h)
                  simp only [h2_]))))

private theorem locMap_lookup_filter_key (m : LocMap Arm64Loc) (P : Arm64Loc → Bool)
    (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (m.filter fun p => P p.1) l =
      if P l then @LocMap.lookup Arm64Loc arm64LocDecEq m l else none := by
  induction m with
  | nil => simp [LocMap.lookup]
  | cons p rest ih =>
    rcases p with ⟨l', v'⟩
    simp only [List.filter_cons]
    cases hp : P l' with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih, LocMap.lookup]
        by_cases hPl : P l = true
        · simp only [hPl, ↓reduceIte]
          by_cases heq : l' = l
          · subst heq; simp [hp] at hPl
          · simp [heq]
        · simp [hPl]
    | true =>
        simp only [↓reduceIte, LocMap.lookup]
        by_cases heq : l' = l
        · subst heq; simp [hp]
        · simp [heq, ih]

private theorem LocMapEquiv.filter {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (P : Arm64Loc → Bool) :
    LocMapEquiv (m1.filter fun p => P p.1) (m2.filter fun p => P p.1) :=
  LocMapEquiv.of_lookup fun l => by
    rw [locMap_lookup_filter_key, locMap_lookup_filter_key, h.lookup l]

private theorem canClobberLoc_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (l : Arm64Loc) :
    canClobberLoc cc s1 l = canClobberLoc cc s2 l := by
  simp only [canClobberLoc, h.savedEq, h.retEq]

private theorem locMap_lookup_mem_local {m : LocMap Arm64Loc} {l : Arm64Loc} {v : VarId}
    (h : @LocMap.lookup Arm64Loc arm64LocDecEq m l = some v) : (l, v) ∈ m := by
  induction m with
  | nil => simp [LocMap.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨l', v'⟩
    simp only [LocMap.lookup] at h
    split at h
    · rename_i heq; cases h; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem arm64Lookup_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) (l : Arm64Loc) :
    arm64Lookup m1 l = arm64Lookup m2 l := h.lookup l

private theorem checkLocsVars_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) :
    ∀ ls vs, checkLocsVars m1 ls vs = checkLocsVars m2 ls vs
  | [], [] => rfl
  | l :: ls, v :: vs => by
      simp only [checkLocsVars, arm64Lookup_equiv h l, checkLocsVars_equiv h ls vs]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private theorem checkLocsPrefixVars_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) :
    ∀ ls vs, checkLocsPrefixVars m1 ls vs = checkLocsPrefixVars m2 ls vs
  | ls, [] => by cases ls <;> rfl
  | l :: ls, v :: vs => by
      simp only [checkLocsPrefixVars, arm64Lookup_equiv h l, checkLocsPrefixVars_equiv h ls vs]
  | [], _ :: _ => rfl

private theorem checkTargetArgs_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (tgtLocs : LocMap Arm64Loc) (argVars : List VarId) :
    checkTargetArgs m1 tgtLocs argVars = checkTargetArgs m2 tgtLocs argVars := by
  unfold checkTargetArgs
  exact congrArg tgtLocs.all (funext fun ⟨loc, idx⟩ => by
    cases argVars.reverse[idx]? <;> simp [arm64Lookup_equiv h loc])

private theorem checkBranchTarget_equiv {m1 m2 : LocMap Arm64Loc} {s1 s2 : Arm64StepState}
    (hm : LocMapEquiv m1 m2) (hs : StepStateEquiv s1 s2)
    (mcfg : MachCFG Instr) (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (expectedPc : BitVec 64) (tgt : BlockId) (argVars : List VarId) :
    checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState m1 s1 expectedPc tgt argVars =
    checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState m2 s2 expectedPc tgt argVars := by
  rcases s1 with ⟨_, sp, sv, rt, spl⟩
  rcases s2 with ⟨_, _, _, _, _⟩
  rcases hs with ⟨_, rfl, rfl, rfl, rfl⟩
  simp only [checkBranchTarget, checkTargetArgs_equiv hm]

private theorem arm64HasGprVar_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (v : VarId) : arm64HasGprVar m1 v = arm64HasGprVar m2 v := by
  apply Bool.eq_iff_iff.mpr
  suffices ∀ {a b : LocMap Arm64Loc}, LocMapEquiv a b →
      arm64HasGprVar a v = true → arm64HasGprVar b v = true from
    ⟨this h, this h.symm⟩
  intro a b hab ha
  simp only [arm64HasGprVar, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ha ⊢
  rcases ha with ⟨⟨l, u⟩, _, hGpr, hLk⟩
  have hLkB : arm64Lookup b l = some v := (hab.lookup l).symm.trans hLk
  exact ⟨(l, v), locMap_lookup_mem_local hLkB, hGpr, hLkB⟩

private theorem arm64CbzOps_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (w : RegWidth) (isNonZero : Bool) (rt : Reg) :
    arm64CbzOps w isNonZero rt m1 = arm64CbzOps w isNonZero rt m2 := by
  cases rt with
  | xzr | sp => rfl
  | gpr idx =>
      unfold arm64CbzOps
      cases arm64GprLoc? (.gpr idx) with
      | none => rfl
      | some loc => simp only [arm64Lookup_equiv h loc]

private theorem arm64TbzOps_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (isNonZero : Bool) (rt : Reg) (bitPos : Nat) :
    arm64TbzOps isNonZero rt bitPos m1 = arm64TbzOps isNonZero rt bitPos m2 := by
  unfold arm64TbzOps
  cases rt with
  | xzr | sp => rfl
  | gpr idx =>
      cases arm64GprLoc? (.gpr idx) with
      | none => simp only
      | some loc => simp only [arm64Lookup_equiv h loc]

private theorem checkFallthroughUndefLocMap_equiv (tgtLocs : LocMap Arm64Loc)
    (revArgs : List VarId) :
    ∀ (ops : List Op) {m1 m2 : LocMap Arm64Loc}, LocMapEquiv m1 m2 →
      OptLocEquiv (checkFallthroughUndefLocMap tgtLocs revArgs m1 ops)
                  (checkFallthroughUndefLocMap tgtLocs revArgs m2 ops)
  | [], _, _, h => .some h
  | op :: rest, m1, m2, h => by
      cases op with
      | undef ty =>
          simp only [checkFallthroughUndefLocMap]
          elim_opt findFallthroughUndefLoc revArgs rest.length ty tgtLocs as loc
          exact checkFallthroughUndefLocMap_equiv tgtLocs revArgs rest ((h.shift 1).set loc 0)
      | _ => exact .none

private theorem lookupRegOps_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) (r : Reg) :
    lookupRegOps m1 r = lookupRegOps m2 r := by
  cases r with
  | xzr => rfl
  | sp | gpr _ =>
      unfold lookupRegOps
      cases arm64RegOrSpLoc? _ with
      | none => rfl
      | some loc => simp only [h.lookup loc]

private theorem lookupReg32Op_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) (r : Reg) :
    lookupReg32Op m1 r = lookupReg32Op m2 r := by
  cases r with
  | xzr => rfl
  | sp | gpr _ =>
      unfold lookupReg32Op
      cases arm64GprLoc? _ with
      | none => rfl
      | some loc => simp only [h.lookup loc]

private theorem checkAddrOps_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (addr : AddrMode) (accessW : MemW) (ops : List Op) :
    checkAddrOps s1 addr accessW ops = checkAddrOps s2 addr accessW ops := by
  rcases s1 with ⟨lm1, sp, sv, rt, spl⟩
  rcases s2 with ⟨lm2, _, _, _, _⟩
  rcases h with ⟨hLoc, rfl, rfl, rfl, rfl⟩
  cases addr with
  | Offset base imm | UnscaledOffset base imm =>
      simp only [checkAddrOps, lookupRegOps_equiv hLoc base]
      cases lookupRegOps lm2 base with
      | none => rfl
      | some p => cases base <;> simp only [checkSpillDemotePrefix]
  | PreIndex base imm | PostIndex base imm =>
      simp only [checkAddrOps, lookupRegOps_equiv hLoc base]
  | RegOffset base index ext amount =>
      simp only [checkAddrOps, lookupRegOps_equiv hLoc base, lookupRegOps_equiv hLoc index]

private theorem checkAddrWbUpdate_equiv {s1 s2 : Arm64StepState} {lm1 lm2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hlm : LocMapEquiv lm1 lm2)
    (cc : CallConv Arm64Loc) (addr : AddrMode) (wbVar? : Option VarId) :
    OptLocPairEquiv (checkAddrWbUpdate cc s1 addr lm1 wbVar?)
                    (checkAddrWbUpdate cc s2 addr lm2 wbVar?) := by
  cases addr <;> cases wbVar? <;> simp only [checkAddrWbUpdate, hs.savedEq, hs.spEq, canClobberLoc_equiv hs] <;>
    try exact .none
  all_goals try exact .some hlm
  all_goals (
    rename_i base imm wbV
    cases base with
    | sp => exact ite_rel (fun _ => .none) (fun _ => .some (hlm.set .sp wbV))
    | xzr => exact .some hlm
    | gpr idx =>
        simp only
        split
        · exact .some hlm
        · exact ite_rel (fun _ => .some (hlm.set _ wbV)) (fun _ => .none))

private theorem checkGprWriteUpdate_equiv {s1 s2 : Arm64StepState} {lm1 lm2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hlm : LocMapEquiv lm1 lm2)
    (cc : CallConv Arm64Loc) (rt : Reg) (valVar : VarId) :
    OptLocEquiv (checkGprWriteUpdate cc s1 rt lm1 valVar)
                (checkGprWriteUpdate cc s2 rt lm2 valVar) := by
  cases rt with
  | sp => exact .none
  | xzr => exact .some hlm
  | gpr idx =>
      simp only [checkGprWriteUpdate, canClobberLoc_equiv hs]
      cases arm64GprLoc? (.gpr idx) with
      | none => exact .some hlm
      | some loc => exact ite_loc fun _ => .some (hlm.set loc valVar)

private theorem checkVRegWriteUpdate_equiv {s1 s2 : Arm64StepState} {lm1 lm2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hlm : LocMapEquiv lm1 lm2)
    (cc : CallConv Arm64Loc) (vt : VReg) (valVar : VarId) :
    OptLocEquiv (checkVRegWriteUpdate cc s1 vt lm1 valVar)
                (checkVRegWriteUpdate cc s2 vt lm2 valVar) := by
  simp only [checkVRegWriteUpdate, canClobberLoc_equiv hs]
  exact ite_loc fun _ => .some (hlm.set (Arm64Loc.ofVReg vt) valVar)

/-! ## 2. `Arm64RulesAlu` Congruence -/

private theorem aluReadReg_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (w : W) (allowSp : Bool) (r : Reg) (ops : List Op) :
    aluReadReg w allowSp r m1 ops = aluReadReg w allowSp r m2 ops := by
  unfold aluReadReg
  split
  · rfl
  · cases (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) with
    | none => rfl
    | some loc => simp only [h.lookup loc]

private theorem aluExtendReg_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (dstW : W) (r : Reg) (ext : ExtendType) (ops : List Op) :
    aluExtendReg dstW r ext m1 ops = aluExtendReg dstW r ext m2 ops := by
  unfold aluExtendReg
  simp only [aluReadReg_equiv h]

private theorem aluBitfieldOps_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (w : RegWidth) (op : BitfieldOp) (rn : Reg) (immr imms : Nat) :
    aluBitfieldOps w op rn immr imms m1 = aluBitfieldOps w op rn immr imms m2 := by
  unfold aluBitfieldOps
  cases op <;> simp only [aluReadReg_equiv h]

private theorem aluBfmOps_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (w : RegWidth) (rd rn : Reg) (immr imms : Nat) :
    aluBfmOps w rd rn immr imms m1 = aluBfmOps w rd rn immr imms m2 := by
  unfold aluBfmOps
  simp only [aluReadReg_equiv h]

private theorem aluExtrOps_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (w : RegWidth) (rn rm : Reg) (lsb : Nat) :
    aluExtrOps w rn rm lsb m1 = aluExtrOps w rn rm lsb m2 := by
  unfold aluExtrOps
  simp only [aluReadReg_equiv h]

private theorem aluDataProc1Ops_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (w : RegWidth) (op : DataProc1Op) (rn : Reg) :
    aluDataProc1Ops w op rn m1 = aluDataProc1Ops w op rn m2 := by
  unfold aluDataProc1Ops
  simp only [aluReadReg_equiv h]

private theorem arm64AluGprCheck_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (rd : Reg) (ops : List Op) (expOps? : Option (List Op)) :
    OptStEquiv (arm64AluGprCheck cc rd s1 ops expOps?)
               (arm64AluGprCheck cc rd s2 ops expOps?) := by
  simp only [arm64AluGprCheck, h.savedEq, h.retEq]
  refine ite_rel (fun _ => ite_st fun _ => .some h) (fun _ => ?_)
  elim_opt arm64GprLoc? rd as dst
  refine ite_st fun _ => ?_
  elim_opt expOps? as expOps
  exact ite_st fun _ => by close_st h, (h.locEq.shift ops.length).set dst 0

private theorem checkArm64IslandOp_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (lm : LeakModel) (insn : _root_.Arm64.Instr) (op : Op) :
    OptLocEquiv (checkArm64IslandOp lm insn m1 op) (checkArm64IslandOp lm insn m2 op) := by
  unfold checkArm64IslandOp
  cases arm64RawClassify insn <;> cases op <;> try exact .none
  rename_i p r' argVars
  rcases p with ⟨r, inLocs, outLocs⟩
  refine ite_loc fun _ => ?_
  rw [h.resolveLocs inLocs]
  cases arm64RawTable r <;> cases @resolveLocs Arm64Loc arm64LocDecEq m2 inLocs <;> try exact .none
  refine ite_loc fun _ => ?_
  rename_i val _ _
  rcases val with ⟨_eff, timing, retTys⟩
  cases lm <;> cases timing <;> try exact .none
  all_goals exact .some (h.pushLocs outLocs)

private theorem checkArm64SimdInsDupPure_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : VReg) (ops : List Op) :
    OptStEquiv (checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd s1 ops)
               (checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd s2 ops) := by
  have hLoc := h.locEq
  simp only [checkArm64SimdInsDupPure, h.savedEq, h.retEq]
  cases simdInsDupKind? q op imm5 imm4 with
  | none => exact .none
  | some k =>
      cases k with
      | insElem =>
          refine ite_st fun _ => ite_st fun _ => ?_
          rw [hLoc.lookup (Arm64Loc.ofVReg rd), hLoc.lookup (Arm64Loc.ofVReg rn)]
          cases @LocMap.lookup Arm64Loc arm64LocDecEq s2.locMap (Arm64Loc.ofVReg rd) <;>
            cases @LocMap.lookup Arm64Loc arm64LocDecEq s2.locMap (Arm64Loc.ofVReg rn) <;>
            try exact .none
          exact ite_st fun _ => by close_st h, (hLoc.shift 1).set (Arm64Loc.ofVReg rd) 0
      | dupGpr =>
          exact ite_st fun _ => ite_st fun _ => ite_st fun _ => by
            close_st h, (hLoc.shift 1).set (Arm64Loc.ofVReg rd) 0
      | insGpr =>
          refine ite_st fun _ => ite_st fun _ => ?_
          rw [hLoc.lookup (Arm64Loc.ofVReg rd)]
          elim_opt @LocMap.lookup Arm64Loc arm64LocDecEq s2.locMap (Arm64Loc.ofVReg rd) as vdVar
          exact ite_st fun _ => by close_st h, (hLoc.shift 2).set (Arm64Loc.ofVReg rd) 0
      | umov | smov => exact ite_st fun _ => ite_st fun _ => .some h
      | dupElem => exact .none

private theorem checkArm64AluIslandFallback_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (ops : List Op) :
    OptStEquiv (checkArm64AluIslandFallback lm cc insn s1 ops)
               (checkArm64AluIslandFallback lm cc insn s2 ops) := by
  simp only [checkArm64AluIslandFallback, h.savedEq, h.retEq]
  cases ops with
  | nil => exact .none
  | cons op tail =>
      cases tail with
      | cons _ _ => exact .none
      | nil =>
          elim_opt arm64RawClassify insn as p
          refine ite_st fun _ => ?_
          elim_loc checkArm64IslandOp_equiv h.locEq lm insn op as hlm'
          close_st h, hlm'

private theorem checkArm64AluInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr) (ops : List Op) :
    OptStEquiv (checkArm64AluInsn lm cc insn s1 ops)
               (checkArm64AluInsn lm cc insn s2 ops) := by
  have hLoc := h.locEq
  have hIsland := checkArm64AluIslandFallback_equiv h lm cc insn ops
  cases insn with
  | nop | hint _ =>
      simp only [checkArm64AluInsn]; exact ite_st fun _ => .some h
  | prfm _ _ | prfmLit _ _ =>
      simp only [checkArm64AluInsn]
      cases lm with
      | erased => exact ite_st fun _ => .some h
      | traced => exact .none
  | barrier crm op2 =>
      simp only [checkArm64AluInsn]; exact ite_rel (fun _ => .none) (fun _ => ite_st fun _ => .some h)
  | sysReg isRead sysreg rt =>
      cases isRead with
      | false => exact hIsland
      | true =>
          by_cases hSys : sysreg = 0x5e82#15
          · subst hSys; simp only [checkArm64AluInsn]; exact arm64AluGprCheck_equiv h cc rt ops _
          · unfold checkArm64AluInsn
            split <;> first
              | (rename_i heq; cases heq <;> exact absurd rfl hSys)
              | exact hIsland
  | addSubImm w op rd rn imm12 shift12 =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      cases op <;> first | exact .none | exact arm64AluGprCheck_equiv h cc rd ops _
  | addSubShift w op rd rn rm sh amt =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      cases op <;> first | exact .none | exact arm64AluGprCheck_equiv h cc rd ops _
  | addSubExt w op rd rn rm ext amt =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc, aluExtendReg_equiv hLoc]
      cases op <;> try exact .none
      all_goals exact ite_st fun _ => arm64AluGprCheck_equiv h cc rd ops _
  | logicalImm w op rd rn mask =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      cases op <;> try exact .none
      all_goals exact arm64AluGprCheck_equiv h cc rd ops _
  | logicalShift w op rd rn rm sh amt =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      cases op <;> try exact .none
      all_goals exact arm64AluGprCheck_equiv h cc rd ops _
  | dataProc2 w op rd rn rm =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      exact arm64AluGprCheck_equiv h cc rd ops _
  | dataProc3 w op rd rn rm ra =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      cases op with
      | MADD | MSUB => exact arm64AluGprCheck_equiv h cc rd ops _
      | SMADDL | SMSUBL | UMADDL | UMSUBL =>
          cases w <;> first | exact .none | exact arm64AluGprCheck_equiv h cc rd ops _
      | SMULH | UMULH =>
          cases ops with
          | cons op0 tail =>
              cases op0 with
              | isaRaw r' args =>
                  cases tail with
                  | nil =>
                      simp only [h.savedEq, h.retEq]
                      split_same
                      refine ite_st fun _ => ?_
                      step_opt checkArm64IslandOp_equiv hLoc lm _ (.isaRaw r' args) as hlm'
                      close_st h, hlm'
                  | cons _ _ => cases w <;> first | exact .none | exact arm64AluGprCheck_equiv h cc rd _ _
              | _ => cases w <;> first | exact .none | exact arm64AluGprCheck_equiv h cc rd _ _
          | nil => cases w <;> first | exact .none | exact arm64AluGprCheck_equiv h cc rd [] _
  | moveWide w op rd imm16 hw =>
      simp only [checkArm64AluInsn, aluReadReg_equiv hLoc]
      exact arm64AluGprCheck_equiv h cc rd ops _
  | bitfield w op rd rn immr imms =>
      simp only [checkArm64AluInsn, aluBfmOps_equiv hLoc, aluBitfieldOps_equiv hLoc]
      exact arm64AluGprCheck_equiv h cc rd ops _
  | extr w rd rn rm lsb =>
      simp only [checkArm64AluInsn, aluExtrOps_equiv hLoc]
      exact arm64AluGprCheck_equiv h cc rd ops _
  | dataProc1 w op rd rn =>
      simp only [checkArm64AluInsn, aluDataProc1Ops_equiv hLoc]
      exact arm64AluGprCheck_equiv h cc rd ops _
  | simdImmShift q op immh immb opc rn rd =>
      simp only [checkArm64AluInsn]
      split
      · simp only [h.savedEq, h.retEq]
        exact ite_st fun _ => ite_st fun _ => by
          close_st h, (hLoc.shift 1).set (Arm64Loc.ofVReg rd) 0
      · exact hIsland
  | simdInsDup q op imm5 imm4 rn rd =>
      simp only [checkArm64AluInsn]
      step_opt checkArm64SimdInsDupPure_equiv h cc q op imm5 imm4 rn rd ops as hst'
      · exact .some hst'
      · exact hIsland
  | _ => exact hIsland

/-! ## 3. `Arm64RulesFlags` Congruence -/

private theorem emitReadReg_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (e : FlagEmit) (r : Reg) (w : W) :
    emitReadReg e m1 r w = emitReadReg e m2 r w := by
  unfold emitReadReg
  cases arm64RegOrSpLoc? r with
  | none => rfl
  | some loc => simp only [h.lookup loc]

private theorem emitExtend_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (e : FlagEmit) (rm : Reg) (ext : ExtendType) (dstW : W) :
    emitExtend e m1 rm ext dstW = emitExtend e m2 rm ext dstW := by
  unfold emitExtend; simp only [emitReadReg_equiv h]

private theorem applyFlagLocUpdates_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (depth : Nat) (updates : List (Arm64Loc × FlagHandle)) :
    LocMapEquiv (applyFlagLocUpdates m1 depth updates) (applyFlagLocUpdates m2 depth updates) := by
  unfold applyFlagLocUpdates
  suffices ∀ (acc1 acc2 : LocMap Arm64Loc) (us : List (Arm64Loc × FlagHandle)),
      LocMapEquiv acc1 acc2 →
      LocMapEquiv (us.foldl (fun acc p => @LocMap.set Arm64Loc arm64LocDecEq acc p.1 (p.2.toVar depth)) acc1)
                  (us.foldl (fun acc p => @LocMap.set Arm64Loc arm64LocDecEq acc p.1 (p.2.toVar depth)) acc2) from
    this _ _ updates (h.shift depth)
  intro acc1 acc2 us
  induction us generalizing acc1 acc2 with
  | nil => exact id
  | cons p rest ih => intro ha; exact ih _ _ (ha.set p.1 (p.2.toVar depth))

private theorem finishFlagRule_equiv {s1 s2 : Arm64StepState} {m1 m2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hm : LocMapEquiv m1 m2)
    (cc : CallConv Arm64Loc) (ops prefixOps : List Op) (e : FlagEmit)
    (updates : List (Arm64Loc × FlagHandle)) :
    OptStEquiv (finishFlagRule cc s1 ops prefixOps m1 e updates)
               (finishFlagRule cc s2 ops prefixOps m2 e updates) := by
  simp only [finishFlagRule, hs.savedEq, hs.retEq]
  exact ite_st fun _ => by close_st hs, applyFlagLocUpdates_equiv hm e.depth updates

private theorem checkArm64FlagsInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr) (ops : List Op) :
    OptStEquiv (checkArm64FlagsInsn lm cc insn s1 ops)
               (checkArm64FlagsInsn lm cc insn s2 ops) := by
  have hLoc := h.locEq
  cases insn with
  | addSubImm w op rd rn imm12 shift12 =>
      simp only [checkArm64FlagsInsn, emitReadReg_equiv hLoc]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      elim_opt emitReadReg {} s2.locMap rn (arm64RegWidthToW w) as p1
      elim_opt emitAddSubFlags _ _ _ _ _ _ as q
      exact finishFlagRule_equiv h hLoc cc ops [] q.1 q.2
  | addSubShift w op rd rn rm shift amount =>
      simp only [checkArm64FlagsInsn, emitReadReg_equiv hLoc]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      elim_opt emitReadReg {} s2.locMap rn (arm64RegWidthToW w) as p1
      elim_opt emitReadReg p1.1 s2.locMap rm (arm64RegWidthToW w) as p2
      elim_opt emitAddSubFlags _ _ _ _ _ _ as q
      exact finishFlagRule_equiv h hLoc cc ops [] q.1 q.2
  | addSubExt w op rd rn rm ext amount =>
      simp only [checkArm64FlagsInsn, emitReadReg_equiv hLoc, emitExtend_equiv hLoc]
      refine ite_rel (fun _ => .none) (fun _ => ite_rel (fun _ => .none) (fun _ => ?_))
      elim_opt emitReadReg {} s2.locMap rn (arm64RegWidthToW w) as p1
      elim_opt emitExtend p1.1 s2.locMap rm ext (arm64RegWidthToW w) as p2
      elim_opt emitAddSubFlags _ _ _ _ _ _ as q
      exact finishFlagRule_equiv h hLoc cc ops [] q.1 q.2
  | logicalImm w op rd rn mask =>
      simp only [checkArm64FlagsInsn, emitReadReg_equiv hLoc]
      cases op <;> try exact .none
      all_goals
        elim_opt emitReadReg {} s2.locMap rn (arm64RegWidthToW w) as p1
        elim_opt emitLogicalFlags _ _ _ _ _ _ as q
        exact finishFlagRule_equiv h hLoc cc ops [] q.1 q.2
  | logicalShift w op rd rn rm shift amount =>
      simp only [checkArm64FlagsInsn, emitReadReg_equiv hLoc]
      cases op <;> try exact .none
      all_goals
        elim_opt emitReadReg {} s2.locMap rn (arm64RegWidthToW w) as p1
        elim_opt emitReadReg p1.1 s2.locMap rm (arm64RegWidthToW w) as p2
        elim_opt emitLogicalFlags _ _ _ _ _ _ as q
        exact finishFlagRule_equiv h hLoc cc ops [] q.1 q.2
  | addSubCarry w op rd rn rm =>
      simp only [checkArm64FlagsInsn, emitReadReg_equiv hLoc, hLoc.lookup .flagC]
      elim_opt emitReadReg {} s2.locMap rn (arm64RegWidthToW w) as p1
      elim_opt emitReadReg p1.1 s2.locMap rm (arm64RegWidthToW w) as p2
      elim_opt @LocMap.lookup Arm64Loc arm64LocDecEq s2.locMap .flagC as cVar
      elim_opt emitAddSubCarry _ _ _ _ _ _ _ as q
      exact finishFlagRule_equiv h hLoc cc ops [] q.1 q.2
  | condCompareReg w isSub rn rm nzcv cond =>
      simp only [checkArm64FlagsInsn, hLoc.arm64CondOps cond]
      elim_opt arm64CondOps cond s2.locMap as cp
      have hS := hLoc.shift cp.1.length
      simp only [emitReadReg_equiv hS]
      elim_opt emitReadReg {} (LocMap.shift s2.locMap cp.1.length) rn (arm64RegWidthToW w) as p1
      elim_opt emitReadReg p1.1 (LocMap.shift s2.locMap cp.1.length) rm (arm64RegWidthToW w) as p2
      exact finishFlagRule_equiv h hS cc ops cp.1 _ _
  | condCompareImm w isSub rn imm5 nzcv cond =>
      simp only [checkArm64FlagsInsn, hLoc.arm64CondOps cond]
      elim_opt arm64CondOps cond s2.locMap as cp
      have hS := hLoc.shift cp.1.length
      simp only [emitReadReg_equiv hS]
      elim_opt emitReadReg {} (LocMap.shift s2.locMap cp.1.length) rn (arm64RegWidthToW w) as p1
      exact finishFlagRule_equiv h hS cc ops cp.1 _ _
  | condSelect w op rd rn rm cond =>
      simp only [checkArm64FlagsInsn, hLoc.arm64CondOps cond]
      elim_opt arm64CondOps cond s2.locMap as cp
      have hS := hLoc.shift cp.1.length
      simp only [emitReadReg_equiv hS]
      elim_opt emitReadReg {} (LocMap.shift s2.locMap cp.1.length) rn (arm64RegWidthToW w) as p1
      elim_opt emitReadReg p1.1 (LocMap.shift s2.locMap cp.1.length) rm (arm64RegWidthToW w) as p2
      elim_opt emitCondSelect _ _ _ _ _ _ _ as q
      exact finishFlagRule_equiv h hS cc ops cp.1 q.1 q.2
  | fpCondSelect ftype rm cond rn rd =>
      cases lm with
      | traced => exact .none
      | erased =>
          simp only [checkArm64FlagsInsn, hLoc.arm64CondOps (CondCode.ofBits cond), h.savedEq, h.retEq]
          elim_opt fcselBitcastIds? ftype as ids
          elim_opt arm64CondOps (CondCode.ofBits cond) s2.locMap as cp
          have hS := hLoc.shift cp.1.length
          rw [hS.lookup (Arm64Loc.ofVReg rn), hS.lookup (Arm64Loc.ofVReg rm)]
          cases @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift s2.locMap cp.1.length) (Arm64Loc.ofVReg rn) <;>
            cases @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift s2.locMap cp.1.length) (Arm64Loc.ofVReg rm) <;>
            try exact .none
          exact ite_rel
            (fun _ => by close_st h, (hS.shift 3).set (Arm64Loc.ofVReg rd) 0)
            (fun _ => ite_st fun _ => finishFlagRule_equiv h hS cc ops cp.1 _ _)
  | _ => exact .none

/-! ## 4. `Arm64RulesMem` & `Arm64RulesSimdStruct` & `Arm64RulesSimdMem` Congruence -/

private theorem checkArm64StxrInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr) (ops : List Op) :
    OptStEquiv (checkArm64StxrInsn lm cc insn s1 ops)
               (checkArm64StxrInsn lm cc insn s2 ops) := by
  have hLoc := h.locEq
  cases insn with
  | stxr sz rel rs rn rt =>
      simp only [checkArm64StxrInsn, lookupRegOps_equiv hLoc rn]
      split_same
      simp only [lookupRegOps_equiv (hLoc.shift _) rt]
      split_same
      refine ite_st fun _ => ?_
      step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rs 0 as hlm'
      close_st h, hlm'
  | _ => exact .none

private theorem checkArm64MemInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (insn : _root_.Arm64.Instr) (ops : List Op) :
    OptStEquiv (checkArm64MemInsn lm cc pc insn s1 ops)
               (checkArm64MemInsn lm cc pc insn s2 ops) := by
  have hLoc := h.locEq
  cases insn with
  | ldr w sz signed rt addr =>
      simp only [checkArm64MemInsn, checkLdrInsn, checkAddrOps_equiv h addr _ ops]
      split_same
      refine ite_st fun _ => ?_
      step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
      step_opt checkGprWriteUpdate_equiv h hlm1 cc rt 0 as hlm2
      close_st h, hlm2
  | str sz rt addr =>
      simp only [checkArm64MemInsn, checkStrInsn, checkAddrOps_equiv h addr _ ops]
      split_same
      simp only [lookupRegOps_equiv (hLoc.shift _) rt]
      split_same
      refine ite_st fun _ => ?_
      step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
      close_st h, hlm1
  | ldp w signed rt1 rt2 addr =>
      simp only [checkArm64MemInsn, checkLdp32Insn, checkAddrOps_equiv h addr _ ops]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      refine ite_st fun _ => ?_
      step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
      step_opt checkGprWriteUpdate_equiv h hlm1 cc rt1 4 as hlm2
      step_opt checkGprWriteUpdate_equiv h hlm2 cc rt2 0 as hlm3
      close_st h, hlm3
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 => exact .none
      | W32 =>
          simp only [checkArm64MemInsn, checkStp32Insn, checkAddrOps_equiv h addr _ ops]
          split_same
          simp only [lookupRegOps_equiv (hLoc.shift _) rt1]
          split_same
          simp only [lookupRegOps_equiv (hLoc.shift _) rt2]
          split_same
          refine ite_st fun _ => ?_
          step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
          close_st h, hlm1
  | addSubImm w op rd rn imm12 shift12 =>
      cases w <;> cases rd <;> cases rn <;> try exact .none
      simp only [checkArm64MemInsn, checkSpAdjustInsn, h.savedEq, h.spEq]
      exact ite_rel (fun _ => .none) (fun _ => ite_rel (fun _ => .none) (fun _ => by
        cases op <;> try exact .none
        all_goals close_st h, hLoc.kill .sp))
  | ldxr sz acq rn rt =>
      simp only [checkArm64MemInsn, checkLdxrInsn, lookupRegOps_equiv hLoc rn]
      split_same
      refine ite_st fun _ => ?_
      step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rt 0 as hlm1
      close_st h, hlm1
  | ldarStlr sz isLoad rn rt =>
      cases isLoad with
      | true =>
          simp only [checkArm64MemInsn, checkLdarInsn, lookupRegOps_equiv hLoc rn]
          split_same
          refine ite_st fun _ => ?_
          step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rt 0 as hlm1
          close_st h, hlm1
      | false =>
          simp only [checkArm64MemInsn, checkStlrInsn, lookupRegOps_equiv hLoc rn]
          split_same
          simp only [lookupRegOps_equiv (hLoc.shift _) rt]
          split_same
          exact ite_st fun _ => .some ⟨hLoc.shift _, h.spEq, h.savedEq, h.retEq, h.spillsEq⟩
  | cas sz acq rel rs rn rt =>
      cases lm with
      | traced => exact .none
      | erased =>
          simp only [checkArm64MemInsn, checkCasInsn, lookupRegOps_equiv hLoc rn]
          split_same
          simp only [lookupRegOps_equiv (hLoc.shift _) rs]
          split_same
          simp only [lookupRegOps_equiv (hLoc.shift _) rt]
          split_same
          refine ite_st fun _ => ?_
          step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rs 0 as hlm1
          close_st h, hlm1
  | atomicRmw op sz acq rel rs rn rt =>
      cases lm with
      | traced => exact .none
      | erased =>
          simp only [checkArm64MemInsn, checkAtomicRmwInsn, lookupRegOps_equiv hLoc rn]
          split_same
          simp only [lookupRegOps_equiv (hLoc.shift _) rs]
          split_same
          refine ite_st fun _ => ?_
          step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rt 0 as hlm1
          close_st h, hlm1
  | adr page rd offset =>
      simp only [checkArm64MemInsn, checkAdrInsn]
      split
      · refine ite_st fun _ => ?_
        step_opt checkGprWriteUpdate_equiv h (hLoc.shift 1) cc rd 0 as hlm1
        close_st h, hlm1
      · refine ite_st fun _ => ?_
        step_opt checkGprWriteUpdate_equiv h (hLoc.shift 3) cc rd 2 as hlm1
        close_st h, hlm1
      · exact .none
  | _ => exact .none

private theorem simdStructVRegWrite_equiv {s1 s2 : Arm64StepState} {lm1 lm2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hlm : LocMapEquiv lm1 lm2)
    (cc : CallConv Arm64Loc) (vt : VReg) (vVar : VarId) :
    OptLocEquiv (simdStructVRegWrite cc s1 vt lm1 vVar)
                (simdStructVRegWrite cc s2 vt lm2 vVar) := by
  simp only [simdStructVRegWrite, canClobberLoc_equiv hs]
  exact ite_loc fun _ => .some (hlm.set_inst _ (Arm64Loc.ofVReg vt) vVar)

private theorem simdStructGprWrite_equiv {s1 s2 : Arm64StepState} {lm1 lm2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hlm : LocMapEquiv lm1 lm2)
    (cc : CallConv Arm64Loc) (rnLoc : Arm64Loc) (vVar : VarId) :
    OptLocEquiv (simdStructGprWrite cc s1 rnLoc lm1 vVar)
                (simdStructGprWrite cc s2 rnLoc lm2 vVar) := by
  simp only [simdStructGprWrite, canClobberLoc_equiv hs]
  exact ite_loc fun _ => .some (hlm.set_inst _ rnLoc vVar)

private theorem simdStructWriteVRegs_equiv {s1 s2 : Arm64StepState} (hs : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) :
    ∀ (vt : VReg) {lm1 lm2 : LocMap Arm64Loc}, LocMapEquiv lm1 lm2 → ∀ (vs : List VarId),
      OptLocEquiv (simdStructWriteVRegs cc s1 vt lm1 vs)
                  (simdStructWriteVRegs cc s2 vt lm2 vs)
  | _, _, _, hlm, [] => .some hlm
  | vt, _, _, hlm, v :: vs => by
      simp only [simdStructWriteVRegs]
      elim_loc simdStructVRegWrite_equiv hs hlm cc vt v as hlm1
      exact simdStructWriteVRegs_equiv hs cc (vt + 1#5) hlm1 vs

private theorem simdStructLookupVRegs_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) :
    ∀ (vt : VReg) (n : Nat),
      simdStructLookupVRegs m1 vt n = simdStructLookupVRegs m2 vt n
  | _, 0 => rfl
  | vt, k + 1 => by
      simp only [simdStructLookupVRegs, h.lookup_inst _ (Arm64Loc.ofVReg vt),
        simdStructLookupVRegs_equiv h (vt + 1#5) k]

private theorem checkSimdStructPostIdx_equiv {s1 s2 : Arm64StepState} {lm1 lm2 : LocMap Arm64Loc}
    (hs : StepStateEquiv s1 s2) (hlm : LocMapEquiv lm1 lm2)
    (cc : CallConv Arm64Loc) (rnLoc : Arm64Loc) (eaVar : VarId) (postIdx : Bool)
    (rm : BitVec 5) (totalBytes pushed : Nat) (restOps : List Op) :
    OptStEquiv (checkSimdStructPostIdx cc s1 rnLoc eaVar postIdx rm totalBytes pushed lm1 restOps)
               (checkSimdStructPostIdx cc s2 rnLoc eaVar postIdx rm totalBytes pushed lm2 restOps) := by
  unfold checkSimdStructPostIdx
  refine ite_rel (fun _ => ite_st fun _ => .some ⟨hlm, hs.spEq, hs.savedEq, hs.retEq, hs.spillsEq⟩)
    (fun _ => ite_rel
      (fun _ => ite_st fun _ => by
        elim_loc simdStructGprWrite_equiv hs (hlm.shift 2) cc rnLoc 0 as hlm'
        exact .some ⟨hlm', hs.spEq, hs.savedEq, hs.retEq, hs.spillsEq⟩)
      (fun _ => dite_rel (fun hRm => by
        rw [hs.locEq.lookup_inst _ (.x ⟨rm.toNat, hRm⟩)]
        elim_opt LocMap.lookup s2.locMap (.x ⟨rm.toNat, hRm⟩) as rmVar
        refine ite_st fun _ => ?_
        elim_loc simdStructGprWrite_equiv hs (hlm.shift 1) cc rnLoc 0 as hlm'
        exact .some ⟨hlm', hs.spEq, hs.savedEq, hs.retEq, hs.spillsEq⟩)
        (fun _ => .none)))

private theorem checkSimdLd1rInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) (ops : List Op) :
    OptStEquiv (checkSimdLd1rInsn cc q size rn postIdx rm vt s1 ops)
               (checkSimdLd1rInsn cc q size rn postIdx rm vt s2 ops) := by
  unfold checkSimdLd1rInsn
  cases rn with
  | sp | xzr => exact .none
  | gpr rnIdx =>
      exact dite_rel (fun hRn => by
        dsimp +zetaHave only
        rw [h.locEq.lookup_inst _ (.x ⟨rnIdx.toNat, hRn⟩)]
        elim_opt LocMap.lookup s2.locMap (.x ⟨rnIdx.toNat, hRn⟩) as eaVar
        rcases ops with _ | ⟨op0, _ | ⟨op1, rest⟩⟩ <;> try exact .none
        refine ite_st fun _ => ?_
        elim_loc simdStructVRegWrite_equiv h (h.locEq.shift 2) cc vt 0 as hlm1
        exact checkSimdStructPostIdx_equiv h hlm1 cc (.x ⟨rnIdx.toNat, hRn⟩) eaVar postIdx rm _ 2 rest)
        (fun _ => .none)

private theorem checkSimdLdSt1SingleInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (isLoad q postIdx : Bool) (rm : BitVec 5) (opcode : BitVec 3)
    (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) (ops : List Op) :
    OptStEquiv (checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt s1 ops)
               (checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt s2 ops) := by
  unfold checkSimdLdSt1SingleInsn
  cases rn <;> cases simdLdSt1SingleParams? q opcode sBit size <;> try exact .none
  rename_i rnIdx p; rcases p with ⟨w, idx⟩
  exact dite_rel (fun hRn => by
    dsimp +zetaHave only
    rw [h.locEq.lookup_inst _ (.x ⟨rnIdx.toNat, hRn⟩), h.locEq.lookup_inst _ (Arm64Loc.ofVReg vt)]
    cases LocMap.lookup s2.locMap (.x ⟨rnIdx.toNat, hRn⟩) <;>
      cases LocMap.lookup s2.locMap (Arm64Loc.ofVReg vt) <;> try exact .none
    rename_i eaVar vtVar
    cases isLoad with
    | true =>
        simp only [↓reduceIte]
        rcases ops with _ | ⟨op0, _ | ⟨op1, rest⟩⟩ <;> try exact .none
        refine ite_st fun _ => ?_
        step_opt simdStructVRegWrite_equiv h (h.locEq.shift 2) cc vt 0 as hlm1
        exact checkSimdStructPostIdx_equiv h hlm1 cc (.x ⟨rnIdx.toNat, hRn⟩) eaVar postIdx rm _ 2 rest
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases ops with _ | ⟨op0, _ | ⟨op1, rest⟩⟩ <;> try exact .none
        exact ite_st fun _ =>
          checkSimdStructPostIdx_equiv h (h.locEq.shift 1) cc (.x ⟨rnIdx.toNat, hRn⟩) eaVar postIdx rm _ 1 rest)
    (fun _ => .none)

private theorem checkSimdLdSt1MultiInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (isLoad q : Bool) (nregs : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) (ops : List Op) :
    OptStEquiv (checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt s1 ops)
               (checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt s2 ops) := by
  unfold checkSimdLdSt1MultiInsn
  cases rn with
  | sp | xzr => exact .none
  | gpr rnIdx =>
      exact dite_rel (fun hRn => ite_st fun _ => by
        dsimp +zetaHave only
        rw [h.locEq.lookup_inst _ (.x ⟨rnIdx.toNat, hRn⟩)]
        split_same
        cases isLoad with
        | true =>
            simp only [↓reduceIte]
            split_same
            step_opt simdStructWriteVRegs_equiv h cc vt (h.locEq.shift _) _ as hlm1
            exact checkSimdStructPostIdx_equiv h hlm1 cc (.x ⟨rnIdx.toNat, hRn⟩) _ postIdx rm _ _ _
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [simdStructLookupVRegs_equiv h.locEq vt nregs]
            split_same
            split_same
            exact checkSimdStructPostIdx_equiv h (h.locEq.shift _) cc (.x ⟨rnIdx.toNat, hRn⟩) _ postIdx rm _ _ _)
        (fun _ => .none)

private theorem checkSimdLdStMultiGenInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg)
    (postIdx : Bool) (rm vt : VReg) (ops : List Op) :
    OptStEquiv (checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt s1 ops)
               (checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt s2 ops) := by
  unfold checkSimdLdStMultiGenInsn
  cases rn with
  | sp | xzr => exact .none
  | gpr rnIdx =>
      exact dite_rel (fun hRn => ite_st fun _ => by
        dsimp +zetaHave only
        rw [h.locEq.lookup_inst _ (.x ⟨rnIdx.toNat, hRn⟩)]
        split_same
        cases isLoad with
        | true =>
            simp only [↓reduceIte]
            split_same
            step_opt simdStructWriteVRegs_equiv h cc vt (h.locEq.shift _) _ as hlm1
            exact checkSimdStructPostIdx_equiv h hlm1 cc (.x ⟨rnIdx.toNat, hRn⟩) _ postIdx rm _ _ _
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [simdStructLookupVRegs_equiv h.locEq vt selem]
            split_same
            split_same
            exact checkSimdStructPostIdx_equiv h (h.locEq.shift _) cc (.x ⟨rnIdx.toNat, hRn⟩) _ postIdx rm _ _ _)
        (fun _ => .none)

private theorem checkArm64SimdMemInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr) (ops : List Op) :
    OptStEquiv (checkArm64SimdMemInsn lm cc insn s1 ops)
               (checkArm64SimdMemInsn lm cc insn s2 ops) := by
  have hLoc := h.locEq
  cases insn with
  | ldrSimd sz vt addr =>
      simp only [checkArm64SimdMemInsn, checkLdrSimdInsn, checkAddrOps_equiv h addr _ ops]
      split_same
      cases v128FromRawId? sz <;> (
        refine ite_st fun _ => ?_
        step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
        step_opt checkVRegWriteUpdate_equiv h hlm1 cc vt 0 as hlm2
        close_st h, hlm2)
  | strSimd sz vt addr =>
      simp only [checkArm64SimdMemInsn, checkStrSimdInsn, checkAddrOps_equiv h addr _ ops]
      split_same
      rw [(hLoc.shift _).lookup (Arm64Loc.ofVReg vt)]
      split_same
      cases v128ToRawId? sz <;> (
        refine ite_st fun _ => ?_
        step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
        close_st h, hlm1)
  | ldpSimd sz vt1 vt2 addr =>
      simp only [checkArm64SimdMemInsn, checkLdpSimdInsn, checkAddrOps_equiv h addr _ ops]
      split_same
      cases v128FromRawId? sz with
      | none =>
          refine ite_st fun _ => ?_
          step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
          step_opt checkVRegWriteUpdate_equiv h hlm1 cc vt1 3 as hlm2
          step_opt checkVRegWriteUpdate_equiv h hlm2 cc vt2 0 as hlm3
          close_st h, hlm3
      | some _ =>
          split_same
          step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
          step_opt checkVRegWriteUpdate_equiv h hlm1 cc vt1 _ as hlm2
          step_opt checkVRegWriteUpdate_equiv h hlm2 cc vt2 0 as hlm3
          close_st h, hlm3
  | stpSimd sz vt1 vt2 addr =>
      simp only [checkArm64SimdMemInsn, checkStpSimdInsn, checkAddrOps_equiv h addr _ ops]
      split_same
      rw [(hLoc.shift _).lookup (Arm64Loc.ofVReg vt1), (hLoc.shift _).lookup (Arm64Loc.ofVReg vt2)]
      split_same
      split_same
      all_goals (
        refine ite_st fun _ => ?_
        step_opt checkAddrWbUpdate_equiv h (hLoc.shift _) cc addr _ as hlm1
        close_st h, hlm1)
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
      simp only [checkArm64SimdMemInsn]
      have hLd4 : OptStEquiv (checkSimdLd4Insn cc isLoad q size selem rn postIdx vt s1 ops)
                             (checkSimdLd4Insn cc isLoad q size selem rn postIdx vt s2 ops) := by
        unfold checkSimdLd4Insn
        refine ite_st fun _ => ?_
        split_same
        rw [hLoc.lookup _]
        split_same
        refine ite_st fun _ => ?_
        step_opt checkVRegWriteUpdate_equiv h (hLoc.shift 14) cc vt 3 as hlm1
        step_opt checkVRegWriteUpdate_equiv h hlm1 cc (vt + 1#5) 2 as hlm2
        step_opt checkVRegWriteUpdate_equiv h hlm2 cc (vt + 2#5) 1 as hlm3
        step_opt checkVRegWriteUpdate_equiv h hlm3 cc (vt + 3#5) 0 as hlm4
        close_st h, hlm4
      step_opt hLd4 as hst'
      · exact .some hst'
      · exact checkSimdLdStMultiGenInsn_equiv h cc isLoad q size selem rn postIdx rm vt ops
  | simdLd1r q size rn postIdx rm vt =>
      exact checkSimdLd1rInsn_equiv h cc q size rn postIdx rm vt ops
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
      exact checkSimdLdSt1SingleInsn_equiv h cc isLoad q postIdx rm opcode sBit size rn vt ops
  | st1SinglePost q rm opcode sBit size rn vt =>
      exact checkSimdLdSt1SingleInsn_equiv h cc false q true rm opcode sBit size rn vt ops
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
      exact checkSimdLdSt1MultiInsn_equiv h cc isLoad q nregs rn postIdx rm vt ops
  | _ => exact .none

/-! ## 5. `checkArm64Insn` & `findArm64InsnSplitFast` Congruence -/

theorem checkArm64Insn_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (insn : Instr) (ops : List Op) :
    OptStEquiv (checkArm64Insn lm cc pc insn st1 ops)
               (checkArm64Insn lm cc pc insn st2 ops) := by
  unfold checkArm64Insn
  step_opt checkArm64AluInsn_equiv hEq lm cc insn ops as hst
  · exact .some hst
  step_opt checkArm64FlagsInsn_equiv hEq lm cc insn ops as hst
  · exact .some hst
  step_opt checkArm64MemInsn_equiv hEq lm cc pc insn ops as hst
  · exact .some hst
  exact checkArm64SimdMemInsn_equiv hEq lm cc insn ops

private theorem findArm64InsnSplitAux_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr) :
    ∀ (revPref ops : List Op),
      OptStateEquiv (findArm64InsnSplitAux lm cc pc insn st1 revPref ops)
                    (findArm64InsnSplitAux lm cc pc insn st2 revPref ops)
  | revPref, [] => by
      simp only [findArm64InsnSplitAux]
      step_opt checkArm64Insn_equiv hEq lm cc pc insn revPref.reverse as hst'
      exact .some hst'
  | revPref, op :: more => by
      simp only [findArm64InsnSplitAux]
      step_opt checkArm64Insn_equiv hEq lm cc pc insn revPref.reverse as hst'
      · exact .some hst'
      · exact findArm64InsnSplitAux_equiv hEq lm cc pc insn (op :: revPref) more

theorem findArm64InsnSplit_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr) (ops : List Op) :
    OptStateEquiv (findArm64InsnSplit lm cc pc insn st1 ops)
                  (findArm64InsnSplit lm cc pc insn st2 ops) :=
  findArm64InsnSplitAux_equiv hEq lm cc pc insn [] ops

theorem findArm64InsnSplitFast_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (lm : LeakModel) (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr) (ops : List Op) :
    OptStateEquiv (findArm64InsnSplitFast lm cc pc insn st1 ops)
                  (findArm64InsnSplitFast lm cc pc insn st2 ops) := by
  rw [findArm64InsnSplitFast_eq, findArm64InsnSplitFast_eq]
  exact findArm64InsnSplit_equiv hEq lm cc pc insn ops

/-! ## 6. `Arm64RulesMemExt` & Splitters Congruence -/

private inductive OptMidStEquiv {α β : Type} :
    Option (α × Arm64StepState × β) → Option (α × Arm64StepState × β) → Prop where
  | none : OptMidStEquiv none none
  | some {a : α} {s1 s2 : Arm64StepState} {b : β} (h : StepStateEquiv s1 s2) :
      OptMidStEquiv (some (a, s1, b)) (some (a, s2, b))

private inductive OptP2StEquiv {α β : Type} :
    Option (α × β × Arm64StepState) → Option (α × β × Arm64StepState) → Prop where
  | none : OptP2StEquiv none none
  | some {a : α} {b : β} {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2) :
      OptP2StEquiv (some (a, b, s1)) (some (a, b, s2))

private inductive OptP3StEquiv {α β γ : Type} :
    Option (α × β × γ × Arm64StepState) → Option (α × β × γ × Arm64StepState) → Prop where
  | none : OptP3StEquiv none none
  | some {a : α} {b : β} {c : γ} {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2) :
      OptP3StEquiv (some (a, b, c, s1)) (some (a, b, c, s2))

private theorem OptMidStEquiv.of_left_none {α β} {o1 o2 : Option (α × Arm64StepState × β)}
    (h : OptMidStEquiv o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  cases h <;> simp_all
private theorem OptMidStEquiv.of_left_some {α β} {o1 o2 : Option (α × Arm64StepState × β)}
    {p1 : α × Arm64StepState × β} (h : OptMidStEquiv o1 o2) (h1 : o1 = Option.some p1) :
    ∃ s2, o2 = Option.some (p1.1, s2, p1.2.2) ∧ StepStateEquiv p1.2.1 s2 := by
  cases h with | none => cases h1 | some hs => cases h1; exact ⟨_, rfl, hs⟩

private theorem OptP2StEquiv.of_left_none {α β} {o1 o2 : Option (α × β × Arm64StepState)}
    (h : OptP2StEquiv o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  cases h <;> simp_all
private theorem OptP2StEquiv.of_left_some {α β} {o1 o2 : Option (α × β × Arm64StepState)}
    {p1 : α × β × Arm64StepState} (h : OptP2StEquiv o1 o2) (h1 : o1 = Option.some p1) :
    ∃ s2, o2 = Option.some (p1.1, p1.2.1, s2) ∧ StepStateEquiv p1.2.2 s2 := by
  cases h with | none => cases h1 | some hs => cases h1; exact ⟨_, rfl, hs⟩

private theorem OptP3StEquiv.of_left_none {α β γ} {o1 o2 : Option (α × β × γ × Arm64StepState)}
    (h : OptP3StEquiv o1 o2) (h1 : o1 = Option.none) : o2 = Option.none := by
  cases h <;> simp_all
private theorem OptP3StEquiv.of_left_some {α β γ} {o1 o2 : Option (α × β × γ × Arm64StepState)}
    {p1 : α × β × γ × Arm64StepState} (h : OptP3StEquiv o1 o2) (h1 : o1 = Option.some p1) :
    ∃ s2, o2 = Option.some (p1.1, p1.2.1, p1.2.2.1, s2) ∧ StepStateEquiv p1.2.2.2 s2 := by
  cases h with | none => cases h1 | some hs => cases h1; exact ⟨_, rfl, hs⟩

private theorem LocMapEquiv.kill_if {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (b : Bool) (l : Arm64Loc) :
    LocMapEquiv (if b then @LocMap.kill Arm64Loc arm64LocDecEq m1 l else m1)
                (if b then @LocMap.kill Arm64Loc arm64LocDecEq m2 l else m2) := by
  cases b with
  | false => exact h
  | true => exact h.kill l

private theorem ite_bool_false {b : Bool} {a1 a2 : Bool} (ht : b = true → a1 = a2) :
    (if b then a1 else false) = (if b then a2 else false) :=
  ite_rel ht (fun _ => rfl)

private theorem ite_midSt {α β : Type} {b : Bool} {a1 a2 : Option (α × Arm64StepState × β)}
    (ht : b = true → OptMidStEquiv a1 a2) :
    OptMidStEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem ite_p2St {α β : Type} {b : Bool} {a1 a2 : Option (α × β × Arm64StepState)}
    (ht : b = true → OptP2StEquiv a1 a2) :
    OptP2StEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem ite_p3St {α β γ : Type} {b : Bool} {a1 a2 : Option (α × β × γ × Arm64StepState)}
    (ht : b = true → OptP3StEquiv a1 a2) :
    OptP3StEquiv (if b then a1 else Option.none) (if b then a2 else Option.none) :=
  ite_rel ht (fun _ => .none)

private theorem spillSingleReg_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (r : Reg) (off : Int) :
    OptStEquiv (spillSingleReg cc r off s1) (spillSingleReg cc r off s2) := by
  simp only [spillSingleReg, h.retEq, h.savedEq]
  split_same
  exact ite_rel (fun _ => by close_st h, h.locEq)
    (fun _ => ite_rel (fun _ => by close_st h, h.locEq) (fun _ => .none))

private theorem reloadSingleReg_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (r : Reg) (off : Int) :
    OptStEquiv (reloadSingleReg cc r off s1) (reloadSingleReg cc r off s2) := by
  simp only [reloadSingleReg, h.retEq, h.savedEq]
  split_same
  exact ite_rel (fun _ => by close_st h, h.locEq)
    (fun _ => ite_rel (fun _ => by close_st h, h.locEq) (fun _ => .none))

private theorem checkArm64PrologueStpSpill_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn : Instr) :
    OptPayloadStEquiv (checkArm64PrologueStpSpill cc insn s1)
                      (checkArm64PrologueStpSpill cc insn s2) := by
  cases insn with
  | stp w rt1 rt2 addr =>
      cases w with
      | W32 => exact .none
      | W64 =>
          simp only [checkArm64PrologueStpSpill, h.spEq, h.savedEq]
          refine ite_rel (fun _ => .none) (fun _ => ?_)
          split_same
          refine ite_rel (fun _ => .none) (fun _ => ?_)
          step_opt spillSingleReg_equiv h cc rt1 _ as h1
          step_opt spillSingleReg_equiv h1 cc rt2 _ as h2
          close_st h2, h2.locEq.kill_if _ .sp
  | _ => exact .none

private theorem checkArm64EpilogueLdpReload_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn : Instr) :
    OptPayloadStEquiv (checkArm64EpilogueLdpReload cc insn s1)
                      (checkArm64EpilogueLdpReload cc insn s2) := by
  cases insn with
  | ldp w signed rt1 rt2 addr =>
      cases w <;> cases signed <;> try exact .none
      simp only [checkArm64EpilogueLdpReload, h.spEq, h.savedEq, h.retEq]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      step_opt reloadSingleReg_equiv h cc rt1 _ as h1
      step_opt reloadSingleReg_equiv h1 cc rt2 _ as h2
      close_st h2, ((h2.locEq.kill _).kill _).kill_if _ .sp
  | _ => exact .none

private theorem checkArm64AdrpAddPairReloc_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn1 insn2 : Instr) (ops : List Op) :
    OptP2StEquiv (checkArm64AdrpAddPairReloc cc insn1 insn2 s1 ops)
                 (checkArm64AdrpAddPairReloc cc insn1 insn2 s2 ops) := by
  cases insn1 with
  | adr page rd1 _ =>
      cases page <;> try exact .none
      cases insn2 with
      | addSubImm w op rd2 rn2 _ sh =>
          cases w <;> cases op <;> cases sh <;> try exact .none
          simp only [checkArm64AdrpAddPairReloc, canClobberLoc_equiv h]
          refine ite_p2St fun _ => ?_
          split_same
          refine ite_rel (fun _ => .none) (fun _ => ?_)
          split_same
          step_opt checkGprWriteUpdate_equiv h ((h.locEq.shift 1).kill _) cc rd2 0 as hlm'
          close_st h, hlm'
      | _ => exact .none
  | _ => exact .none

private theorem checkLdp64Insn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode) (ops : List Op) :
    OptStEquiv (checkLdp64Insn cc rt1 rt2 addr s1 ops)
               (checkLdp64Insn cc rt1 rt2 addr s2 ops) := by
  simp only [checkLdp64Insn, checkAddrOps_equiv h addr .w64 ops]
  split_same
  refine ite_st fun _ => ?_
  step_opt checkAddrWbUpdate_equiv h (h.locEq.shift _) cc addr _ as hlm1
  step_opt checkGprWriteUpdate_equiv h hlm1 cc rt1 3 as hlm2
  step_opt checkGprWriteUpdate_equiv h hlm2 cc rt2 0 as hlm3
  close_st h, hlm3

private theorem checkStp64Insn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode) (ops : List Op) :
    OptStEquiv (checkStp64Insn cc rt1 rt2 addr s1 ops)
               (checkStp64Insn cc rt1 rt2 addr s2 ops) := by
  simp only [checkStp64Insn, checkAddrOps_equiv h addr .w64 ops]
  split_same
  simp only [lookupRegOps_equiv (h.locEq.shift _) rt1]
  split_same
  simp only [lookupRegOps_equiv (h.locEq.shift _) rt2]
  split_same
  refine ite_st fun _ => ?_
  step_opt checkAddrWbUpdate_equiv h (h.locEq.shift _) cc addr _ as hlm1
  close_st h, hlm1

private theorem checkLdp32PairInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) (ops : List Op) :
    OptStEquiv (checkLdp32PairInsn cc signed rt1 rt2 addr s1 ops)
               (checkLdp32PairInsn cc signed rt1 rt2 addr s2 ops) := by
  simp only [checkLdp32PairInsn, checkAddrOps_equiv h addr .w32 ops]
  split_same
  refine ite_st fun _ => ?_
  step_opt checkAddrWbUpdate_equiv h (h.locEq.shift _) cc addr _ as hlm1
  step_opt checkGprWriteUpdate_equiv h hlm1 cc rt1 _ as hlm2
  step_opt checkGprWriteUpdate_equiv h hlm2 cc rt2 _ as hlm3
  close_st h, hlm3

private theorem checkStp32PairInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode) (ops : List Op) :
    OptStEquiv (checkStp32PairInsn cc rt1 rt2 addr s1 ops)
               (checkStp32PairInsn cc rt1 rt2 addr s2 ops) := by
  simp only [checkStp32PairInsn, checkAddrOps_equiv h addr .w32 ops]
  split_same
  simp only [lookupReg32Op_equiv (h.locEq.shift _) rt1]
  split_same
  simp only [lookupReg32Op_equiv (h.locEq.shift _) rt2]
  split_same
  refine ite_st fun _ => ?_
  step_opt checkAddrWbUpdate_equiv h (h.locEq.shift _) cc addr _ as hlm1
  close_st h, hlm1

private theorem checkArm64PrologueStrSpill_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn : Instr) :
    OptPayloadStEquiv (checkArm64PrologueStrSpill cc insn s1)
                      (checkArm64PrologueStrSpill cc insn s2) := by
  cases insn with
  | str sz rt addr =>
      cases sz <;> try exact .none
      simp only [checkArm64PrologueStrSpill, h.spEq, h.savedEq]
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      step_opt spillSingleReg_equiv h cc rt _ as h1
      close_st h1, h1.locEq.kill_if _ .sp
  | _ => exact .none

private theorem checkArm64EpilogueLdrReload_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn : Instr) :
    OptPayloadStEquiv (checkArm64EpilogueLdrReload cc insn s1)
                      (checkArm64EpilogueLdrReload cc insn s2) := by
  cases insn with
  | ldr w sz signed rt addr =>
      cases w <;> cases sz <;> cases signed <;> try exact .none
      simp only [checkArm64EpilogueLdrReload, h.spEq, h.savedEq, h.retEq]
      split_same
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      step_opt reloadSingleReg_equiv h cc rt _ as h1
      close_st h1, (h1.locEq.kill _).kill_if _ .sp
  | _ => exact .none

private theorem checkArm64PrologueStrSimdD64Spill_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (insn : Instr) :
    OptP2StEquiv (checkArm64PrologueStrSimdD64Spill insn s1)
                 (checkArm64PrologueStrSimdD64Spill insn s2) := by
  cases insn with
  | strSimd sz vt addr =>
      cases sz <;> try exact .none
      simp only [checkArm64PrologueStrSimdD64Spill, h.spEq, h.savedEq]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      close_st h, h.locEq.kill_if _ .sp
  | _ => exact .none

private theorem checkArm64PrologueStpSimdD64Spill_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (insn : Instr) :
    OptP3StEquiv (checkArm64PrologueStpSimdD64Spill insn s1)
                 (checkArm64PrologueStpSimdD64Spill insn s2) := by
  cases insn with
  | stpSimd sz vt1 vt2 addr =>
      cases sz <;> try exact .none
      simp only [checkArm64PrologueStpSimdD64Spill, h.spEq, h.savedEq]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ite_rel (fun _ => .none) (fun _ => ?_))
      close_st h, h.locEq.kill_if _ .sp
  | _ => exact .none

private theorem checkArm64EpilogueLdrSimdD64Reload_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (insn : Instr) :
    OptP2StEquiv (checkArm64EpilogueLdrSimdD64Reload cc insn s1)
                 (checkArm64EpilogueLdrSimdD64Reload cc insn s2) := by
  cases insn with
  | ldrSimd sz vt addr =>
      cases sz <;> try exact .none
      simp only [checkArm64EpilogueLdrSimdD64Reload, h.spEq, h.savedEq, h.retEq]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      close_st h, (h.locEq.kill _).kill_if _ .sp
  | _ => exact .none

private theorem checkArm64EpilogueLdpSimdD64Reload_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (insn : Instr) :
    OptP3StEquiv (checkArm64EpilogueLdpSimdD64Reload cc insn s1)
                 (checkArm64EpilogueLdpSimdD64Reload cc insn s2) := by
  cases insn with
  | ldpSimd sz vt1 vt2 addr =>
      cases sz <;> try exact .none
      simp only [checkArm64EpilogueLdpSimdD64Reload, h.spEq, h.savedEq, h.retEq]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      close_st h, ((h.locEq.kill _).kill _).kill_if _ .sp
  | _ => exact .none

private theorem checkArm64FramePtrSetup_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn : Instr) (ops : List Op) :
    OptStEquiv (checkArm64FramePtrSetup cc insn s1 ops)
               (checkArm64FramePtrSetup cc insn s2 ops) := by
  unfold checkArm64FramePtrSetup
  split
  · simp only [h.savedEq, h.retEq]
    exact ite_st fun _ => by close_st h, h.locEq.kill .x29
  · exact .none

private theorem checkArm64MixedStpHalf_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (rtSaved rtLocal : Reg)
    (savedEaOff localEaOff newSpOff : Int) (isPre : Bool) (remOps : List Op) :
    OptMidStEquiv (checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre s1 remOps)
                  (checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre s2 remOps) := by
  simp only [checkArm64MixedStpHalf]
  step_opt spillSingleReg_equiv h cc rtSaved savedEaOff as h1
  simp only [lookupRegOps_equiv (h.locEq.shift 1) rtLocal]
  split_same
  split_same
  close_st h1, (h1.locEq.shift _).kill_if isPre .sp

private theorem checkArm64MixedStpSpill_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (insn : Instr) (remOps : List Op) :
    OptMidStEquiv (checkArm64MixedStpSpill cc localBaseOff insn s1 remOps)
                  (checkArm64MixedStpSpill cc localBaseOff insn s2 remOps) := by
  simp only [checkArm64MixedStpSpill, h.spEq]
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  cases insn with
  | stp w rt1 rt2 addr =>
      cases w <;> try exact .none
      simp only [h.savedEq]
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      step_opt checkArm64MixedStpHalf_equiv h cc localBaseOff rt1 rt2 _ _ _ _ remOps as h1
      · exact .some h1
      · exact checkArm64MixedStpHalf_equiv h cc localBaseOff rt2 rt1 _ _ _ _ remOps
  | _ => exact .none

private theorem checkArm64MixedLdpHalf_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (rtSaved rtLocal : Reg)
    (savedEaOff localEaOff newSpOff : Int) (isPost : Bool) (remOps : List Op) :
    OptMidStEquiv (checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost s1 remOps)
                  (checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost s2 remOps) := by
  simp only [checkArm64MixedLdpHalf, h.savedEq, h.retEq]
  split_same
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  step_opt reloadSingleReg_equiv h cc rtSaved savedEaOff as h1
  split_same
  step_opt checkGprWriteUpdate_equiv h (((h1.locEq.shift 2).kill _).kill_if isPost .sp) cc rtLocal 0 as hlm3
  close_st h1, hlm3

private theorem checkArm64MixedLdpReload_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (insn : Instr) (remOps : List Op) :
    OptMidStEquiv (checkArm64MixedLdpReload cc localBaseOff insn s1 remOps)
                  (checkArm64MixedLdpReload cc localBaseOff insn s2 remOps) := by
  simp only [checkArm64MixedLdpReload, h.spEq]
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  cases insn with
  | ldp w signed rt1 rt2 addr =>
      cases w <;> cases signed <;> try exact .none
      simp only [h.savedEq]
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      split_same
      refine ite_rel (fun _ => .none) (fun _ => ?_)
      step_opt checkArm64MixedLdpHalf_equiv h cc localBaseOff rt1 rt2 _ _ _ _ remOps as h1
      · exact .some h1
      · exact checkArm64MixedLdpHalf_equiv h cc localBaseOff rt2 rt1 _ _ _ _ remOps
  | _ => exact .none

private theorem checkSpAllocaAddrInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (insn : Instr) (ops : List Op) :
    OptStEquiv (checkSpAllocaAddrInsn cc localBaseOff insn s1 ops)
               (checkSpAllocaAddrInsn cc localBaseOff insn s2 ops) := by
  cases insn with
  | addSubImm w op rd rn imm12 shift12 =>
      cases w <;> cases op <;> cases rn <;> try exact .none
      all_goals (
        cases rd with
        | sp => exact .none
        | xzr | gpr _ =>
            simp only [checkSpAllocaAddrInsn, h.spEq]
            refine ite_st fun _ => ?_
            step_opt checkGprWriteUpdate_equiv h (h.locEq.shift 1) cc _ 0 as hlm'
            close_st h, hlm')
  | _ => exact .none

private theorem checkSpAllocaMemInsn_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (insn : Instr) (ops : List Op) :
    OptStEquiv (checkSpAllocaMemInsn cc localBaseOff insn s1 ops)
               (checkSpAllocaMemInsn cc localBaseOff insn s2 ops) := by
  have hLoc := h.locEq
  unfold checkSpAllocaMemInsn
  rw [h.spEq]
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  cases insn with
  | ldr w sz signed rt addr =>
      cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base <;> simp only <;> try exact .none
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              refine ite_st fun _ => ?_
              step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rt 0 as hlm'
              close_st h, hlm'
      | _ => exact .none
  | str sz rt addr =>
      cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base <;> simp only <;> try exact .none
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              refine ite_st fun _ => ?_
              simp only [lookupRegOps_equiv (hLoc.shift 1) rt]
              split_same
              exact ite_st fun _ => by close_st h, hLoc.shift _
      | PostIndex base imm =>
          cases base <;> simp only <;> try exact .none
          simp only [h.savedEq]
          refine ite_rel (fun _ => .none) (fun _ => ?_)
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              refine ite_st fun _ => ?_
              simp only [lookupRegOps_equiv (hLoc.shift 1) rt]
              split_same
              exact ite_st fun _ => by close_st h, (hLoc.shift _).kill .sp
      | _ => exact .none
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W32 =>
          cases addr with
          | Offset base imm | UnscaledOffset base imm =>
              cases base <;> simp only <;> try exact .none
              cases ops with
              | nil => exact .none
              | cons op0 rest =>
                  refine ite_st fun _ => ite_rel (fun _ => ?_) (fun _ => ite_st fun _ => ?_)
                  · step_opt checkGprWriteUpdate_equiv h (hLoc.shift 7) cc rt1 4 as hlm1
                    step_opt checkGprWriteUpdate_equiv h hlm1 cc rt2 0 as hlm2
                    close_st h, hlm2
                  · step_opt checkGprWriteUpdate_equiv h (hLoc.shift _) cc rt1 _ as hlm1
                    step_opt checkGprWriteUpdate_equiv h hlm1 cc rt2 _ as hlm2
                    close_st h, hlm2
          | _ => exact .none
      | W64 =>
          cases signed with
          | true => exact .none
          | false =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base <;> simp only <;> try exact .none
                  cases ops with
                  | nil => exact .none
                  | cons op0 rest =>
                      refine ite_st fun _ => ?_
                      step_opt checkGprWriteUpdate_equiv h (hLoc.shift 5) cc rt1 3 as hlm1
                      step_opt checkGprWriteUpdate_equiv h hlm1 cc rt2 0 as hlm2
                      close_st h, hlm2
              | _ => exact .none
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 =>
          cases addr with
          | Offset base imm | UnscaledOffset base imm =>
              cases base <;> simp only <;> try exact .none
              cases ops with
              | nil => exact .none
              | cons op0 rest =>
                  refine ite_st fun _ => ?_
                  simp only [lookupRegOps_equiv (hLoc.shift 1) rt1]
                  split_same
                  simp only [lookupRegOps_equiv (hLoc.shift _) rt2]
                  split_same
                  exact ite_st fun _ => by close_st h, hLoc.shift _
          | _ => exact .none
      | W32 =>
          cases addr with
          | Offset base imm | UnscaledOffset base imm =>
              cases base <;> simp only <;> try exact .none
              cases ops with
              | nil => exact .none
              | cons op0 rest =>
                  refine ite_st fun _ => ?_
                  try dsimp +zetaHave only
                  simp only [lookupReg32Op_equiv (hLoc.shift 1) rt1,
                    lookupReg32Op_equiv (hLoc.shift 2) rt2,
                    lookupRegOps_equiv (hLoc.shift 1) rt1]
                  cases lookupReg32Op (s2.locMap.shift 1) rt1 with
                  | some v1Op =>
                      cases lookupReg32Op (s2.locMap.shift 2) rt2 with
                      | some v2Op =>
                          simp only
                          cases arm64OpsEq rest [v1Op, v2Op, .store .w32 2 1,
                            .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [3, 0],
                            .store .w32 0 2] with
                          | true => simp only [↓reduceIte]; close_st h, hLoc.shift 5
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              split_same; simp only [lookupRegOps_equiv (hLoc.shift _) rt2]
                              split_same; exact ite_st fun _ => by close_st h, hLoc.shift _
                      | none =>
                          simp only; split_same; simp only [lookupRegOps_equiv (hLoc.shift _) rt2]
                          split_same; exact ite_st fun _ => by close_st h, hLoc.shift _
                  | none =>
                      simp only; split_same; simp only [lookupRegOps_equiv (hLoc.shift _) rt2]
                      split_same; exact ite_st fun _ => by close_st h, hLoc.shift _
          | _ => exact .none
  | ldrSimd sz vt addr =>
      cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base <;> simp only <;> try exact .none
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              simp only [h.savedEq, h.retEq]
              refine ite_st fun _ => ?_
              cases spAllocaV128FromRawId? sz <;> exact ite_st fun _ => by
                close_st h, (hLoc.shift _).set _ 0
      | _ => exact .none
  | strSimd sz vt addr =>
      cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base <;> simp only <;> try exact .none
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              refine ite_st fun _ => ?_
              rw [(hLoc.shift 1).lookup (Arm64Loc.ofVReg vt)]
              split_same
              cases spAllocaV128ToRawId? sz <;> exact ite_st fun _ => by
                close_st h, hLoc.shift _
      | _ => exact .none
  | ldpSimd sz vt1 vt2 addr =>
      cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base <;> simp only <;> try exact .none
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              simp only [h.savedEq, h.retEq]
              refine ite_st fun _ => ?_
              cases spAllocaV128FromRawId? sz <;> exact ite_st fun _ => by
                close_st h, ((hLoc.shift _).set _ _).set _ 0
      | _ => exact .none
  | stpSimd sz vt1 vt2 addr =>
      cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base <;> simp only <;> try exact .none
          cases ops with
          | nil => exact .none
          | cons op0 rest =>
              refine ite_st fun _ => ?_
              try dsimp +zetaHave only
              rw [(hLoc.shift 1).lookup (Arm64Loc.ofVReg vt1),
                (hLoc.shift 1).lookup (Arm64Loc.ofVReg vt2)]
              split_same
              cases spAllocaV128ToRawId? sz <;> exact ite_st fun _ => by
                close_st h, hLoc.shift _
      | _ => exact .none
  | _ => exact .none

theorem checkArm64MemExtInsn_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (cc : CallConv Arm64Loc) (localBaseOff? : Option Int) (insn : Instr) (ops : List Op) :
    OptStEquiv (checkArm64MemExtInsn cc localBaseOff? insn st1 ops)
               (checkArm64MemExtInsn cc localBaseOff? insn st2 ops) := by
  cases localBaseOff? with
  | some baseOff =>
      unfold checkArm64MemExtInsn
      step_opt checkSpAllocaAddrInsn_equiv hEq cc baseOff insn ops as hst
      · exact .some hst
      step_opt checkSpAllocaMemInsn_equiv hEq cc baseOff insn ops as hst
      · exact .some hst
      cases insn with
      | ldp w signed rt1 rt2 addr =>
          cases w with
          | W64 =>
              cases signed with
              | false => exact checkLdp64Insn_equiv hEq cc rt1 rt2 addr ops
              | true => exact .none
          | W32 => exact checkLdp32PairInsn_equiv hEq cc signed rt1 rt2 addr ops
      | stp w rt1 rt2 addr =>
          cases w with
          | W64 => exact checkStp64Insn_equiv hEq cc rt1 rt2 addr ops
          | W32 => exact checkStp32PairInsn_equiv hEq cc rt1 rt2 addr ops
      | _ => exact .none
  | none =>
      unfold checkArm64MemExtInsn
      cases insn with
      | ldp w signed rt1 rt2 addr =>
          cases w with
          | W64 =>
              cases signed with
              | false => exact checkLdp64Insn_equiv hEq cc rt1 rt2 addr ops
              | true => exact .none
          | W32 => exact checkLdp32PairInsn_equiv hEq cc signed rt1 rt2 addr ops
      | stp w rt1 rt2 addr =>
          cases w with
          | W64 => exact checkStp64Insn_equiv hEq cc rt1 rt2 addr ops
          | W32 => exact checkStp32PairInsn_equiv hEq cc rt1 rt2 addr ops
      | addSubImm w op rd rn imm12 shift12 =>
          split <;> first
            | (rename_i heq; cases heq <;> exact checkArm64FramePtrSetup_equiv hEq cc _ ops)
            | exact checkArm64FramePtrSetup_equiv hEq cc _ ops
            | exact .none
      | _ => exact .none

private theorem findArm64MemExtInsnSplitAux_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) :
    ∀ (revPref ops : List Op),
      OptStateEquiv (findArm64MemExtInsnSplitAux cc localBaseOff? insn st1 revPref ops)
                    (findArm64MemExtInsnSplitAux cc localBaseOff? insn st2 revPref ops)
  | revPref, [] => by
      simp only [findArm64MemExtInsnSplitAux]
      step_opt checkArm64MemExtInsn_equiv hEq cc localBaseOff? insn revPref.reverse as hst'
      exact .some hst'
  | revPref, op :: more => by
      simp only [findArm64MemExtInsnSplitAux]
      step_opt checkArm64MemExtInsn_equiv hEq cc localBaseOff? insn revPref.reverse as hst'
      · exact .some hst'
      · exact findArm64MemExtInsnSplitAux_equiv hEq cc localBaseOff? insn (op :: revPref) more

theorem findArm64MemExtInsnSplit_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (cc : CallConv Arm64Loc) (localBaseOff? : Option Int) (insn : Instr) (ops : List Op) :
    OptStateEquiv (findArm64MemExtInsnSplit cc localBaseOff? insn st1 ops)
                  (findArm64MemExtInsnSplit cc localBaseOff? insn st2 ops) :=
  findArm64MemExtInsnSplitAux_equiv hEq cc localBaseOff? insn [] ops

private theorem findArm64StxrInsnSplitAux_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (cc : CallConv Arm64Loc) (insn : Instr) :
    ∀ (revPref ops : List Op),
      OptStateEquiv (findArm64StxrInsnSplitAux cc insn st1 revPref ops)
                    (findArm64StxrInsnSplitAux cc insn st2 revPref ops)
  | revPref, [] => by
      simp only [findArm64StxrInsnSplitAux]
      step_opt checkArm64StxrInsn_equiv hEq .erased cc insn revPref.reverse as hst'
      exact .some hst'
  | revPref, op :: more => by
      simp only [findArm64StxrInsnSplitAux]
      step_opt checkArm64StxrInsn_equiv hEq .erased cc insn revPref.reverse as hst'
      · exact .some hst'
      · exact findArm64StxrInsnSplitAux_equiv hEq cc insn (op :: revPref) more

private theorem findArm64StxrInsnSplit_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (cc : CallConv Arm64Loc) (insn : Instr) (ops : List Op) :
    OptStateEquiv (findArm64StxrInsnSplit cc insn st1 ops)
                  (findArm64StxrInsnSplit cc insn st2 ops) := by
  cases insn with
  | stxr _ _ _ _ _ => exact findArm64StxrInsnSplitAux_equiv hEq cc _ [] ops
  | _ => exact .none

private theorem findArm64FlagsSplitAux_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (lm : LeakModel) (cc : CallConv Arm64Loc) (insn : Instr) :
    ∀ (revPref ops : List Op),
      OptStateEquiv (findArm64FlagsSplitAux lm cc insn st1 revPref ops)
                    (findArm64FlagsSplitAux lm cc insn st2 revPref ops)
  | revPref, [] => by
      simp only [findArm64FlagsSplitAux]
      step_opt checkArm64FlagsInsn_equiv hEq lm cc insn revPref.reverse as hst'
      exact .some hst'
  | revPref, op :: more => by
      simp only [findArm64FlagsSplitAux]
      step_opt checkArm64FlagsInsn_equiv hEq lm cc insn revPref.reverse as hst'
      · exact .some hst'
      · exact findArm64FlagsSplitAux_equiv hEq lm cc insn (op :: revPref) more

private theorem findArm64FlagsSplit_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (ops : List Op) :
    OptStateEquiv (findArm64FlagsSplit lm cc insn st1 ops)
                  (findArm64FlagsSplit lm cc insn st2 ops) :=
  findArm64FlagsSplitAux_equiv hEq lm cc insn [] ops

/-! ## 7. `Arm64RulesCtrl`, `Arm64StackProbe` & `SVC` Congruence -/

theorem checkArm64Fallthrough_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (mcfg : MachCFG Instr) (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (nextPc : BitVec 64) (ops : List Op) (term : Term) :
    checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState nextPc st1 ops term =
    checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState nextPc st2 ops term := by
  cases term with
  | br tgt argVars =>
      simp only [checkArm64Fallthrough]
      step_opt checkFallthroughUndefLocMap_equiv (entryLocs tgt) argVars.reverse ops hEq.locEq as hlm'
      exact checkBranchTarget_equiv hlm' hEq mcfg entryLocs blkSpOff blkSaved blkRetState nextPc tgt argVars
  | unreachable => rfl
  | _ => rfl

private theorem checkArm64SvcRegs_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (nrVar : VarId) (sysArgs : List VarId) :
    checkArm64SvcRegs m1 nrVar sysArgs = checkArm64SvcRegs m2 nrVar sysArgs := by
  simp only [checkArm64SvcRegs, arm64Lookup_equiv h, checkLocsPrefixVars_equiv h]

private theorem checkArm64SvcExitingTerm_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (insn : Instr) (ops : List Op) (term : Term) :
    checkArm64SvcExitingTerm insn st1 ops term =
    checkArm64SvcExitingTerm insn st2 ops term := by
  unfold checkArm64SvcExitingTerm
  split
  · simp only [arm64Lookup_equiv hEq.locEq, checkLocsPrefixVars_equiv (hEq.locEq.shift 2)]
  · rfl

theorem checkArm64Term_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (pc : BitVec 64) (insn : Instr) (ops : List Op) (term : Term) :
    checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState pc insn st1 ops term =
    checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState pc insn st2 ops term := by
  unfold checkArm64Term
  split
  · rfl
  · exact checkBranchTarget_equiv hEq.locEq hEq mcfg entryLocs blkSpOff blkSaved blkRetState _ _ _
  · simp only [hEq.locEq.arm64CondOps]
    split_same
    simp only [checkBranchTarget_equiv (hEq.locEq.shift ops.length) hEq]
  · simp only [arm64CbzOps_equiv hEq.locEq]
    split_same
    simp only [checkBranchTarget_equiv (hEq.locEq.shift ops.length) hEq]
  · simp only [arm64TbzOps_equiv hEq.locEq]
    split_same
    simp only [checkBranchTarget_equiv (hEq.locEq.shift ops.length) hEq]
  · simp only [hEq.spEq, hEq.retEq, hEq.savedEq, checkLocsVars_equiv hEq.locEq]
  · exact checkArm64SvcExitingTerm_equiv hEq _ ops .unreachable
  · rfl

private theorem checkArm64TailCallTerm_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (insn : Instr) (ops : List Op) (term : Term) :
    checkArm64TailCallTerm ccTable cc insn st1 ops term =
    checkArm64TailCallTerm ccTable cc insn st2 ops term := by
  unfold checkArm64TailCallTerm
  split
  · simp only [hEq.spEq, hEq.retEq, hEq.savedEq, checkLocsVars_equiv hEq.locEq]
  · simp only [arm64Lookup_equiv hEq.locEq, hEq.spEq, hEq.retEq, hEq.savedEq,
      checkLocsVars_equiv hEq.locEq]
  · rfl

private theorem checkSwitchStrideArms_equiv {m1 m2 : LocMap Arm64Loc} {st1 st2 : Arm64StepState}
    (hm : LocMapEquiv m1 m2) (hEq : StepStateEquiv st1 st2)
    (mcfg : MachCFG Instr) (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (anchorPc : BitVec 64) (shift : Nat) :
    ∀ (i : Nat) (arms : List (BlockId × List VarId)),
      checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState m1 st1 anchorPc shift i arms =
      checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState m2 st2 anchorPc shift i arms
  | _, [] => rfl
  | i, (tgt, argVars) :: rest => by
      simp only [checkSwitchStrideArms,
        checkBranchTarget_equiv hm hEq mcfg entryLocs blkSpOff blkSaved blkRetState,
        checkSwitchStrideArms_equiv hm hEq mcfg entryLocs blkSpOff blkSaved blkRetState anchorPc shift (i + 1) rest]

private theorem checkSwitchTableArms_equiv {m1 m2 : LocMap Arm64Loc} {st1 st2 : Arm64StepState}
    (hm : LocMapEquiv m1 m2) (hEq : StepStateEquiv st1 st2)
    (mcfg : MachCFG Instr) (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (symBase : BitVec 64) :
    ∀ (addrs : List Arm64SwitchAddr) (arms : List (BlockId × List VarId)),
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState m1 st1 symBase addrs arms =
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState m2 st2 symBase addrs arms
  | [], [] => rfl
  | a :: addrsRest, (tgt, argVars) :: rest => by
      simp only [checkSwitchTableArms,
        checkBranchTarget_equiv hm hEq mcfg entryLocs blkSpOff blkSaved blkRetState,
        checkSwitchTableArms_equiv hm hEq mcfg entryLocs blkSpOff blkSaved blkRetState symBase addrsRest rest]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private theorem checkArm64SwitchTerm_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (mcfg : MachCFG Instr) (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (symBase : BitVec 64) (insn : Instr) (ops : List Op) (term : Term) :
    checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState symBase insn st1 ops term =
    checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState symBase insn st2 ops term := by
  unfold checkArm64SwitchTerm
  split
  · split_same
    split
    · rfl
    · rfl
    · simp only [arm64Lookup_equiv hEq.locEq, arm64HasGprVar_equiv hEq.locEq,
        checkSwitchStrideArms_equiv (hEq.locEq.shift _) hEq]
    · simp only [arm64Lookup_equiv hEq.locEq, arm64HasGprVar_equiv hEq.locEq]
      split
      · simp only [checkSwitchTableArms_equiv (hEq.locEq.shift _) hEq]
      · simp only [checkBranchTarget_equiv (hEq.locEq.shift _) hEq,
          checkSwitchTableArms_equiv (hEq.locEq.shift _) hEq]
  · rfl

private theorem arm64LocEq_refl (l : Arm64Loc) : arm64LocEq l l = true := by
  cases l <;> simp [arm64LocEq]

private theorem arm64LocMapEq_refl : ∀ (m : LocMap Arm64Loc), arm64LocMapEq m m = true
  | [] => rfl
  | (l, v) :: rest => by simp [arm64LocMapEq, arm64LocEq_refl l, arm64LocMapEq_refl rest]

private theorem savedLocState_beq_refl (s : SavedLocState) : SavedLocState.beq s s = true := by
  cases s with
  | inReg => rfl
  | spilled off w => cases w <;> simp [SavedLocState.beq, memWEq]

private theorem arm64SavedMapEq_refl : ∀ (m : PreservedMap Arm64Loc), arm64SavedMapEq m m = true
  | [] => rfl
  | (l, s) :: rest => by
      simp [arm64SavedMapEq, arm64LocEq_refl l, savedLocState_beq_refl s, arm64SavedMapEq_refl rest]

private theorem checkArm64SvcNoExitInsn_self_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (cc : CallConv Arm64Loc) (insn : Instr) (nrVar : VarId)
    (sysArgs : List VarId) :
    checkArm64SvcNoExitInsn cc insn st1
      { st1 with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st1.locMap 1) Arm64Loc.x0 0 }
      [.syscall nrVar sysArgs] =
    checkArm64SvcNoExitInsn cc insn st2
      { st2 with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st2.locMap 1) Arm64Loc.x0 0 }
      [.syscall nrVar sysArgs] := by
  unfold checkArm64SvcNoExitInsn
  split
  · simp only [checkArm64SvcRegs_equiv hEq.locEq, hEq.savedEq, hEq.retEq,
      decide_true, arm64SavedMapEq_refl, savedLocState_beq_refl, arm64LocMapEq_refl]
  · rfl

private theorem bindMissingSvcArgs_equiv :
    ∀ (locs : List Arm64Loc) {m1 m2 : LocMap Arm64Loc}, LocMapEquiv m1 m2 →
      ∀ (nBound : Nat) (remOps : List Op),
        OptLocPairEquiv (bindMissingSvcArgs locs m1 nBound remOps)
                        (bindMissingSvcArgs locs m2 nBound remOps)
  | [], _, _, h, _, _ => .some h
  | l :: ls, _, _, h, nBound, remOps => by
      simp only [bindMissingSvcArgs, arm64Lookup_equiv h l]
      split
      · exact bindMissingSvcArgs_equiv ls h nBound remOps
      · cases remOps with
        | cons op rest =>
            cases op with
            | undef ty =>
                cases ty with
                | int w =>
                    cases w with
                    | w64 => exact bindMissingSvcArgs_equiv ls ((h.shift 1).set l 0) (nBound + 1) rest
                    | _ => exact .none
                | _ => exact .none
            | _ => exact .none
        | nil => exact .none

private theorem checkArm64AtomSvc_equiv {st1 st2 : Arm64StepState} (hEq : StepStateEquiv st1 st2)
    (cc : CallConv Arm64Loc) (insn : Instr) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomSvc cc insn st1 remOps)
                  (checkArm64AtomSvc cc insn st2 remOps) := by
  unfold checkArm64AtomSvc
  split
  · split
    · simp only [checkArm64SvcNoExitInsn_self_equiv hEq]
      exact ite_state fun _ => by close_st hEq, (hEq.locEq.shift 1).set .x0 0
    · step_opt bindMissingSvcArgs_equiv arm64SyscallArgLocs hEq.locEq 0 remOps as hlmBind
      split_same
      have hBind : StepStateEquiv { st1 with locMap := _ } { st2 with locMap := _ } :=
        ⟨hlmBind, hEq.spEq, hEq.savedEq, hEq.retEq, hEq.spillsEq⟩
      rw [checkArm64SvcNoExitInsn_self_equiv hBind]
      exact ite_state fun _ => by close_st hEq, (hEq.locEq.shift _).set .x0 0
  · exact .none

private theorem stackProbeNextLocMap_equiv {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (limLoc : Arm64Loc) (iters : Nat) :
    LocMapEquiv (stackProbeNextLocMap m1 limLoc iters) (stackProbeNextLocMap m2 limLoc iters) :=
  ((((((h.shift _).kill limLoc).kill .sp).kill .flagN).kill .flagZ).kill .flagC).kill .flagV

private theorem checkArm64StackProbeLoopWords_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn0 : Instr) (w1 w2 w3 w4 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64StackProbeLoopWords cc localBaseOff insn0 w1 w2 w3 w4 st1 remOps)
                  (checkArm64StackProbeLoopWords cc localBaseOff insn0 w1 w2 w3 w4 st2 remOps) := by
  unfold checkArm64StackProbeLoopWords
  split
  · refine dite_rel (fun hLim => ?_) (fun _ => .none)
    simp only [hEq.spEq, hEq.savedEq, hEq.retEq]
    refine ite_state fun _ => ite_state fun _ => ?_
    split_same
    refine ite_state fun _ => ite_state fun _ => ?_
    split_same
    close_st hEq, stackProbeNextLocMap_equiv hEq.locEq _ _
  · exact .none

/-! ## 8. `Arm64AtomBridge.Checkers` Step & Reloc Congruence -/

private theorem arm64AtomCallNextLocMapFor_equiv {m1 m2 : LocMap Arm64Loc}
    (h : LocMapEquiv m1 m2) (flavor : AtomSep.AbiFlavor) (calleeCc : CallConv Arm64Loc) :
    LocMapEquiv (arm64AtomCallNextLocMapFor flavor m1 calleeCc)
                (arm64AtomCallNextLocMapFor flavor m2 calleeCc) :=
  (h.filter (arm64AtomCallSurvivingLocFor flavor)).pushLocs calleeCc.retLocs

private theorem arm64AtomCallNextLocMap_equiv {m1 m2 : LocMap Arm64Loc}
    (h : LocMapEquiv m1 m2) (calleeCc : CallConv Arm64Loc) :
    LocMapEquiv (arm64AtomCallNextLocMap m1 calleeCc)
                (arm64AtomCallNextLocMap m2 calleeCc) :=
  (h.filter arm64AtomCallSurvivingLoc).pushLocs calleeCc.retLocs

private theorem checkPreserveLow64Ops_equiv {p1 p2 : LocMap Arm64Loc} (hp : LocMapEquiv p1 p2) :
    ∀ (regs : List Nat) (shift : Nat) {c1 c2 : LocMap Arm64Loc}, LocMapEquiv c1 c2 →
      ∀ (remOps : List Op),
        OptLocPairEquiv (checkPreserveLow64Ops p1 shift c1 regs remOps)
                        (checkPreserveLow64Ops p2 shift c2 regs remOps)
  | [], _, _, _, hc, _ => .some hc
  | k :: ks, shift, _, _, hc, remOps => by
      simp only [checkPreserveLow64Ops]
      refine dite_rel (fun hk => ?_) (fun _ => .none)
      simp only [arm64Lookup_equiv hp]
      split
      · exact checkPreserveLow64Ops_equiv hp ks shift hc remOps
      · split
        · refine ite_rel (fun _ => ?_) (fun _ => .none)
          exact checkPreserveLow64Ops_equiv hp ks (shift + 1) ((hc.shift 1).set _ 0) _
        · exact .none

private theorem checkArm64AtomUndefLocs_equiv (cc : CallConv Arm64Loc) :
    ∀ (ls : List Arm64Loc) {s1 s2 : Arm64StepState}, StepStateEquiv s1 s2 → ∀ (ops : List Op),
      OptStateEquiv (checkArm64AtomUndefLocs cc ls s1 ops)
                    (checkArm64AtomUndefLocs cc ls s2 ops)
  | [], _, _, h, _ => .some h
  | l :: ls, _, _, h, [] => .none
  | l :: ls, s1, s2, h, op :: rest => by
      cases op with
      | undef ty =>
          simp only [checkArm64AtomUndefLocs, canClobberLoc_equiv h]
          refine ite_state fun _ => ?_
          have h' : StepStateEquiv
              { s1 with locMap := @LocMap.set Arm64Loc arm64LocDecEq (s1.locMap.shift 1) l 0 }
              { s2 with locMap := @LocMap.set Arm64Loc arm64LocDecEq (s2.locMap.shift 1) l 0 } :=
            ⟨(h.locEq.shift 1).set l 0, h.spEq, h.savedEq, h.retEq, h.spillsEq⟩
          exact checkArm64AtomUndefLocs_equiv cc ls h' rest
      | _ => exact .none

private theorem checkArm64AtomMovkUndef_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (insn : Instr) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomMovkUndef cc insn s1 remOps)
                  (checkArm64AtomMovkUndef cc insn s2 remOps) := by
  unfold checkArm64AtomMovkUndef
  split
  · split_same
    step_opt checkArm64AtomUndefLocs_equiv cc _ h remOps as h1
    step_opt findArm64InsnSplit_equiv h1 .erased cc 0#64 _ _ as h2
    exact .some h2
  · exact .none

private theorem checkArm64AtomSpFlagsStep_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (localBaseOff : Int) (insn : Instr) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomSpFlagsStep cc localBaseOff insn s1 remOps)
                  (checkArm64AtomSpFlagsStep cc localBaseOff insn s2 remOps) := by
  unfold checkArm64AtomSpFlagsStep
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  cases remOps with
  | nil => exact .none
  | cons op0 rest =>
      have hSp : StepStateEquiv
          { s1 with locMap := @LocMap.set Arm64Loc arm64LocDecEq (s1.locMap.shift 1) .sp 0 }
          { s2 with locMap := @LocMap.set Arm64Loc arm64LocDecEq (s2.locMap.shift 1) .sp 0 } :=
        ⟨(h.locEq.shift 1).set .sp 0, h.spEq, h.savedEq, h.retEq, h.spillsEq⟩
      dsimp +zetaHave only
      rw [show s1.spOffset - localBaseOff = s2.spOffset - localBaseOff by rw [h.spEq]]
      refine ite_state fun _ => ?_
      step_opt findArm64FlagsSplit_equiv hSp .erased cc insn rest as h1
      close_st h1, h1.locEq.kill .sp

private theorem checkArm64AtomGoFramePtrSetup_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (insn : Instr) :
    OptStEquiv (checkArm64AtomGoFramePtrSetup cc insn s1)
               (checkArm64AtomGoFramePtrSetup cc insn s2) := by
  unfold checkArm64AtomGoFramePtrSetup
  split
  · simp only [h.savedEq, h.retEq]
    exact ite_st fun _ => by close_st h, h.locEq.kill .x29
  · exact .none

private theorem checkArm64AtomGoMedPrologue_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (i0 i1 i2 : Instr)
    (freeSlots : List Int) :
    OptStateEquiv (checkArm64AtomGoMedPrologue cc i0 i1 i2 s1 freeSlots)
                  (checkArm64AtomGoMedPrologue cc i0 i1 i2 s2 freeSlots) := by
  unfold checkArm64AtomGoMedPrologue
  split
  · split_same
    simp only [h.savedEq, h.retEq, h.spEq]
    refine ite_state fun _ => ?_
    step_opt spillSingleReg_equiv h cc (.gpr 29#5) _ as h1
    step_opt spillSingleReg_equiv h1 cc (.gpr 30#5) _ as h2
    split_same; split_same
    close_st h2, (h2.locEq.kill .x20).kill .sp
  · exact .none

private theorem checkArm64AtomGoLargePrologueTail_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (deltaBv : BitVec 64)
    (iSub iStp iMov : Instr) (freeSlots : List Int) :
    OptStateEquiv (checkArm64AtomGoLargePrologueTail cc deltaBv iSub iStp iMov s1 freeSlots)
                  (checkArm64AtomGoLargePrologueTail cc deltaBv iSub iStp iMov s2 freeSlots) := by
  unfold checkArm64AtomGoLargePrologueTail
  split
  · split_same
    simp only [h.savedEq, h.retEq, h.spEq]
    refine ite_state fun _ => ?_
    step_opt spillSingleReg_equiv h cc (.gpr 29#5) _ as h1
    step_opt spillSingleReg_equiv h1 cc (.gpr 30#5) _ as h2
    split_same; split_same
    close_st h2, ((h2.locEq.kill .x27).kill .x20).kill .sp
  · exact .none

private theorem checkArm64AtomGoLargePrologue_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (i0 i1 i2 i3 : Instr)
    (freeSlots : List Int) :
    OptStateEquiv (checkArm64AtomGoLargePrologue cc i0 i1 i2 i3 s1 freeSlots)
                  (checkArm64AtomGoLargePrologue cc i0 i1 i2 i3 s2 freeSlots) := by
  unfold checkArm64AtomGoLargePrologue
  split
  · exact checkArm64AtomGoLargePrologueTail_equiv h cc _ i1 i2 i3 freeSlots
  · exact .none

private theorem checkArm64AtomGoLargePrologueMovk_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (i0 i1 i2 i3 i4 : Instr)
    (freeSlots : List Int) :
    OptStateEquiv (checkArm64AtomGoLargePrologueMovk cc i0 i1 i2 i3 i4 s1 freeSlots)
                  (checkArm64AtomGoLargePrologueMovk cc i0 i1 i2 i3 i4 s2 freeSlots) := by
  unfold checkArm64AtomGoLargePrologueMovk
  split
  · exact checkArm64AtomGoLargePrologueTail_equiv h cc _ i2 i3 i4 freeSlots
  · exact .none

private theorem checkArm64AtomGoLargeEpilogueTail_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (deltaBv : BitVec 64) (iAdd : Instr) :
    OptStEquiv (checkArm64AtomGoLargeEpilogueTail cc deltaBv iAdd s1)
               (checkArm64AtomGoLargeEpilogueTail cc deltaBv iAdd s2) := by
  unfold checkArm64AtomGoLargeEpilogueTail
  split
  · simp only [h.savedEq, h.retEq, h.spEq]
    exact ite_st fun _ => by close_st h, (h.locEq.kill .x27).kill .sp
  · exact .none

private theorem checkArm64AtomGoLargeEpilogue_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (i0 i1 : Instr) :
    OptStEquiv (checkArm64AtomGoLargeEpilogue cc i0 i1 s1)
               (checkArm64AtomGoLargeEpilogue cc i0 i1 s2) := by
  unfold checkArm64AtomGoLargeEpilogue
  split
  · exact checkArm64AtomGoLargeEpilogueTail_equiv h cc _ i1
  · exact .none

private theorem checkArm64AtomGoLargeEpilogueMovk_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (i0 i1 i2 : Instr) :
    OptStEquiv (checkArm64AtomGoLargeEpilogueMovk cc i0 i1 i2 s1)
               (checkArm64AtomGoLargeEpilogueMovk cc i0 i1 i2 s2) := by
  unfold checkArm64AtomGoLargeEpilogueMovk
  split
  · exact checkArm64AtomGoLargeEpilogueTail_equiv h cc _ i2
  · exact .none

private theorem checkArm64AtomGoMultiInsnFast_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (curOff n : Nat) (remRest : List (BitVec 8)) (insn0 : Instr) (freeSlots : List Int) :
    OptMidStEquiv (checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn0 s1 freeSlots)
                  (checkArm64AtomGoMultiInsnFast atom cc curOff n remRest insn0 s2 freeSlots) := by
  unfold checkArm64AtomGoMultiInsnFast
  split
  · cases n with
    | zero => exact .none
    | succ m =>
        split_same
        step_opt checkArm64AtomGoLargeEpilogue_equiv h cc _ _ as h1
        · exact .some h1
        refine ite_prop (fun _ => ?_) (fun _ => .none)
        split_same
        step_opt checkArm64AtomGoLargeEpilogueMovk_equiv h cc _ _ _ as h2
        · exact .some h2
        refine ite_prop (fun _ => ?_) (fun _ => .none)
        split_same
        step_opt checkArm64AtomGoLargePrologue_equiv h cc _ _ _ _ freeSlots as h3
        · exact .some h3
        refine ite_prop (fun _ => ?_) (fun _ => .none)
        split_same
        step_opt checkArm64AtomGoLargePrologueMovk_equiv h cc _ _ _ _ _ freeSlots as h4
        exact .some h4
  · cases n with
    | zero => exact .none
    | succ m =>
        cases m with
        | zero => exact .none
        | succ _ =>
            split_same; split_same
            step_opt checkArm64AtomGoMedPrologue_equiv h cc _ _ _ freeSlots as h1
            exact .some h1
  · exact .none

private theorem checkArm64AtomStpD64Spill_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (insn : Instr) (freeSlots : List Int) :
    OptStateEquiv (checkArm64AtomStpD64Spill insn s1 freeSlots)
                  (checkArm64AtomStpD64Spill insn s2 freeSlots) := by
  unfold checkArm64AtomStpD64Spill
  split
  · split_same
    simp only [h.spEq, h.savedEq]
    refine ite_state fun _ => ite_state fun _ => ite_state fun _ => ?_
    split_same; split_same
    close_st h, h.locEq
  · exact .none

private theorem checkArm64AtomLdpD64Reload_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (insn : Instr) (freeSlots : List Int) :
    OptStateEquiv (checkArm64AtomLdpD64Reload insn s1 freeSlots)
                  (checkArm64AtomLdpD64Reload insn s2 freeSlots) := by
  unfold checkArm64AtomLdpD64Reload
  split
  · split_same
    simp only [h.spEq, h.savedEq]
    refine ite_state fun _ => ite_state fun _ => ite_state fun _ => ?_
    close_st h, (h.locEq.kill _).kill _
  · exact .none

private theorem checkArm64AtomD64Prologue_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (insn : Instr) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) :
    OptStateEquiv (checkArm64AtomD64Prologue insn s1 freeSlots d64Spills)
                  (checkArm64AtomD64Prologue insn s2 freeSlots d64Spills) := by
  unfold checkArm64AtomD64Prologue
  step_opt checkArm64PrologueStpSimdD64Spill_equiv h insn as h1
  · simp only [h.spEq]
    refine ite_state fun _ => ?_
    split_same; split_same; exact .some h1
  · step_opt checkArm64PrologueStrSimdD64Spill_equiv h insn as h2
    simp only [h.spEq]
    refine ite_state fun _ => ?_
    split_same; exact .some h2

private theorem checkArm64AtomD64Epilogue_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (insn : Instr)
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) :
    OptStateEquiv (checkArm64AtomD64Epilogue cc insn s1 freeSlots d64Spills)
                  (checkArm64AtomD64Epilogue cc insn s2 freeSlots d64Spills) := by
  unfold checkArm64AtomD64Epilogue
  step_opt checkArm64EpilogueLdpSimdD64Reload_equiv h cc insn as h1
  · simp only [h.spEq]
    refine ite_state fun _ => ?_
    split_same; split_same; exact .some h1
  · step_opt checkArm64EpilogueLdrSimdD64Reload_equiv h cc insn as h2
    simp only [h.spEq]
    refine ite_state fun _ => ?_
    split_same; exact .some h2

private theorem checkArm64AtomMixedStep_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (freeSlots : List Int) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomMixedStep cc localBaseOff? insn s1 freeSlots remOps)
                  (checkArm64AtomMixedStep cc localBaseOff? insn s2 freeSlots remOps) := by
  unfold checkArm64AtomMixedStep
  cases localBaseOff? with
  | none => exact .none
  | some lb =>
      simp only [Option.bind_some]
      step_opt checkArm64MixedStpSpill_equiv h cc lb insn remOps as h1
      · split_same; exact .some h1
      · step_opt checkArm64MixedLdpReload_equiv h cc lb insn remOps as h2
        exact .some h2

private theorem checkArm64AtomSelfCall_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (disp : BitVec 64) (op : Op) :
    OptStEquiv (checkArm64AtomSelfCall atom ccTable cc hints off disp s1 op)
               (checkArm64AtomSelfCall atom ccTable cc hints off disp s2 op) := by
  unfold checkArm64AtomSelfCall
  split
  · refine ite_rel (fun _ => .none) (fun _ => ?_)
    split_same; split_same
    simp only [h.spEq, checkLocsVars_equiv h.locEq, h.retEq, h.savedEq]
    exact ite_st fun _ => by close_st h, arm64AtomCallNextLocMapFor_equiv h.locEq _ _
  · exact .none

private theorem checkArm64AtomBlr_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (op : Op) :
    OptStEquiv (checkArm64AtomBlr ccTable cc hints off insn s1 op)
               (checkArm64AtomBlr ccTable cc hints off insn s2 op) := by
  unfold checkArm64AtomBlr
  split
  · split_same
    split
    · split_same
      simp only [arm64Lookup_equiv h.locEq, h.spEq, checkLocsVars_equiv h.locEq, h.retEq, h.savedEq]
      exact ite_st fun _ => by close_st h, arm64AtomCallNextLocMapFor_equiv h.locEq _ _
    · refine ite_rel (fun _ => .none) (fun _ => ?_)
      split
      · split_same; split_same
        simp only [arm64Lookup_equiv h.locEq, h.spEq, checkLocsVars_equiv h.locEq, h.retEq, h.savedEq]
        exact ite_st fun _ => by close_st h, arm64AtomCallNextLocMapFor_equiv h.locEq _ _
      · split_same
        simp only [arm64Lookup_equiv h.locEq, h.spEq, checkLocsVars_equiv h.locEq, h.retEq, h.savedEq]
        exact ite_st fun _ => by close_st h, arm64AtomCallNextLocMapFor_equiv h.locEq _ _
  · exact .none

private theorem checkArm64AtomSelfAdr_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (op : Op) :
    OptStEquiv (checkArm64AtomSelfAdr atom cc hints off insn s1 op)
               (checkArm64AtomSelfAdr atom cc hints off insn s2 op) := by
  unfold checkArm64AtomSelfAdr
  split
  · refine ite_st fun _ => ite_st fun _ => ?_
    split_same
    simp only [canClobberLoc_equiv h]
    exact ite_st fun _ => by close_st h, (h.locEq.shift 1).set _ 0
  · exact .none

private theorem OptStateEquiv.map_pair_left {α β : Type} {o1 o2 : Option (Arm64StepState × β)}
    (h : OptStateEquiv o1 o2) (a : α) :
    OptMidStEquiv (o1.map fun (st', b) => (a, st', b))
                  (o2.map fun (st', b) => (a, st', b)) := by
  cases h with | none => exact .none | some hs => exact .some hs

private theorem checkArm64AtomStackProbeFast_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (localBaseOff : Option Int) (curOff : Nat) (remRest : List (BitVec 8))
    (insn : Instr) (remOps : List Op) :
    OptMidStEquiv (checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest insn s1 remOps)
                  (checkArm64AtomStackProbeFast atom cc localBaseOff curOff remRest insn s2 remOps) := by
  unfold checkArm64AtomStackProbeFast
  split
  · split_same; split_same; split_same; split_same
    refine ite_midSt fun _ => ?_
    exact (checkArm64StackProbeLoopWords_equiv h cc _ _ _ _ _ _ remOps).map_pair_left _
  · exact .none

private theorem checkArm64AtomTailBr_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (remOps : List Op) (term : Term) :
    checkArm64AtomTailBr ccTable cc hints off insn s1 remOps term =
    checkArm64AtomTailBr ccTable cc hints off insn s2 remOps term := by
  unfold checkArm64AtomTailBr
  refine ite_rel (fun _ => rfl) (fun _ => ?_)
  split
  · split_same
    split
    · split_same
      simp only [arm64Lookup_equiv h.locEq, h.spEq, h.retEq, h.savedEq, checkLocsVars_equiv h.locEq]
    · split
      · split_same; split_same
        simp only [arm64Lookup_equiv h.locEq, h.spEq, h.retEq, h.savedEq, checkLocsVars_equiv h.locEq]
      · split_same
        simp only [arm64Lookup_equiv h.locEq, h.spEq, h.retEq, h.savedEq, checkLocsVars_equiv h.locEq]
  · rfl

private theorem checkArm64AtomSwitch_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (insn : Instr) (remOps : List Op) (term : Term) :
    checkArm64AtomSwitch atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off insn s1 remOps term =
    checkArm64AtomSwitch atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off insn s2 remOps term := by
  unfold checkArm64AtomSwitch
  split
  · split_same
    simp only [checkArm64SwitchTerm_equiv h]
  · rfl

private theorem checkArm64AtomTailBrFast_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (remOps : List Op) (term : Term) :
    checkArm64AtomTailBrFast ccTable cc hints off insn s1 remOps term =
    checkArm64AtomTailBrFast ccTable cc hints off insn s2 remOps term := by
  cases insn <;> try rfl
  exact checkArm64AtomTailBr_equiv h ccTable cc hints off _ remOps term

private theorem checkArm64AtomSwitchFast_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (insn : Instr) (remOps : List Op) (term : Term) :
    checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off insn s1 remOps term =
    checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off insn s2 remOps term := by
  cases insn <;> try rfl
  exact checkArm64AtomSwitch_equiv h atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off _ remOps term

private theorem checkArm64AtomNoRelocStepFast_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (freeSlots : List Int) (remOps : List Op)
    (reqCpu : _root_.Arm64.CpuProfile := .baseline) :
    OptStateEquiv (checkArm64AtomNoRelocStepFast cc localBaseOff? insn s1 freeSlots remOps reqCpu)
                  (checkArm64AtomNoRelocStepFast cc localBaseOff? insn s2 freeSlots remOps reqCpu) := by
  have hSplit : ∀ {st1 st2 : Arm64StepState} (hs : StepStateEquiv st1 st2) (ops : List Op),
      OptStateEquiv
        (match findArm64InsnSplitFast .erased cc 0#64 insn st1 ops with
         | some (st', _, ops2) => some (st', freeSlots, ops2) | none => none)
        (match findArm64InsnSplitFast .erased cc 0#64 insn st2 ops with
         | some (st', _, ops2) => some (st', freeSlots, ops2) | none => none) := by
    intro st1 st2 hs ops
    step_opt findArm64InsnSplitFast_equiv hs .erased cc 0#64 insn ops as h'
    exact .some h'
  have hSplitExt : OptStateEquiv
      (match findArm64InsnSplitFast .erased cc 0#64 insn s1 remOps with
       | some (st', _, ops2) => some (st', freeSlots, ops2)
       | none => match findArm64MemExtInsnSplit cc localBaseOff? insn s1 remOps with
         | some (st', _, ops2) => some (st', freeSlots, ops2) | none => none)
      (match findArm64InsnSplitFast .erased cc 0#64 insn s2 remOps with
       | some (st', _, ops2) => some (st', freeSlots, ops2)
       | none => match findArm64MemExtInsnSplit cc localBaseOff? insn s2 remOps with
         | some (st', _, ops2) => some (st', freeSlots, ops2) | none => none) := by
    step_opt findArm64InsnSplitFast_equiv h .erased cc 0#64 insn remOps as h'
    · exact .some h'
    · step_opt findArm64MemExtInsnSplit_equiv h cc localBaseOff? insn remOps as h2
      exact .some h2
  cases insn with
  | adr _ _ _ => exact .none
  | stp w _ _ _ =>
      cases w with
      | W32 => exact hSplitExt
      | W64 =>
          unfold checkArm64AtomNoRelocStepFast; simp only
          step_opt checkArm64PrologueStpSpill_equiv h cc _ as h1
          · simp only [h.spEq]; refine ite_state fun _ => ?_
            split_same; split_same; exact .some h1
          · exact hSplitExt
  | ldp w signed _ _ _ =>
      cases w with
      | W32 => exact hSplitExt
      | W64 =>
          cases signed with
          | true => exact hSplit h remOps
          | false =>
              unfold checkArm64AtomNoRelocStepFast; simp only
              step_opt checkArm64EpilogueLdpReload_equiv h cc _ as h1
              · simp only [h.spEq]; exact ite_state fun _ => .some h1
              · exact hSplitExt
  | str sz _ addr =>
      cases addr with
      | Offset base _ | UnscaledOffset base _ =>
          cases base with
          | sp =>
              cases sz with
              | X64 =>
                  unfold checkArm64AtomNoRelocStepFast; simp only
                  step_opt checkArm64PrologueStrSpill_equiv h cc _ as h1
                  · simp only [h.spEq]; refine ite_state fun _ => ?_
                    split_same; exact .some h1
                  · exact hSplitExt
              | _ => exact hSplitExt
          | _ => exact hSplit h remOps
      | PreIndex base _ =>
          cases base with
          | sp =>
              cases sz with
              | X64 =>
                  unfold checkArm64AtomNoRelocStepFast; simp only
                  step_opt checkArm64PrologueStrSpill_equiv h cc _ as h1
                  · simp only [h.spEq]; refine ite_state fun _ => ?_
                    split_same; exact .some h1
                  · exact hSplit h remOps
              | _ => exact hSplit h remOps
          | _ => exact hSplit h remOps
      | PostIndex base _ =>
          cases base with
          | sp => exact hSplitExt
          | _ => exact hSplit h remOps
      | _ => exact hSplit h remOps
  | ldr w sz signed _ addr =>
      cases addr with
      | Offset base _ | UnscaledOffset base _ =>
          cases base with
          | sp =>
              cases w <;> cases sz <;> cases signed <;> try exact hSplitExt
              unfold checkArm64AtomNoRelocStepFast; simp only
              step_opt checkArm64EpilogueLdrReload_equiv h cc _ as h1
              · simp only [h.spEq]; exact ite_state fun _ => .some h1
              · exact hSplitExt
          | _ => exact hSplit h remOps
      | PostIndex base _ =>
          cases base with
          | sp =>
              cases w <;> cases sz <;> cases signed <;> try exact hSplit h remOps
              unfold checkArm64AtomNoRelocStepFast; simp only
              step_opt checkArm64EpilogueLdrReload_equiv h cc _ as h1
              · simp only [h.spEq]; exact ite_state fun _ => .some h1
              · exact hSplit h remOps
          | _ => exact hSplit h remOps
      | _ => exact hSplit h remOps
  | system _ _ =>
      unfold checkArm64AtomNoRelocStepFast; simp only
      step_opt checkArm64AtomSvc_equiv h cc _ remOps as h1
      exact .some h1
  | addSubImm w _ _ rn _ _ =>
      cases w <;> cases rn <;> try exact hSplit h remOps
      unfold checkArm64AtomNoRelocStepFast; simp only
      step_opt findArm64InsnSplitFast_equiv h .erased cc 0#64 _ remOps as h1
      · exact .some h1
      step_opt findArm64MemExtInsnSplit_equiv h cc localBaseOff? _ remOps as h2
      · exact .some h2
      cases localBaseOff? with
      | none => exact .none
      | some lb =>
          simp only [Option.bind_some]
          step_opt checkArm64AtomSpFlagsStep_equiv h cc lb _ remOps as h3
          exact .some h3
  | addSubExt w _ _ rn _ _ _ =>
      cases w <;> cases rn <;> try exact hSplit h remOps
      unfold checkArm64AtomNoRelocStepFast; simp only
      step_opt findArm64InsnSplitFast_equiv h .erased cc 0#64 _ remOps as h1
      · exact .some h1
      cases localBaseOff? with
      | none => exact .none
      | some lb =>
          simp only [Option.bind_some]
          step_opt checkArm64AtomSpFlagsStep_equiv h cc lb _ remOps as h3
          exact .some h3
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
      cases addr with
      | Offset base _ | UnscaledOffset base _ =>
          cases base with
          | sp => exact hSplitExt
          | _ => exact hSplit h remOps
      | _ => exact hSplit h remOps
  | moveWide _ op rd _ _ =>
      cases op with
      | MOVK =>
          unfold checkArm64AtomNoRelocStepFast; simp only
          step_opt findArm64InsnSplitFast_equiv h .erased cc 0#64 _ remOps as h1
          · exact .some h1
          split_same
          step_opt checkArm64AtomUndefLocs_equiv cc _ h remOps as h2
          exact hSplit h2 _
      | _ => exact hSplit h remOps
  | _ =>
      dsimp only [checkArm64AtomNoRelocStepFast]
      split
      · exact .none
      · exact hSplit h remOps

theorem checkArm64AtomNonRelocStepFast_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (localBaseOff : Option Int)
    (anyBlkD64 forbidTpidr : Bool) (n curOff : Nat) (w : BitVec 32)
    (remRest : List (BitVec 8)) (insn : Instr) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    NonRelocStepResEquiv
      (checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff w remRest insn st1 freeSlots d64Spills remOps)
      (checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff w remRest insn st2 freeSlots d64Spills remOps) := by
  have hFast : NonRelocStepResEquiv
      (match findArm64InsnSplitFast .erased cc 0#64 insn st1 remOps with
       | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest | none => .fail)
      (match findArm64InsnSplitFast .erased cc 0#64 insn st2 remOps with
       | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest | none => .fail) := by
    step_opt findArm64InsnSplitFast_equiv hEq .erased cc 0#64 insn remOps as h'
    exact .step1 h'
  have hNoReloc : NonRelocStepResEquiv
      (match checkArm64AtomNoRelocStepFast cc localBaseOff insn st1 freeSlots remOps hints.reqCpu with
       | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest | none => .fail)
      (match checkArm64AtomNoRelocStepFast cc localBaseOff insn st2 freeSlots remOps hints.reqCpu with
       | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest | none => .fail) := by
    step_opt checkArm64AtomNoRelocStepFast_equiv hEq cc localBaseOff insn freeSlots remOps hints.reqCpu as h'
    exact .step1 h'
  cases insn with
  | system isBrk imm16 =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      exact ite_rel (fun _ => .fail) (fun _ => hNoReloc)
  | sysReg isRead sysreg _ =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      exact ite_rel (fun _ => .fail) (fun _ => hFast)
  | bl disp =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      cases remOps with
      | nil => exact hFast
      | cons op opsRest =>
          step_opt checkArm64AtomSelfCall_equiv hEq atom ccTable cc hints curOff disp op as h'
          exact .step1 h'
  | blr _ =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      cases remOps with
      | nil => exact hFast
      | cons op opsRest =>
          step_opt checkArm64AtomBlr_equiv hEq ccTable cc hints curOff _ op as h'
          exact .step1 h'
  | adr page _ _ =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      refine ite_rel (fun _ => ?_) (fun _ => .fail)
      cases remOps with
      | nil => exact .fail
      | cons op opsRest =>
          step_opt checkArm64AtomSelfAdr_equiv hEq atom cc hints curOff _ op as h'
          exact .step1 h'
  | addSubImm rw op rd rn imm12 shift12 =>
      cases rw <;> cases rn <;> try exact hFast
      cases op with
      | SUB =>
          cases rd with
          | gpr r =>
              have hSubTail : NonRelocStepResEquiv
                  (match (if r == 20#5 then checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                      (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st1 freeSlots else none) with
                   | some (extra, st', fs', remAfter) => .goMulti extra remAfter st' fs'
                   | none => match checkArm64AtomNoRelocStepFast cc localBaseOff
                       (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st1 freeSlots remOps hints.reqCpu with
                     | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                     | none => match checkArm64AtomGoFramePtrSetup cc
                         (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st1 with
                       | some st' => .step1 st' freeSlots d64Spills remOps | none => .fail)
                  (match (if r == 20#5 then checkArm64AtomGoMultiInsnFast atom cc curOff n remRest
                      (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st2 freeSlots else none) with
                   | some (extra, st', fs', remAfter) => .goMulti extra remAfter st' fs'
                   | none => match checkArm64AtomNoRelocStepFast cc localBaseOff
                       (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st2 freeSlots remOps hints.reqCpu with
                     | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                     | none => match checkArm64AtomGoFramePtrSetup cc
                         (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st2 with
                       | some st' => .step1 st' freeSlots d64Spills remOps | none => .fail) := by
                have hNoRelGo : NonRelocStepResEquiv
                    (match checkArm64AtomNoRelocStepFast cc localBaseOff
                        (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st1 freeSlots remOps hints.reqCpu with
                     | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                     | none => match checkArm64AtomGoFramePtrSetup cc
                         (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st1 with
                       | some st' => .step1 st' freeSlots d64Spills remOps | none => .fail)
                    (match checkArm64AtomNoRelocStepFast cc localBaseOff
                        (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st2 freeSlots remOps hints.reqCpu with
                     | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
                     | none => match checkArm64AtomGoFramePtrSetup cc
                         (.addSubImm .W64 .SUB (.gpr r) .sp imm12 shift12) st2 with
                       | some st' => .step1 st' freeSlots d64Spills remOps | none => .fail) := by
                  step_opt checkArm64AtomNoRelocStepFast_equiv hEq cc localBaseOff _ freeSlots remOps hints.reqCpu as h1
                  · exact .step1 h1
                  step_opt checkArm64AtomGoFramePtrSetup_equiv hEq cc _ as h2
                  exact .step1 h2
                cases (r == 20#5) with
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hNoRelGo
                | true =>
                    simp only [↓reduceIte]
                    step_opt checkArm64AtomGoMultiInsnFast_equiv hEq atom cc curOff n remRest _ freeSlots as h1
                    · exact .goMulti h1
                    · exact hNoRelGo
              cases shift12 with
              | false => exact hSubTail
              | true =>
                  unfold checkArm64AtomNonRelocStepFast; simp only
                  step_opt checkArm64AtomStackProbeFast_equiv hEq atom cc localBaseOff curOff remRest _ remOps as h1
                  · exact .probe5 h1
                  · exact hSubTail
          | _ => exact hNoReloc
      | ADD =>
          cases rd with
          | gpr _ =>
              unfold checkArm64AtomNonRelocStepFast; simp only
              step_opt checkArm64AtomNoRelocStepFast_equiv hEq cc localBaseOff _ freeSlots remOps hints.reqCpu as h1
              · exact .step1 h1
              step_opt checkArm64FramePtrSetup_equiv hEq cc _ [] as h2
              exact .step1 h2
          | _ => exact hNoReloc
      | _ => exact hNoReloc
  | addSubExt rw _ _ rn _ _ _ =>
      cases rw <;> cases rn <;> try exact hFast
      exact hNoReloc
  | stpSimd sz vt1 vt2 addr =>
      cases sz with
      | D64 =>
          unfold checkArm64AtomNonRelocStepFast; simp only
          cases (!d64Spills.isEmpty || anyBlkD64) with
          | true =>
              simp only [↓reduceIte]
              step_opt checkArm64AtomD64Prologue_equiv hEq _ freeSlots d64Spills as h1
              · exact .step1 h1
              · exact hNoReloc
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases (checkArm64AtomStpD64Spill_equiv hEq (.stpSimd .D64 vt1 vt2 addr) freeSlots).cases_eq with
                ⟨h1a, h1b⟩ | ⟨_, _, _, h1a, h1b, hst⟩
              · simp only [h1a, h1b]
                step_opt checkArm64AtomD64Prologue_equiv hEq _ freeSlots d64Spills as h2
                · exact .step1 h2
                · exact hNoReloc
              · simp only [h1a, h1b]; exact .step1 hst
      | _ =>
          cases addr with
          | Offset base _ | UnscaledOffset base _ =>
              cases base with | sp => exact hNoReloc | _ => exact hFast
          | _ => exact hFast
  | ldpSimd sz vt1 vt2 addr =>
      cases sz with
      | D64 =>
          unfold checkArm64AtomNonRelocStepFast; simp only
          cases (!d64Spills.isEmpty || anyBlkD64) with
          | true =>
              simp only [↓reduceIte]
              step_opt checkArm64AtomD64Epilogue_equiv hEq cc _ freeSlots d64Spills as h1
              · exact .step1 h1
              · exact hNoReloc
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases (checkArm64AtomLdpD64Reload_equiv hEq (.ldpSimd .D64 vt1 vt2 addr) freeSlots).cases_eq with
                ⟨h1a, h1b⟩ | ⟨_, _, _, h1a, h1b, hst⟩
              · simp only [h1a, h1b]
                step_opt checkArm64AtomD64Epilogue_equiv hEq cc _ freeSlots d64Spills as h2
                · exact .step1 h2
                · exact hNoReloc
              · simp only [h1a, h1b]; exact .step1 hst
      | _ =>
          cases addr with
          | Offset base _ | UnscaledOffset base _ =>
              cases base with | sp => exact hNoReloc | _ => exact hFast
          | _ => exact hFast
  | strSimd sz _ addr =>
      cases sz with
      | D64 =>
          unfold checkArm64AtomNonRelocStepFast; simp only
          step_opt checkArm64AtomD64Prologue_equiv hEq _ freeSlots d64Spills as h1
          · exact .step1 h1
          · exact hNoReloc
      | _ =>
          cases addr with
          | Offset base _ | UnscaledOffset base _ =>
              cases base with | sp => exact hNoReloc | _ => exact hFast
          | _ => exact hFast
  | ldrSimd sz _ addr =>
      cases sz with
      | D64 =>
          unfold checkArm64AtomNonRelocStepFast; simp only
          step_opt checkArm64AtomD64Epilogue_equiv hEq cc _ freeSlots d64Spills as h1
          · exact .step1 h1
          · exact hNoReloc
      | _ =>
          cases addr with
          | Offset base _ | UnscaledOffset base _ =>
              cases base with | sp => exact hNoReloc | _ => exact hFast
          | _ => exact hFast
  | stp rw _ _ _ =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      step_opt checkArm64AtomNoRelocStepFast_equiv hEq cc localBaseOff _ freeSlots remOps hints.reqCpu as h1
      · exact .step1 h1
      cases rw with
      | W32 => exact .fail
      | W64 =>
          step_opt checkArm64AtomMixedStep_equiv hEq cc localBaseOff _ freeSlots remOps as h2
          exact .step1 h2
  | ldp rw signed _ _ _ =>
      unfold checkArm64AtomNonRelocStepFast; simp only
      step_opt checkArm64AtomNoRelocStepFast_equiv hEq cc localBaseOff _ freeSlots remOps hints.reqCpu as h1
      · exact .step1 h1
      cases rw <;> cases signed <;> try exact .fail
      step_opt checkArm64AtomMixedStep_equiv hEq cc localBaseOff _ freeSlots remOps as h2
      exact .step1 h2
  | str _ _ addr =>
      cases addr with
      | Offset base _ | UnscaledOffset base _ | PreIndex base _ | PostIndex base _ =>
          cases base with | sp => exact hNoReloc | _ => exact hFast
      | _ => exact hFast
  | ldr _ _ _ _ addr =>
      cases addr with
      | Offset base _ | UnscaledOffset base _ | PostIndex base _ =>
          cases base with | sp => exact hNoReloc | _ => exact hFast
      | _ => exact hFast
  | stxr _ _ _ _ _ => exact hNoReloc
  | moveWide rw op rd _ _ =>
      cases rw with
      | W32 =>
          cases op with
          | MOVK => exact hNoReloc
          | MOVZ | MOVN => exact hFast
      | W64 =>
          cases op with
          | MOVK => exact hNoReloc
          | MOVN => exact hFast
          | MOVZ =>
              cases rd with
              | gpr r =>
                  unfold checkArm64AtomNonRelocStepFast; simp only
                  cases (r == 27#5) with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hFast
                  | true =>
                      simp only [↓reduceIte]
                      step_opt checkArm64AtomGoMultiInsnFast_equiv hEq atom cc curOff n remRest _ freeSlots as h1
                      · exact .goMulti h1
                      · exact hFast
              | _ => exact hFast
  | _ =>
      dsimp only [checkArm64AtomNonRelocStepFast]
      exact ite_rel (fun _ => .fail) (fun _ => hFast)

private theorem OptLocEquiv.map_payload_st {α : Type} {o1 o2 : Option (LocMap Arm64Loc)}
    (ho : OptLocEquiv o1 o2) {s1 s2 : Arm64StepState} (hs : StepStateEquiv s1 s2) (a : α) :
    OptPayloadStEquiv (o1.map fun lm' => (a, { s1 with locMap := lm' }))
                      (o2.map fun lm' => (a, { s2 with locMap := lm' })) := by
  cases ho with
  | none => exact .none
  | some hlm => exact .some ⟨hlm, hs.spEq, hs.savedEq, hs.retEq, hs.spillsEq⟩

private theorem opt_map_state_left {α : Type} (o : Option α) {s1 s2 : Arm64StepState}
    (hs : StepStateEquiv s1 s2) :
    OptStateEquiv (o.map fun a => (s1, a)) (o.map fun a => (s2, a)) := by
  cases o with
  | none => exact .none
  | some _ => exact .some hs

private theorem standaloneRelocOpsRem?_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (atom : CodeAtom) (cc : CallConv Arm64Loc) (off : Nat) (r : RelocSite)
    (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32) (sym : SymId) (symAddend : Int) :
    OptPayloadStEquiv (standaloneRelocOpsRem? atom cc off r prevW? w0 w1 sym symAddend s1)
                      (standaloneRelocOpsRem? atom cc off r prevW? w0 w1 sym symAddend s2) := by
  have hLoc := h.locEq
  unfold standaloneRelocOpsRem?
  refine ite_rel (fun _ => ite_payloadSt fun _ => ?_) (fun _ => ?_)
  · split_same
    refine ite_payloadSt fun _ => ?_
    split_same
    rw [arm64Lookup_equiv hLoc]
    split_same
    step_opt checkGprWriteUpdate_equiv h (hLoc.shift 4) cc _ 3 as hlm'
    close_st h, hlm'
  · cases r.kind with
    | adrpHi21 =>
        refine ite_payloadSt fun _ => ?_
        step_opt checkGprWriteUpdate_equiv h (hLoc.shift 3) cc _ 0 as hlm'
        close_st h, hlm'
    | addLo12 =>
        refine ite_payloadSt fun _ => ?_
        split_same
        rw [arm64Lookup_equiv hLoc]
        split_same
        step_opt checkGprWriteUpdate_equiv h (hLoc.shift 4) cc _ 0 as hlm'
        close_st h, hlm'
    | ldst64Lo12 =>
        split_same
        rw [arm64Lookup_equiv hLoc]
        split_same
        refine ite_rel (fun _ => ?_) (fun _ => ite_rel (fun _ => ?_) (fun _ => ite_rel (fun _ => ?_)
          (fun _ => ite_payloadSt fun _ => ?_)))
        · step_opt checkGprWriteUpdate_equiv h (hLoc.shift 5) cc _ 0 as hlm'
          close_st h, hlm'
        · rw [lookupRegOps_equiv (hLoc.shift 4)]
          split_same
          close_st h, hLoc.shift _
        · step_opt checkVRegWriteUpdate_equiv h (hLoc.shift 6) cc _ 0 as hlm'
          close_st h, hlm'
        · rw [(hLoc.shift 4).lookup _]
          split_same
          close_st h, hLoc.shift 5
    | ldst128Lo12 =>
        split_same
        rw [arm64Lookup_equiv hLoc]
        split_same
        refine ite_rel (fun _ => ?_) (fun _ => ite_payloadSt fun _ => ?_)
        · step_opt checkVRegWriteUpdate_equiv h (hLoc.shift 5) cc _ 0 as hlm'
          close_st h, hlm'
        · rw [(hLoc.shift 4).lookup _]
          split_same
          close_st h, hLoc.shift 4
    | ldst32Lo12 =>
        split_same
        rw [arm64Lookup_equiv hLoc]
        split_same
        refine ite_rel (fun _ => ?_) (fun _ => ite_payloadSt fun _ => ?_)
        · step_opt checkGprWriteUpdate_equiv h (hLoc.shift 6) cc _ 0 as hlm'
          close_st h, hlm'
        · rw [lookupRegOps_equiv (hLoc.shift 4)]
          split_same
          close_st h, hLoc.shift _
    | _ => exact .none

private theorem checkArm64AtomStandaloneRelocRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomStandaloneRelocRem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomStandaloneRelocRem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomStandaloneRelocRem
  split
  · split_same
    step_opt standaloneRelocOpsRem?_equiv h atom cc off r prevW? w0 w1 _ _ as h1
    split_same
    exact .some h1
  · exact .none

private theorem checkArm64AtomSingleAdrpRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomSingleAdrpRem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomSingleAdrpRem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomSingleAdrpRem
  split_same
  refine ite_state fun _ => ite_state fun _ => ?_
  split_same
  simp only [canClobberLoc_equiv h]
  exact ite_state fun _ => by close_st h, (h.locEq.shift 3).set _ 0

private theorem checkArm64AtomSingleAddLo12Rem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomSingleAddLo12Rem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomSingleAddLo12Rem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomSingleAddLo12Rem
  split_same
  refine ite_state fun _ => ?_
  split_same
  rw [arm64Lookup_equiv h.locEq]
  split_same
  simp only [canClobberLoc_equiv h]
  exact ite_state fun _ => by close_st h, (h.locEq.shift 4).set _ 0

private theorem checkArm64AtomLdstLo12Rem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomLdstLo12Rem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomLdstLo12Rem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomLdstLo12Rem
  split_same
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  split
  · split_same
    rw [arm64Lookup_equiv h.locEq]
    split_same
    split_same
    refine ite_state fun _ => ?_
    split_same
    step_opt checkGprWriteUpdate_equiv h (h.locEq.shift _) cc _ 0 as hlm'
    close_st h, hlm'
  · split_same
    rw [arm64Lookup_equiv h.locEq]
    split_same
    split_same
    refine ite_state fun _ => ?_
    split
    · split_same; close_st h, h.locEq.shift 5
    · split_same
      rw [arm64Lookup_equiv h.locEq]
      split_same
      split
      · split_same; close_st h, h.locEq.shift 4
      · split_same; close_st h, h.locEq.shift 5
      · split_same; close_st h, h.locEq.shift 5
      · split_same; close_st h, h.locEq.shift 5
    · exact .none
  · exact .none

private theorem ldstLo12TailCheck_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (cc : CallConv Arm64Loc) (tmpl : Instr) :
    OptPayloadStEquiv (ldstLo12TailCheck cc s1 tmpl) (ldstLo12TailCheck cc s2 tmpl) := by
  cases tmpl with
  | ldr w sz signed rt _ =>
      unfold ldstLo12TailCheck; simp only
      exact (checkGprWriteUpdate_equiv h (h.locEq.shift _) cc rt 0).map_payload_st h _
  | str sz rt _ =>
      unfold ldstLo12TailCheck; simp only [lookupRegOps_equiv (h.locEq.shift 4) rt]
      split_same
      close_st h, h.locEq.shift _
  | ldrSimd sz vt _ =>
      unfold ldstLo12TailCheck; simp only
      cases v128FromRawId? sz <;>
        exact (checkVRegWriteUpdate_equiv h (h.locEq.shift _) cc vt 0).map_payload_st h _
  | strSimd sz vt _ =>
      unfold ldstLo12TailCheck; simp only
      rw [(h.locEq.shift 4).lookup (Arm64Loc.ofVReg vt)]
      split_same
      cases v128ToRawId? sz <;> close_st h, h.locEq.shift _
  | _ => exact .none

private theorem checkArm64AtomLdstLo12ExtRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomLdstLo12ExtRem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomLdstLo12ExtRem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomLdstLo12ExtRem
  split
  · refine ite_state fun _ => ite_state fun _ => ?_
    split_same; split_same
    rw [arm64Lookup_equiv h.locEq]
    split_same
    step_opt ldstLo12TailCheck_equiv h cc _ as h1
    exact opt_map_state_left _ h1
  · exact .none

private theorem checkArm64AtomAdrpGotRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomAdrpGotRem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomAdrpGotRem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomAdrpGotRem
  split
  · refine ite_state fun _ => ?_
    split_same; split_same
    simp only [canClobberLoc_equiv h]
    exact ite_state fun _ => by close_st h, (h.locEq.shift 1).set _ 0
  · exact .none

private theorem checkArm64AtomGotLdrRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (prevW? : Option (BitVec 32))
    (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomGotLdrRem atom cc hints off r prevW? w0 w1 s1 remOps)
                  (checkArm64AtomGotLdrRem atom cc hints off r prevW? w0 w1 s2 remOps) := by
  unfold checkArm64AtomGotLdrRem
  split
  · refine ite_state fun _ => ?_
    split_same
    rw [arm64Lookup_equiv h.locEq]
    split_same
    simp only [canClobberLoc_equiv h]
    refine ite_state fun _ => ?_
    split_same
    close_st h, (h.locEq.shift 3).set _ 0
  · exact .none

private theorem checkArm64AtomAdrpAddRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r1 : RelocSite) (remBytes : List (BitVec 8))
    (w0 w1 : BitVec 32) (op : Op) :
    OptStEquiv (checkArm64AtomAdrpAddRem atom cc hints off r1 remBytes w0 w1 s1 op)
               (checkArm64AtomAdrpAddRem atom cc hints off r1 remBytes w0 w1 s2 op) := by
  unfold checkArm64AtomAdrpAddRem
  refine ite_rel (fun _ => .none) (fun _ => ?_)
  split_same
  refine ite_st fun _ => ?_
  step_opt checkArm64AdrpAddPairReloc_equiv h cc _ _ [op] as h1
  exact ite_st fun _ => .some h1

private theorem checkArm64AtomGotPairRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (w0 w1 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomGotPairRem atom cc hints off w0 w1 s1 remOps)
                  (checkArm64AtomGotPairRem atom cc hints off w0 w1 s2 remOps) := by
  unfold checkArm64AtomGotPairRem
  split
  · split_same; split_same; split_same
    simp only [canClobberLoc_equiv h]
    exact ite_state fun _ => by close_st h, (h.locEq.shift 2).set _ 0
  · exact .none

private theorem checkArm64AtomCall26D64Rem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32) (op : Op) :
    OptStEquiv (checkArm64AtomCall26D64Rem ccTable cc hints off r w0 s1 op)
               (checkArm64AtomCall26D64Rem ccTable cc hints off r w0 s2 op) := by
  unfold checkArm64AtomCall26D64Rem
  split
  · split_same; split_same
    simp only [h.spEq, checkLocsVars_equiv h.locEq, h.retEq, h.savedEq]
    exact ite_st fun _ => by close_st h, arm64AtomCallNextLocMapFor_equiv h.locEq _ _
  · exact .none

private theorem checkArm64AtomCall26OpsRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32) (remOps : List Op) :
    OptStateEquiv (checkArm64AtomCall26OpsRem ccTable cc hints off r w0 s1 remOps)
                  (checkArm64AtomCall26OpsRem ccTable cc hints off r w0 s2 remOps) := by
  unfold checkArm64AtomCall26OpsRem
  split
  · step_opt checkArm64AtomCall26D64Rem_equiv h ccTable cc hints off r w0 _ as hMid
    split_same; split_same
    step_opt checkPreserveLow64Ops_equiv h.locEq _ _ hMid.locEq _ as hlm'
    close_st hMid, hlm'
  · exact .none

private theorem checkArm64AtomTailJump26AllocRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (initFreeSlots : List Int) (off : Nat) (r : RelocSite)
    (w0 : BitVec 32) (freeSlots : List Int) (remOps : List Op) (term : Term) :
    checkArm64AtomTailJump26AllocRem ccTable cc hints initFreeSlots off r w0 s1 freeSlots remOps term =
    checkArm64AtomTailJump26AllocRem ccTable cc hints initFreeSlots off r w0 s2 freeSlots remOps term := by
  unfold checkArm64AtomTailJump26AllocRem
  refine ite_rel (fun _ => rfl) (fun _ => ?_)
  split
  · simp only [h.savedEq, checkArm64TailCallTerm_equiv h]
  · rfl

private theorem checkArm64AtomTailJump26Rem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (initFreeSlots : List Int) (off : Nat) (r : RelocSite)
    (w0 : BitVec 32) (freeSlots : List Int) (remOps : List Op) (term : Term) :
    checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots off r w0 s1 freeSlots remOps term =
    checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots off r w0 s2 freeSlots remOps term := by
  unfold checkArm64AtomTailJump26Rem
  rw [checkArm64AtomTailJump26AllocRem_equiv h]
  refine ite_rel (fun _ => rfl) (fun _ => ite_rel (fun _ => rfl) (fun _ => ?_))
  split
  · simp only [h.savedEq, checkArm64TailCallTerm_equiv h]
  · rfl

private theorem checkJumpTableArms_equiv {m1 m2 : LocMap Arm64Loc} {s1 s2 : Arm64StepState}
    (hm : LocMapEquiv m1 m2) (h : StepStateEquiv s1 s2)
    (mcfg0 : MachCFG Instr) (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (anchorOff : BitVec 64) (shiftAmt : Nat) (entrySigned : Bool) :
    ∀ (es : List (BitVec 16)) (bs : List BlockId) (arms : List (BlockId × List VarId)),
      checkJumpTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState m1 s1 anchorOff shiftAmt entrySigned es bs arms =
      checkJumpTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState m2 s2 anchorOff shiftAmt entrySigned es bs arms
  | [], [], [] => rfl
  | e :: es, b :: bs, (tgt, argVars) :: armsRest => by
      simp only [checkJumpTableArms,
        checkBranchTarget_equiv hm h mcfg0 entryLocs blkSpOff blkSaved blkRetState,
        checkJumpTableArms_equiv hm h mcfg0 entryLocs blkSpOff blkSaved blkRetState anchorOff shiftAmt entrySigned es bs armsRest]
  | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl

private theorem checkArm64AtomJumpTableTail_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (cc : CallConv Arm64Loc) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (scrut : VarId) (arms : List (BlockId × List VarId))
    (d : Arm64JumpTableDesc) (xTbl : Reg) (w2 w3 w4 w5 : BitVec 32) :
    checkArm64AtomJumpTableTail cc mcfg0 entryLocs blkSpOff blkSaved blkRetState off s1 scrut arms d xTbl w2 w3 w4 w5 =
    checkArm64AtomJumpTableTail cc mcfg0 entryLocs blkSpOff blkSaved blkRetState off s2 scrut arms d xTbl w2 w3 w4 w5 := by
  unfold checkArm64AtomJumpTableTail
  split
  · split_same; split_same; split_same
    simp only [arm64Lookup_equiv h.locEq, canClobberLoc_equiv h]
    congr 1
    exact checkJumpTableArms_equiv
      (h.locEq.filter fun l => !([_, _, _, _].any fun cl => arm64LocEq l cl))
      h mcfg0 entryLocs blkSpOff blkSaved blkRetState _ _ _ d.entries d.arms arms
  · rfl

private theorem checkArm64AtomJumpTableRem_equiv {s1 s2 : Arm64StepState}
    (h : StepStateEquiv s1 s2) (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (remBytes : List (BitVec 8)) (w0 w1 : BitVec 32) (term : Term) :
    checkArm64AtomJumpTableRem atom cc hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off remBytes w0 w1 s1 term =
    checkArm64AtomJumpTableRem atom cc hints mcfg0 entryLocs blkSpOff blkSaved blkRetState off remBytes w0 w1 s2 term := by
  unfold checkArm64AtomJumpTableRem
  split
  · split_same; split_same; split_same
    refine ite_rel (fun _ => rfl) (fun _ => ite_rel (fun _ => rfl) (fun _ => ?_))
    exact checkArm64AtomJumpTableTail_equiv h cc mcfg0 entryLocs blkSpOff blkSaved blkRetState off _ _ _ _ _ _ _ _
  · rfl

private theorem checkArm64AtomTlsDesc_equiv {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (atom : CodeAtom) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (op : Op) :
    OptStEquiv (checkArm64AtomTlsDesc atom cc hints off s1 op)
               (checkArm64AtomTlsDesc atom cc hints off s2 op) := by
  unfold checkArm64AtomTlsDesc
  split
  · split_same; split_same
    simp only [canClobberLoc_equiv h]
    exact ite_st fun _ => by close_st h, (h.locEq.shift 1).set .x0 0
  · exact .none

/-! ## 9. `checkArm64AtomBlockInsnsFastLoop` Congruence -/

theorem checkArm64AtomBlockInsnsFastLoop_equiv
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) (term : Term)
    (count curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
    (st1 st2 : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (hEq : StepStateEquiv st1 st2) :
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
      count curOff prevW? remBytes st1 freeSlots d64Spills remOps =
    checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
      count curOff prevW? remBytes st2 freeSlots d64Spills remOps := by
  induction count using Nat.strongRecOn generalizing
      curOff prevW? remBytes st1 st2 freeSlots d64Spills remOps with
  | _ count ih =>
    cases count with
    | zero =>
        unfold checkArm64AtomBlockInsnsFastLoop
        simp only [checkArm64Fallthrough_equiv hEq]
    | succ n =>
        unfold checkArm64AtomBlockInsnsFastLoop
        dsimp only
        cases relocSiteAt atom.relocs curOff with
        | some r =>
            dsimp +zetaHave only
            refine ite_rel (fun _ => by simp only [checkArm64AtomTailJump26Rem_equiv hEq]) (fun _ => ?_)
            refine ite_rel (fun _ => ?_) (fun _ => ?_)
            · rw [checkArm64AtomJumpTableRem_equiv hEq]
              refine ite_rel (fun _ => rfl) (fun _ => ?_)
              step_opt checkArm64AtomSingleAdrpRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h1
              · exact ih n (by omega) _ _ _ _ _ _ _ _ h1
              · cases n with
                | zero => rfl
                | succ n' =>
                    cases remOps with
                    | nil => rfl
                    | cons op opsRest =>
                        step_opt checkArm64AtomAdrpAddRem_equiv hEq atom cc hints curOff r remBytes _ _ op as h2
                        exact ih n' (by omega) _ _ _ _ _ _ _ _ h2
            refine ite_rel (fun _ => ?_) (fun _ => ?_)
            · step_opt checkArm64AtomSingleAddLo12Rem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h1
              · exact ih n (by omega) _ _ _ _ _ _ _ _ h1
              · step_opt checkArm64AtomStandaloneRelocRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h2
                exact ih n (by omega) _ _ _ _ _ _ _ _ h2
            refine ite_rel (fun _ => ?_) (fun _ => ?_)
            · step_opt checkArm64AtomLdstLo12Rem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h1
              · exact ih n (by omega) _ _ _ _ _ _ _ _ h1
              · step_opt checkArm64AtomLdstLo12ExtRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h2
                · exact ih n (by omega) _ _ _ _ _ _ _ _ h2
                · step_opt checkArm64AtomStandaloneRelocRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h3
                  exact ih n (by omega) _ _ _ _ _ _ _ _ h3
            refine ite_rel (fun _ => ?_) (fun _ => ?_)
            · step_opt checkArm64AtomAdrpGotRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h1
              · exact ih n (by omega) _ _ _ _ _ _ _ _ h1
              · step_opt checkArm64AtomSingleAdrpRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h2
                · exact ih n (by omega) _ _ _ _ _ _ _ _ h2
                · cases n with
                  | zero => rfl
                  | succ n' =>
                      step_opt checkArm64AtomGotPairRem_equiv hEq atom cc hints curOff _ _ remOps as h3
                      exact ih n' (by omega) _ _ _ _ _ _ _ _ h3
            refine ite_rel (fun _ => ?_) (fun _ => ?_)
            · step_opt checkArm64AtomGotLdrRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h1
              · exact ih n (by omega) _ _ _ _ _ _ _ _ h1
              · step_opt checkArm64AtomLdstLo12ExtRem_equiv hEq atom cc hints curOff r prevW? _ _ remOps as h2
                exact ih n (by omega) _ _ _ _ _ _ _ _ h2
            refine ite_rel (fun _ => ?_) (fun _ => ?_)
            · cases n with
              | zero => rfl
              | succ n1 =>
                  cases n1 with
                  | zero => rfl
                  | succ n2 =>
                      cases n2 with
                      | zero => rfl
                      | succ n' =>
                          cases remOps with
                          | nil => rfl
                          | cons op opsRest =>
                              step_opt checkArm64AtomTlsDesc_equiv hEq atom cc hints curOff op as h1
                              exact ih n' (by omega) _ _ _ _ _ _ _ _ h1
            · step_opt checkArm64AtomCall26OpsRem_equiv hEq ccTable cc hints curOff r _ remOps as h1
              exact ih n (by omega) _ _ _ _ _ _ _ _ h1
        | none =>
            rcases remBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, remRest⟩⟩⟩⟩ <;> try rfl
            dsimp +zetaHave only
            cases _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
            | none => rfl
            | some insn =>
                cases n with
                | zero =>
                    simp only [checkArm64AtomTailBrFast_equiv hEq, checkArm64AtomSwitchFast_equiv hEq,
                      checkArm64Term_equiv hEq]
                    refine ite_rel (fun _ => rfl) (fun _ => ite_rel (fun _ => rfl)
                      (fun _ => ite_rel (fun _ => rfl) (fun _ => ite_rel (fun _ => rfl) (fun _ => ?_))))
                    generalize hR1 : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff
                        anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                        st1 freeSlots d64Spills remOps = r1
                    generalize hR2 : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff
                        anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                        st2 freeSlots d64Spills remOps = r2
                    have hR : NonRelocStepResEquiv r1 r2 := by
                      rw [← hR1, ← hR2]
                      exact checkArm64AtomNonRelocStepFast_equiv hEq atom ccTable cc hints localBaseOff
                        anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                        freeSlots d64Spills remOps
                    cases hR with
                    | step1 h1 => exact ih 0 (by omega) _ _ _ _ _ _ _ _ h1
                    | probe5 _ => rfl
                    | goMulti _ => rfl
                    | fail => rfl
                | succ m =>
                    simp only
                    generalize hR1 : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff
                        anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                        st1 freeSlots d64Spills remOps = r1
                    generalize hR2 : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff
                        anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                        st2 freeSlots d64Spills remOps = r2
                    have hR : NonRelocStepResEquiv r1 r2 := by
                      rw [← hR1, ← hR2]
                      exact checkArm64AtomNonRelocStepFast_equiv hEq atom ccTable cc hints localBaseOff
                        anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                        freeSlots d64Spills remOps
                    cases hR with
                    | step1 h1 => exact ih (m + 1) (by omega) _ _ _ _ _ _ _ _ h1
                    | probe5 h1 =>
                        rcases m with _ | (_ | (_ | n')) <;> try rfl
                        exact ih n' (by omega) _ _ _ _ _ _ _ _ h1
                    | goMulti h1 =>
                        simp only
                        split <;> first
                          | exact ih _ (by omega) _ _ _ _ _ _ _ _ h1
                          | rfl
                    | fail => rfl

end -- public section

end ProofLib.Arm64.V4
