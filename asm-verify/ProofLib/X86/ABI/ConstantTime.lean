/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.Core.V4.Shallow.CtCallSite

/-!
# x86-64 Subroutine Constant-Time Contracts (`ProofLib.X86.ABI.ConstantTime`)

- **Layer / Role**: Untrusted x86-64 constant-time ABI layer (`ProofLib.X86:Proof`, zero `Iris`
  and zero `Arm64` imports).
- **Purpose**: Connects `LeakModel.traced` `FnSpec` contracts with public-only CT trace witnesses
  over the 9-constructor `AsmCore.Effect X86.X86DivW` trace vocabulary (including `Effect.branch`):
  1. Algebraic trace lemmas for `AsmCore.Effect` (`ctEffect_branch`, `memAccessBytes_branch`,
     `syscallTrace_branch`, `memAccessBytes_append`, `memAccessBytes_flatMap`,
     `noVarTime_of_ctTrace?_some`);
  2. Canonical `CtFnSpec Pub Sec` and `CtFnSpecAt` pairing a `.traced` `FnSpec` with a
     public-only `CtCallSummary Pub Sec X86.X86DivW` and `X86.memAccessBytes` bound;
  3. Compositional trace combinators (`CtTrace.empty`, `CtTrace.seq`, `CtTrace.cond`,
     `CtTrace.loop`) and noninterference / zero-`.varTime` / memory-bound lemmas
     (`CtFnSpec.noninterference`, `CtFnSpec.no_varTime`, `CtFnSpec.memAccessBytes_le`).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.ABI

open ProofLib.V4 ProofLib.V4.Shallow

/-! ## 1. 9-Constructor `AsmCore.Effect X86.X86DivW` Trace Lemmas (Incl. `Effect.branch`) -/

@[simp] theorem ctEffect_branch (taken : Bool) :
    AsmCore.ctEffect? (X86.Effect.branch taken) = some (X86.Effect.branch taken) := rfl

@[simp] theorem ctEffect_varTime :
    AsmCore.ctEffect? (X86.Effect.varTime) = none := rfl

@[simp] theorem memAccessBytes_branch (taken : Bool) :
    X86.memAccessBytes [X86.Effect.branch taken] = 0 := rfl

@[simp] theorem syscallTrace_branch (taken : Bool) :
    X86.syscallTrace [X86.Effect.branch taken] = [] := rfl

private theorem foldl_add_shift {α : Type} (f : Nat → α → Nat) (hf : ∀ a e, f a e = a + f 0 e)
    (xs : List α) (acc : Nat) : xs.foldl f acc = acc + xs.foldl f 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons e rest ih =>
      rw [List.foldl_cons, List.foldl_cons, hf acc e, ih (acc + f 0 e), ih (f 0 e)]; omega

theorem memAccessBytes_append (tr₁ tr₂ : List X86.Effect) :
    X86.memAccessBytes (tr₁ ++ tr₂) = X86.memAccessBytes tr₁ + X86.memAccessBytes tr₂ := by
  unfold X86.memAccessBytes; rw [List.foldl_append]
  exact foldl_add_shift _ (fun a e => by cases e <;> simp) tr₂ _

theorem memAccessBytes_flatMap {α : Type} (xs : List α) (f : α → List X86.Effect) :
    X86.memAccessBytes (xs.flatMap f) = (xs.map (fun x => X86.memAccessBytes (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, memAccessBytes_append, ih]

private theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Any trace accepted by `AsmCore.ctTrace?` contains zero `.varTime` effects. -/
theorem noVarTime_of_ctTrace?_some {tr t : List X86.Effect}
    (h : AsmCore.ctTrace? tr = some t) : X86.Effect.varTime ∉ tr := by
  induction tr generalizing t with
  | nil => simp
  | cons e rest ih =>
      rw [ctTrace?_cons] at h
      cases he : AsmCore.ctEffect? e with
      | none => simp [he] at h
      | some e' =>
          cases hr : AsmCore.ctTrace? rest with
          | none => simp [he, hr] at h
          | some t' =>
              intro hmem
              cases hmem with
              | head => simp [AsmCore.ctEffect?] at he
              | tail _ htail => exact ih hr htail

/-! ## 2. Compositional Public-Only CT Trace Witness (`CtTrace`) -/

/-- Compositional constant-time trace witness over `CtCallSummary Pub Sec X86.X86DivW` with
    public-only trace equality and an `X86.memAccessBytes` upper bound. -/
structure CtTrace (Pub Sec : Type) where
  summary       : CtCallSummary Pub Sec X86.X86DivW
  tr            : Pub → Sec → List X86.Effect
  tr_eq_ctDelta : ∀ pub sec, tr pub sec = summary.ctDelta pub
  memBound      : Pub → Nat
  memBound_ok   : ∀ pub, X86.memAccessBytes (summary.ctDelta pub) ≤ memBound pub

namespace CtTrace

theorem no_varTime {Pub Sec : Type} (w : CtTrace Pub Sec) (pub : Pub) (sec : Sec) :
    X86.Effect.varTime ∉ w.tr pub sec := by
  obtain ⟨_, ht⟩ := w.summary.ctDelta_clean pub
  rw [w.tr_eq_ctDelta pub sec]
  exact noVarTime_of_ctTrace?_some ht

theorem public_only {Pub Sec : Type} (w : CtTrace Pub Sec) (pub : Pub) (sec₁ sec₂ : Sec) :
    w.tr pub sec₁ = w.tr pub sec₂ :=
  (w.tr_eq_ctDelta pub sec₁).trans (w.tr_eq_ctDelta pub sec₂).symm

theorem noninterference {Pub Sec : Type} (w : CtTrace Pub Sec)
    (pub : Pub) (sec₁ sec₂ : Sec) :
    AsmCore.ctTraceEquiv (w.tr pub sec₁) (w.tr pub sec₂) := by
  rw [w.tr_eq_ctDelta pub sec₁, w.tr_eq_ctDelta pub sec₂]
  exact ctTraceEquiv_refl_of_clean (w.summary.ctDelta_clean pub)

theorem memAccessBytes_le {Pub Sec : Type} (w : CtTrace Pub Sec) (pub : Pub) (sec : Sec) :
    X86.memAccessBytes (w.tr pub sec) ≤ w.memBound pub := by
  rw [w.tr_eq_ctDelta pub sec]
  exact w.memBound_ok pub

/-- Lift any `CtCallSummary Pub Sec X86.X86DivW` directly into a `CtTrace`. -/
@[expose] def ofSummary {Pub Sec : Type} (S : CtCallSummary Pub Sec X86.X86DivW) :
    CtTrace Pub Sec where
  summary := S
  tr := fun pub _ => S.ctDelta pub
  tr_eq_ctDelta := fun _ _ => rfl
  memBound := fun pub => X86.memAccessBytes (S.ctDelta pub)
  memBound_ok := fun _ => Nat.le_refl _

/-- Empty trace witness (zero effects, zero memory access bytes). -/
@[expose] def empty {Pub Sec : Type} : CtTrace Pub Sec where
  summary := CtCallSummary.empty X86.X86DivW
  tr := fun _ _ => []
  tr_eq_ctDelta := fun _ _ => rfl
  memBound := fun _ => 0
  memBound_ok := fun _ => Nat.le_refl 0

/-- Sequential composition of two CT trace witnesses. -/
@[expose] def seq {Pub Sec : Type} (w₁ w₂ : CtTrace Pub Sec) : CtTrace Pub Sec where
  summary := w₁.summary.seq w₂.summary
  tr := fun pub sec => w₁.tr pub sec ++ w₂.tr pub sec
  tr_eq_ctDelta := fun pub sec => by
    rw [w₁.tr_eq_ctDelta pub sec, w₂.tr_eq_ctDelta pub sec]; rfl
  memBound := fun pub => w₁.memBound pub + w₂.memBound pub
  memBound_ok := fun pub => by
    rw [CtCallSummary.seq_ctDelta, memAccessBytes_append]
    exact Nat.add_le_add (w₁.memBound_ok pub) (w₂.memBound_ok pub)

/-- Public-condition branch over two CT trace witnesses. -/
@[expose] def cond {Pub Sec : Type} (c : Pub → Bool)
    (w₁ w₂ : CtTrace Pub Sec) : CtTrace Pub Sec where
  summary := CtCallSummary.cond c w₁.summary w₂.summary
  tr := fun pub sec => if c pub then w₁.tr pub sec else w₂.tr pub sec
  tr_eq_ctDelta := fun pub sec => by
    by_cases hc : c pub = true
    · simp only [CtCallSummary.cond, hc, ↓reduceIte]; exact w₁.tr_eq_ctDelta pub sec
    · simp only [CtCallSummary.cond, hc, Bool.false_eq_true, ↓reduceIte]; exact w₂.tr_eq_ctDelta pub sec
  memBound := fun pub => if c pub then w₁.memBound pub else w₂.memBound pub
  memBound_ok := fun pub => by
    by_cases hc : c pub = true
    · simp only [CtCallSummary.cond, hc, ↓reduceIte]; exact w₁.memBound_ok pub
    · simp only [CtCallSummary.cond, hc, Bool.false_eq_true, ↓reduceIte]; exact w₂.memBound_ok pub

/-- Public-iteration-count loop over indexed CT trace witnesses. -/
@[expose] def loop {Pub Sec : Type} (iters : Pub → Nat)
    (step : Nat → CtTrace Pub Sec) : CtTrace Pub Sec where
  summary := CtCallSummary.loop iters (fun i => (step i).summary)
  tr := fun pub sec => (List.range (iters pub)).flatMap (fun i => (step i).tr pub sec)
  tr_eq_ctDelta := fun pub sec => by
    simp only [CtCallSummary.loop]; congr 1; funext i; exact (step i).tr_eq_ctDelta pub sec
  memBound := fun pub => ((List.range (iters pub)).map (fun i => (step i).memBound pub)).sum
  memBound_ok := fun pub => by
    simp only [CtCallSummary.loop]; rw [memAccessBytes_flatMap]
    exact list_sum_map_le _ _ _ (fun i _ => (step i).memBound_ok pub)

end CtTrace

/-! ## 3. Canonical Constant-Time Subroutine Contract (`CtFnSpec`, `CtFnSpecAt`) -/

/-- Canonical x86-64 constant-time subroutine contract pairing a `LeakModel.traced` `FnSpec`
    family with a public-only `CtTrace Pub Sec` witness. -/
structure CtFnSpec (Pub Sec : Type) where
  fnSpec        : Pub → Sec → FnSpec
  fnSpec_traced : ∀ pub sec, (fnSpec pub sec).lm = .traced
  trace         : CtTrace Pub Sec

/-- Address-indexed soundness of a `CtFnSpec` at `entryAddr`: every `(pub, sec)` instantiation
    satisfies `FnSpecAt` under `LeakModel.traced`. -/
@[expose] def CtFnSpecAt {Pub Sec : Type} (runCfg : X86.RunCfg) (entryAddr : BitVec 64)
    (ctx : X86.SepProp) (ct : CtFnSpec Pub Sec) : Prop :=
  ∀ pub sec, FnSpecAt runCfg entryAddr ctx (ct.fnSpec pub sec)

namespace CtFnSpec

theorem noninterference {Pub Sec : Type} (ct : CtFnSpec Pub Sec)
    (pub : Pub) (sec₁ sec₂ : Sec) :
    AsmCore.ctTraceEquiv (ct.trace.tr pub sec₁) (ct.trace.tr pub sec₂) :=
  ct.trace.noninterference pub sec₁ sec₂

theorem no_varTime {Pub Sec : Type} (ct : CtFnSpec Pub Sec) (pub : Pub) (sec : Sec) :
    X86.Effect.varTime ∉ ct.trace.tr pub sec :=
  ct.trace.no_varTime pub sec

theorem memAccessBytes_le {Pub Sec : Type} (ct : CtFnSpec Pub Sec) (pub : Pub) (sec : Sec) :
    X86.memAccessBytes (ct.trace.tr pub sec) ≤ ct.trace.memBound pub :=
  ct.trace.memAccessBytes_le pub sec

/-- Construct a `CtFnSpec` from a `.traced` `FnSpec` family and a `CtCallSummary`. -/
@[expose] def ofTracedSummary {Pub Sec : Type}
    (fnSpec : Pub → Sec → FnSpec)
    (hTraced : ∀ pub sec, (fnSpec pub sec).lm = .traced)
    (S : CtCallSummary Pub Sec X86.X86DivW) : CtFnSpec Pub Sec where
  fnSpec := fnSpec
  fnSpec_traced := hTraced
  trace := CtTrace.ofSummary S

end CtFnSpec

end ProofLib.X86.ABI

end
