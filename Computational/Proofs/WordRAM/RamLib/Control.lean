/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.RamLib.Instr  -- proof-setup: allow-public-import

/-!
# RamLib.Control: if-then-else and counted loops

**Not trusted.** Structured control flow built from `branch` and `jump`, as `BlockSpec`s:

* `jumpAfter`: a block followed by `jump e` (a block that exits at `e`);
* `ite_spec`: the layout
  ```
  o            : branch cnd (o + le + 2)     -- to the then-arm
  o+1 .. o+le  : else-arm (le instructions)
  o+1+le       : jump (o + (le + 2 + lt))    -- skip the then-arm
  o+le+2 ..    : then-arm (lt instructions)
  ```
  with time `1 + max tT (tE + 1)`;
* `loop_spec` (and `loop_spec_exit`, with an early exit from the body to a fixed pc): the layout
  ```
  o            : branch cnd (o + lb + 2)     -- exit when cnd holds
  o+1 .. o+lb  : body (lb instructions)
  o+1+lb       : jump o
  ```
  running the body exactly `K` times, time `K * (tB + 2) + 1`. The loop is driven by an
  invariant `Inv k` indexed by the number of remaining iterations.

`goto` only changes `pc` and `time`, so the side conditions about `goto` are about data only.
-/

public section

namespace Computational.Proofs.WordRAM.RamLib.Control

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMData RAMInstr RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time condHolds spec_jump
  spec_branch)

set_option autoImplicit false

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- **Block then `jump e`.** A straight-line block at `o` of length `l`, followed by `jump e` at
`o + l` (with `e` outside `[o, o + l + 1)`), runs in region `[o, o + l + 1)` and exits at `e`. -/
theorem jumpAfter {o l e t : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : BlockSpec w M p o l Pre Post t f) (hj : p[o + l]? = some (.jump e))
    (he : ¬ InR o (o + l + 1) e) :
    CodeSpec w M p o (o + l + 1) (fun c => c.pc = o ∧ Pre c)
      (fun c c'' => c''.pc = e ∧ ∃ c', Post c c' ∧ c'' = goto c' e) (t + 1)
      (fun c => obind (f c) (fun c' => pure (some (goto c' e)))) := by
  have hJ := (spec_jump (spec := spec) (w := w) (M := M) e hj (by simp only [InR] at he; omega)).widen
    (lo := o) (hi := o + l + 1) ⟨by omega, le_rfl⟩ (fun c c' _ h => by rw [h]; exact he)
  refine (CodeSpec.seq' ⟨le_rfl, by omega⟩ h hJ (fun c c' _ h => h.1)).mono (fun _ h => h) ?_ le_rfl
  rintro c c'' _ ⟨c', ⟨_, hp⟩, rfl⟩
  exact ⟨rfl, c', hp, rfl⟩

/-- **If-then-else** (layout in the module docstring). `PreT`/`PreE` hold at the arm entries,
after the `branch`. The model branches on the condition at entry. -/
theorem ite_spec {o le lt tT tE : Nat} (cnd : RAMCond r) {Pre PreT PreE : RAMCfg r → Prop}
    {PostT PostE : RAMCfg r → RAMCfg r → Prop}
    {fT fE : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockSpec w M p (o + le + 2) lt PreT PostT tT fT)
    (hE : BlockSpec w M p (o + 1) le PreE PostE tE fE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2)))
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1))) :
    BlockSpec w M p o (le + 2 + lt) Pre
      (fun c c'' => if condHolds c cnd = true then PostT (goto c (o + le + 2)) c''
        else ∃ c', PostE (goto c (o + 1)) c' ∧ c'' = goto c' (o + (le + 2 + lt)))
      (1 + max tT (tE + 1))
      (fun c => if condHolds c cnd = true then fT (goto c (o + le + 2))
        else obind (fE (goto c (o + 1))) (fun c' => pure (some (goto c' (o + (le + 2 + lt)))))) := by
  -- else-arm followed by its jump, widened to the whole region
  have hEJ := (jumpAfter hE hj (by simp only [InR]; omega)).widen (lo := o) (hi := o + (le + 2 + lt))
    ⟨by omega, by omega⟩ (fun c c' _ h => by rw [h.1]; simp only [InR]; omega)
  have hT' := hT.widen (lo := o) (hi := o + (le + 2 + lt)) ⟨by omega, by omega⟩
    (fun c c' _ h => by rw [h.1]; simp only [InR]; omega)
  have hne : o + 1 ≠ o + le + 2 := by omega
  have hB := CodeSpec.cases (Pre := fun c => (c.pc = o + le + 2 ∧ PreT c) ∨ (c.pc = o + 1 ∧ PreE c))
    (Post := fun c c'' => c''.pc = o + (le + 2 + lt) ∧ ((c.pc = o + le + 2 ∧ PostT c c'') ∨
      (c.pc = o + 1 ∧ ∃ c', PostE c c' ∧ c'' = goto c' (o + (le + 2 + lt)))))
    (fun c => decide (c.pc = o + le + 2))
    (hT'.mono (fun c ⟨h, hq⟩ => by
        simp only [decide_eq_true_eq] at hq
        rcases h with h | h
        · exact h
        · omega)
      (fun c c' ⟨_, hq⟩ h => by
        simp only [decide_eq_true_eq] at hq
        exact ⟨by rw [h.1]; omega, Or.inl ⟨hq, h.2⟩⟩) le_rfl)
    (hEJ.mono (fun c ⟨h, hq⟩ => by
        simp only [decide_eq_false_iff_not] at hq
        rcases h with h | h
        · exact absurd h.1 hq
        · exact h)
      (fun c c' ⟨hc, hq⟩ h => by
        simp only [decide_eq_false_iff_not] at hq
        obtain ⟨h1, c'', h2, h3⟩ := h
        refine ⟨h1, Or.inr ⟨?_, c'', h2, h3⟩⟩
        rcases hc with hc | hc
        · exact absurd hc.1 hq
        · exact hc.1) le_rfl)
  have hA := (spec_branch (spec := spec) (w := w) (M := M) cnd (o + le + 2) hbr (by omega)).mono
    (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hB ?_).congr_f ?_).mono (fun _ h => h) ?_ ?_
  · rintro c c' ⟨hc, hP⟩ rfl
    cases hq : condHolds c cnd
    · exact Or.inr ⟨by simp, by simpa using hPE c hc hP hq⟩
    · exact Or.inl ⟨by simp, by simpa using hPT c hc hP hq⟩
  · intro c _
    simp only [obind_pure_some]
    cases condHolds c cnd
    · have : ¬ o = o + le + 1 := by omega
      simp [this]
    · simp
  · rintro c c'' _ ⟨c', rfl, hpc, h⟩
    refine ⟨hpc, ?_⟩
    cases hq : condHolds c cnd
    · simp only [hq, Bool.false_eq_true, ite_false, goto_pc] at h ⊢
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hne
      · exact h
    · simp only [hq, ite_true, goto_pc] at h ⊢
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h.symm hne
  · omega

/-- Model of a counted loop with `k` remaining iterations, entered at the head `o`: the `branch`
(to `goto · e`), and for `k + 1` the body `fB` from `o + 1` followed by the back-`jump`. -/
@[expose] def loopModel (o e : Nat) (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))
  | 0, c => pure (some (goto c e))
  | k + 1, c => obind (fB (goto c (o + 1))) (fun c' => loopModel o e fB k (goto c' o))

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
@[simp] theorem loopModel_zero (o e : Nat)
    (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) (c : RAMCfg r) :
    loopModel o e fB 0 c = pure (some (goto c e)) := rfl

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
@[simp] theorem loopModel_succ (o e : Nat)
    (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) (k : Nat) (c : RAMCfg r) :
    loopModel o e fB (k + 1) c =
      obind (fB (goto c (o + 1))) (fun c' => loopModel o e fB k (goto c' o)) := rfl

/-- **Counted loop** (layout in the module docstring). `Inv k c` (at the head) says `k`
iterations remain; the branch exits exactly when `k = 0`; the body takes `Inv (k + 1)` (after the
branch) to `Inv k` (before the back-jump). The body runs `K` times, in time `K * (tB + 2) + 1`. -/
theorem loop_spec {o lb tB : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, BlockSpec w M p (o + 1) lb (Inv (k + 1)) (fun _ c' => Inv k c') tB fB) (K : Nat) :
    BlockSpec w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c') (K * (tB + 2) + 1)
      (loopModel o (o + lb + 2) fB K) := by
  induction K with
  | zero =>
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
      (fun c c' ⟨hc, h0⟩ h => by
        rw [h, hcnd0 c hc h0]; simp only [ite_true, goto_pc, InR]; omega)
    refine (h1.mono (fun _ h => h) ?_ (by omega)).congr_f ?_
    · rintro c c' ⟨hc, h0⟩ rfl
      rw [hcnd0 c hc h0]
      exact ⟨by simp; omega, hInv 0 c _ h0⟩
    · rintro c ⟨hc, h0⟩
      simp [hcnd0 c hc h0]
  | succ K ih =>
    -- one iteration: body then back-jump, then the remaining `K` iterations
    have hBJ := jumpAfter (hB K) hj (by simp only [InR]; omega)
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ ih
      (fun c c' _ h => by
        obtain ⟨h1, c'', h2, rfl⟩ := h
        exact ⟨h1, hInv K c'' o h2⟩)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr (by omega)).mono
      (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_ ?_
    · rintro c c' ⟨hc, hK⟩ rfl
      rw [hcndS K c hc hK]
      exact ⟨by simp, hInv _ c _ hK⟩
    · rintro c ⟨hc, hK⟩
      simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some, loopModel_succ]
      rw [Run.obind_assoc]
      refine Run.obind_congr _ (fun c' _ => ?_)
      simp
    · rintro c c'' _ ⟨_, -, _, -, h⟩
      exact h
    · rw [Nat.succ_mul]; omega

/-- Model of a counted loop with early exit to `x`: as `loopModel`, but a body exit at `x`
leaves the loop. -/
@[expose] def loopExitModel (o e x : Nat) (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))
  | 0, c => pure (some (goto c e))
  | k + 1, c => obind (fB (goto c (o + 1)))
      (fun c' => if c'.pc = x then pure (some c') else loopExitModel o e x fB k (goto c' o))

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
@[simp] theorem loopExitModel_zero (o e x : Nat)
    (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) (c : RAMCfg r) :
    loopExitModel o e x fB 0 c = pure (some (goto c e)) := rfl

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
@[simp] theorem loopExitModel_succ (o e x : Nat)
    (fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) (k : Nat) (c : RAMCfg r) :
    loopExitModel o e x fB (k + 1) c = obind (fB (goto c (o + 1)))
      (fun c' => if c'.pc = x then pure (some c') else loopExitModel o e x fB k (goto c' o)) := rfl

/-- **Counted loop with early exit** (same layout as `loop_spec`). The body is a `CodeSpec` on
`[o + 1, o + 1 + lb)` that either reaches the back-jump with `Inv k` or exits to the fixed pc
`x` (outside the loop) with `Done`. -/
theorem loop_spec_exit {o lb tB x : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    (Done : RAMCfg r → Prop) {fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hx : ¬ InR o (o + lb + 2) x)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, CodeSpec w M p (o + 1) (o + 1 + lb) (fun c => c.pc = o + 1 ∧ Inv (k + 1) c)
      (fun _ c' => (c'.pc = o + 1 + lb ∧ Inv k c') ∨ (c'.pc = x ∧ Done c')) tB fB) (K : Nat) :
    CodeSpec w M p o (o + lb + 2) (fun c => c.pc = o ∧ Inv K c)
      (fun _ c' => (c'.pc = o + lb + 2 ∧ Inv 0 c') ∨ (c'.pc = x ∧ Done c')) (K * (tB + 2) + 1)
      (loopExitModel o (o + lb + 2) x fB K) := by
  induction K with
  | zero =>
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + lb + 2) ⟨le_rfl, by omega⟩ h0
      (fun c c' ⟨hc, h0⟩ h => by
        rw [h, hcnd0 c hc h0]; simp only [ite_true, goto_pc, InR]; omega)
    refine (h1.mono (fun _ h => h) ?_ (by omega)).congr_f ?_
    · rintro c c' ⟨hc, h0⟩ rfl
      rw [hcnd0 c hc h0]
      exact Or.inl ⟨by simp, hInv 0 c _ h0⟩
    · rintro c ⟨hc, h0⟩
      simp [hcnd0 c hc h0]
  | succ K ih =>
    have hjmp := (spec_jump (spec := spec) (w := w) (M := M) (o := o + 1 + lb) o hj
      (by omega)).widen (lo := o + 1 + lb) (hi := o + 1 + lb + 1) ⟨le_rfl, le_rfl⟩
      (fun c c' _ h => by rw [h]; simp only [goto_pc, InR]; omega) |>.mono
      (Pre' := fun c => c.pc = o + 1 + lb ∧ Inv K c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    -- after the body: leave at `x`, or back-jump and run the remaining `K` iterations
    have hC := CodeSpec.cases
      (Pre := fun c => (c.pc = o + 1 + lb ∧ Inv K c) ∨ (c.pc = x ∧ Done c))
      (Post := fun _ c' => (c'.pc = o + lb + 2 ∧ Inv 0 c') ∨ (c'.pc = x ∧ Done c'))
      (fun c => decide (c.pc = x))
      ((CodeSpec.skip (lo := o) (hi := o + lb + 2) (fun c ⟨_, hq⟩ => by
          simp only [decide_eq_true_eq] at hq; rw [hq]; exact hx)).mono (fun _ h => h)
        (fun c c' ⟨h, hq⟩ hc' => by
          subst hc'
          simp only [decide_eq_true_eq] at hq
          rcases h with h | h
          · simp only [InR] at hx; omega
          · exact Or.inr h) le_rfl)
      ((CodeSpec.seq' (lo := o) (hi := o + lb + 2) ⟨by omega, by omega⟩ hjmp ih
          (fun c c' h hc' => by
            subst hc'
            exact ⟨by simp, hInv K c o h.2⟩)).mono
        (fun c ⟨h, hq⟩ => by
          simp only [decide_eq_false_iff_not] at hq
          rcases h with h | h
          · exact h
          · exact absurd h.1 hq)
        (fun _ _ _ ⟨_, _, h⟩ => h) le_rfl)
    have hBC := CodeSpec.seq' (lo := o) (hi := o + lb + 2) ⟨by omega, by omega⟩ (hB K) hC
      (fun _ _ _ h => h)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hBC ?_).congr_f ?_).mono (fun _ h => h) ?_ ?_
    · rintro c c' ⟨hc, hK⟩ rfl
      rw [hcndS K c hc hK]
      exact ⟨by simp, hInv _ c _ hK⟩
    · rintro c ⟨hc, hK⟩
      simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some,
        loopExitModel_succ]
      refine Run.obind_congr _ (fun c' _ => ?_)
      by_cases h : c'.pc = x <;> simp [h]
    · rintro c c'' _ ⟨_, -, _, -, h⟩
      exact h
    · rw [Nat.succ_mul]; omega

end Computational.Proofs.WordRAM.RamLib.Control
