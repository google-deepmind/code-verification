/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import

/-!
# Generic counted loop with a value-carrying, effectful body (`JSpec` level)

Untrusted. Layout (`Templates.Loop.loopCode rD rZ o body`, `lb = body.length`):
```
o              : branch cnd (o + lb + 2)      -- exit when `cnd` holds
o+1 .. o+lb    : body                          -- a `JSpec` block with state `σ`
o+lb+1         : jump o
```
`JSpec_loop` gives the whole loop a `JSpec` with model `loopJ`, driven by an invariant
`Inv k s c` (remaining fuel `k`, carried value `s`, data of `c`): the body maps
`Inv (k+1) s ∧ ¬cnd` to `Inv k s'`, and fuel `0` forces `cnd` (so the loop exits in at most `K`
iterations). Early exit is just `cnd` becoming true before fuel runs out (findM/anyM/consumeFirstM
set the counter register to zero). Time: `loopT tB K = 1 + Σ_{k < K} (tB k + 2)`, where `tB k`
bounds the body run with `k` fuel remaining after it.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_congr mem_support_obind
  runIn runIn_sub runIn_out InR)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data condHolds
  spec_branch spec_jump)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec map_obind obind_map)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Loop model with fuel: at `pc = o`, exit (branch taken) if `cnd` holds, else run the body
model from `o + 1` and jump back. Fuel `0` exits unconditionally (the invariant makes `cnd` hold
there, so this agrees with the RAM run). -/
@[expose] def loopJ {σ : Type} (o lb : Nat) (cnd : RAMCond r)
    (FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))) :
    Nat → σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))
  | 0, s, c => pure (some (s, goto c (o + lb + 2)))
  | k + 1, s, c =>
    if condHolds c cnd then pure (some (s, goto c (o + lb + 2)))
    else obind (FB s (goto c (o + 1))) (fun sc => loopJ o lb cnd FB k sc.1 (goto sc.2 o))

/-- Loop time with per-iteration body bounds `tB k` (`k` = fuel left after that iteration). -/
@[expose] def loopT (tB : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => tB k + 2 + loopT tB k

/-- Exit postcondition: some fuel `k` is left, the invariant holds, and either `k = 0` or `cnd`
holds; the exit configuration is the branch-taken successor. -/
@[expose] def LoopExit {σ : Type} (o lb : Nat) (cnd : RAMCond r) (Inv : Nat → σ → RAMCfg r → Prop) (s : σ)
    (c' : RAMCfg r) : Prop :=
  ∃ k c, Inv k s c ∧ (k = 0 ∨ condHolds c cnd = true) ∧ c' = goto c (o + lb + 2)

theorem condHolds_goto (c : RAMCfg r) (x : Nat) (cnd : RAMCond r) :
    condHolds (goto c x) cnd = condHolds c cnd := by
  cases cnd <;> rfl

/-- One `branch` step at `o` inside the loop region. -/
theorem loop_branch_run {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    {cnd : RAMCond r} (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (c : RAMCfg r)
    (hpc : c.pc = o) (T : Nat) (hT : c.time + 1 ≤ T) :
    runIn (spec := spec) w M p o (o + lb + 2) T c =
      runIn w M p o (o + lb + 2) T
        (goto c (if condHolds c cnd then o + lb + 2 else o + 1)) := by
  have hS := spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := o) cnd (o + lb + 2) hbr
    (by omega)
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + 1) T ⟨le_rfl, by omega⟩ c,
    hS.run c hpc T hT, obind_pure_some]

/-- One `jump o` step at `o + lb + 1` inside the loop region. -/
theorem loop_jump_run {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    (hjmp : p[o + lb + 1]? = some (.jump o)) (c : RAMCfg r)
    (hpc : c.pc = o + lb + 1) (T : Nat) (hT : c.time + 1 ≤ T) :
    runIn (spec := spec) w M p o (o + lb + 2) T c =
      runIn w M p o (o + lb + 2) T (goto c o) := by
  have hS := spec_jump (spec := spec) (w := w) (M := M) (p := p) (o := o + lb + 1) o hjmp
    (by omega)
  rw [runIn_sub (spec := spec) w M p (a := o + lb + 1) (b := o + lb + 1 + 1) T
      ⟨by omega, by omega⟩ c, hS.run c hpc T hT, obind_pure_some]

theorem loop_core {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    ∀ K s c, c.pc = o → Inv K s c →
      (∀ T, c.time + loopT tB K ≤ T →
        runIn (spec := spec) w M p o (o + lb + 2) T c =
          Option.map Prod.snd <$> loopJ o lb cnd FB K s c) ∧
      (∀ v c', some (v, c') ∈ support (loopJ o lb cnd FB K s c) →
        c'.pc = o + lb + 2 ∧ c'.time ≤ c.time + loopT tB K ∧ LoopExit o lb cnd Inv v c') := by
  intro K
  induction K with
  | zero =>
    intro s c hpc hI
    have hc := h0 s c hI
    refine ⟨fun T hT => ?_, fun v c' hv => ?_⟩
    · simp only [loopT] at hT
      rw [loop_branch_run hbr c hpc T hT]
      simp only [hc, ↓reduceIte]
      rw [runIn_out w M p o (o + lb + 2) T _ (by simp only [InR, goto_pc]; omega)]
      simp [loopJ]
    · simp only [loopJ, support_pure, Set.mem_singleton_iff, Option.some.injEq,
        Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨rfl, by simp [loopT], 0, c, hI, Or.inl rfl, rfl⟩
  | succ K ih =>
    intro s c hpc hI
    cases hc : condHolds c cnd with
    | true =>
      refine ⟨fun T hT => ?_, fun v c' hv => ?_⟩
      · simp only [loopT] at hT
        rw [loop_branch_run hbr c hpc T (by omega)]
        simp only [hc, ↓reduceIte]
        rw [runIn_out w M p o (o + lb + 2) T _ (by simp only [InR, goto_pc]; omega)]
        simp [loopJ, hc]
      · simp only [loopJ, hc, support_pure, Set.mem_singleton_iff, Option.some.injEq,
          Prod.mk.injEq, ↓reduceIte] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨rfl, by simp [loopT]; omega, K + 1, c, hI, Or.inr hc, rfl⟩
    | false =>
      have hpre : ∀ c₁ : RAMCfg r, c₁ = goto c (o + 1) →
          Inv (K + 1) s c₁ ∧ condHolds c₁ cnd = false := fun c₁ e => by
        subst e; exact ⟨hInvData _ _ c _ rfl hI, by rw [condHolds_goto]; exact hc⟩
      have hL : loopJ o lb cnd FB (K + 1) s c =
          obind (FB s (goto c (o + 1))) (fun sc => loopJ o lb cnd FB K sc.1 (goto sc.2 o)) := by
        simp [loopJ, hc]
      refine ⟨fun T hT => ?_, fun v c' hv => ?_⟩
      · simp only [loopT] at hT
        rw [loop_branch_run hbr c hpc T (by omega)]
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [hL, map_obind,
          runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lb) T ⟨by omega, by omega⟩,
          (hB K s).run _ rfl (hpre _ rfl) T (by simp only [goto_time]; omega), obind_map]
        refine obind_congr _ (fun sc hsc => ?_)
        obtain ⟨h1, h2, h3⟩ := (hB K s).post _ rfl (hpre _ rfl) sc.1 sc.2 hsc
        simp only [goto_time] at h2
        rw [loop_jump_run hjmp sc.2 (by omega) T (by omega)]
        exact (ih sc.1 (goto sc.2 o) rfl (hInvData _ _ sc.2 _ rfl h3)).1 T
          (by simp only [goto_time]; omega)
      · rw [hL] at hv
        obtain ⟨sc, hsc, hv⟩ := mem_support_obind hv
        obtain ⟨h1, h2, h3⟩ := (hB K s).post _ rfl (hpre _ rfl) sc.1 sc.2 hsc
        simp only [goto_time] at h2
        obtain ⟨g1, g2, g3⟩ := (ih sc.1 (goto sc.2 o) rfl (hInvData _ _ sc.2 _ rfl h3)).2 v c' hv
        simp only [goto_time] at g2
        exact ⟨g1, by simp only [loopT]; omega, g3⟩

/-- **Generic loop.** -/
theorem JSpec_loop {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb K : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    JSpec (spec := spec) w M p o (lb + 2) (fun c => Inv K (s0 c) c)
      (fun _ s' c' => LoopExit o lb cnd Inv s' c') (loopT tB K)
      (fun c => loopJ o lb cnd FB K (s0 c) c) where
  run c hpc hc T hT := (loop_core hbr hjmp hInvData h0 hB K (s0 c) c hpc hc).1 T hT
  post c hpc hc v c' hv := (loop_core hbr hjmp hInvData h0 hB K (s0 c) c hpc hc).2 v c' hv

end Computational.Proofs.WordRAM.Compile.CompLoop
