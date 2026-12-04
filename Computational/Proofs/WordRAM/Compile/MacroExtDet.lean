/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.RamLib.Control  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Prims  -- proof-setup: allow-public-import

/-!
# Deterministic, query-free blocks for macro-call op code

**Not trusted.**

`DetB w M p o len Pre g Q t` is a straight-line `BlockSpec` whose model is the deterministic
`pure (some (g c))` and whose post-condition is `c' = g c ∧ Q c c'`. Deterministic code
(serializers, deserializers, a `macro` call whose macro is a pure function) is composed with
explicit exit functions.

Combinators: `det_of`, `DetB.facts`, `DetB.mono'`, `DetB.congr_g`, `det_seq`, `det_straight`,
`det_vac`, `det_ite_true` / `det_ite_false`, `det_loop`, `det_macro`. Query-freeness:
`QFree`, `NoQ`, `noQ_of_block`, `DetB.queries` (a query-free deterministic block keeps
`RAMCfg.queries`).

Salvaged from `bf4b7760759` (`Compile/Templates/OpCall/{Det,NoQuery}.lean`), codec-free.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroExtDet

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits wordsFor packBits)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data goto_queries
  condHolds macroRun macroModel macroCfg macroOK spec_macro)
open Computational.Proofs.WordRAM.RamLib.Control (ite_spec loop_spec loopModel loopModel_zero
  loopModel_succ)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll straight_spec)
open _root_.MainSecurity (RAMStep ramStep)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runIn_eq_ite runInK
  mem_support_ramStep_of_ramStepWithin)

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- A deterministic straight-line block with exit function `g` and post-condition `Q`. -/
abbrev DetB (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) (Pre : RAMCfg r → Prop)
    (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat) : Prop :=
  BlockSpec (spec := spec) w M p o len Pre (fun c c' => c' = g c ∧ Q c c') t
    (fun c => pure (some (g c)))

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Any block spec with a deterministic model is a `DetB`. -/
theorem det_of {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Post : RAMCfg r → RAMCfg r → Prop}
    (h : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c)))) :
    DetB (spec := spec) w M p o len Pre g Post t where
  run := h.run
  post c hc c' hc' := by
    have : c' = g c := by simpa using hc'
    subst this
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.post c hc _ hc'
    exact ⟨⟨h1, rfl, h2⟩, h3⟩

/-- What a deterministic block guarantees about its exit. -/
theorem DetB.facts {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    {c : RAMCfg r} (hpc : c.pc = o) (hc : Pre c) :
    (g c).pc = o + len ∧ Q c (g c) ∧ (g c).time ≤ c.time + t := by
  obtain ⟨⟨h1, -, h2⟩, h3⟩ := h.post c ⟨hpc, hc⟩ (g c) (by simp)
  exact ⟨h1, h2, h3⟩

/-- Consequence rule. -/
theorem DetB.mono' {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q Q' : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c) (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (ht : t ≤ t') : DetB (spec := spec) w M p o len Pre' g Q' t' :=
  h.mono (fun c hc => ⟨hc.1, hPre c hc.2⟩)
    (fun c c' hc h' => by
      obtain ⟨h1, rfl, h2⟩ := h'
      exact ⟨h1, rfl, hQ c hc.1 hc.2 h2⟩) ht

/-- Replace the exit function by one agreeing on the precondition. -/
theorem DetB.congr_g {o len t : Nat} {Pre : RAMCfg r → Prop} {g g' : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (hg : ∀ c, c.pc = o → Pre c → g c = g' c) : DetB (spec := spec) w M p o len Pre g' Q t := by
  refine (h.congr_f (f' := fun c => pure (some (g' c))) (fun c hc => by rw [hg c hc.1 hc.2])).mono
    (fun _ h => h) ?_ le_rfl
  rintro c c' hc ⟨h1, rfl, h2⟩
  exact ⟨h1, hg c hc.1 hc.2, h2⟩

/-- **Sequencing** of adjacent deterministic blocks. -/
theorem det_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop} {gA gB : RAMCfg r → RAMCfg r}
    {QA QB : RAMCfg r → RAMCfg r → Prop}
    (hA : DetB (spec := spec) w M p o la PreA gA QA tA)
    (hB : DetB (spec := spec) w M p (o + la) lb PreB gB QB tB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c)) :
    DetB (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) := by
  have h := BlockSpec.seq hA hB (fun c c' hc hpre _ hq => by
    obtain ⟨rfl, hq⟩ := hq; exact hmid c hc hpre hq)
  refine (h.congr_f (f' := fun c => pure (some (gB (gA c)))) (fun c _ => by simp)).mono
    (fun _ h => h) ?_ le_rfl
  rintro c c'' _ ⟨h1, c', ⟨rfl, hqa⟩, rfl, hqb⟩
  exact ⟨h1, rfl, hqa, hqb⟩

/-- A straight-line block of simple instructions. -/
theorem det_straight (is : List (RAMInstr r)) (o : Nat) (hb : BlockAt p o is) :
    DetB (spec := spec) w M p o is.length (fun c => SafeAll w is c) (execs is) (fun _ _ => True)
      is.length :=
  (straight_spec (spec := spec) w M p is o hb).mono (fun _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl

/-- A block with an unsatisfiable precondition meets every spec. -/
theorem det_vac (o len t : Nat) (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) :
    DetB (spec := spec) w M p o len (fun _ => False) g Q t where
  run _ hc := hc.2.elim
  post _ hc := hc.2.elim

/-- **`ite` taking the then-arm** (condition true at entry; layout as `Control.ite_spec`). -/
theorem det_ite_true {o le lt tT : Nat} (cnd : RAMCond r) {Pre PreT : RAMCfg r → Prop}
    {gT : RAMCfg r → RAMCfg r} {QT : RAMCfg r → RAMCfg r → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetB (spec := spec) w M p (o + le + 2) lt PreT gT QT tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2))) :
    DetB (spec := spec) w M p o (le + 2 + lt) Pre (fun c => gT (goto c (o + le + 2)))
      (fun c c' => QT (goto c (o + le + 2)) c') (tT + 2) := by
  have h := ite_spec (spec := spec) (w := w) (M := M) (p := p) cnd (Pre := Pre) hbr hj hT
    (det_vac (spec := spec) (w := w) (M := M) (p := p) (o + 1) le 0 id (fun _ _ => True))
    (fun c hpc hP _ => hPT c hpc hP) (fun c hpc hP hq => by rw [hc c hpc hP] at hq; cases hq)
  refine det_of ((h.congr_f (f' := fun c => pure (some (gT (goto c (o + le + 2)))))
    (fun c hc' => by rw [hc c hc'.1 hc'.2]; rfl)).mono (fun _ h => h) ?_ (by omega))
  rintro c c' ⟨hpc, hP⟩ ⟨h1, h2⟩
  rw [hc c hpc hP] at h2
  exact ⟨h1, h2.2⟩

/-- **`ite` taking the else-arm** (condition false at entry). -/
theorem det_ite_false {o le lt tE : Nat} (cnd : RAMCond r) {Pre PreE : RAMCfg r → Prop}
    {gE : RAMCfg r → RAMCfg r} {QE : RAMCfg r → RAMCfg r → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetB (spec := spec) w M p (o + 1) le PreE gE QE tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1))) :
    DetB (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) := by
  have h := ite_spec (spec := spec) (w := w) (M := M) (p := p) cnd (Pre := Pre) hbr hj
    (det_vac (spec := spec) (w := w) (M := M) (p := p) (o + le + 2) lt 0 id (fun _ _ => True)) hE
    (fun c hpc hP hq => by rw [hc c hpc hP] at hq; cases hq) (fun c hpc hP _ => hPE c hpc hP)
  refine det_of ((h.congr_f
    (f' := fun c => pure (some (goto (gE (goto c (o + 1))) (o + (le + 2 + lt))))) (fun c hc' => by
      rw [hc c hc'.1 hc'.2]; simp)).mono (fun _ h => h) ?_ (by omega))
  rintro c c' ⟨hpc, hP⟩ ⟨h1, h2⟩
  rw [hc c hpc hP] at h2
  obtain ⟨c'', ⟨rfl, hq⟩, -⟩ := h2
  exact ⟨h1, hq⟩

/-- Exit function of a deterministic counted loop with `k` iterations left (see `loopModel`). -/
@[expose] def loopG (o e : Nat) (gB : RAMCfg r → RAMCfg r) : Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopG o e gB k (goto (gB (goto c (o + 1))) o)

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem loopModel_det (o e : Nat) (gB : RAMCfg r → RAMCfg r) :
    ∀ (k : Nat) (c : RAMCfg r),
      loopModel (spec := spec) o e (fun c => pure (some (gB c))) k c = pure (some (loopG o e gB k c))
  | 0, c => by simp [loopG]
  | k + 1, c => by
      rw [loopModel_succ, obind_pure_some, loopModel_det o e gB k]; rfl

/-- **Deterministic counted loop** (layout as `Control.loop_spec`). -/
theorem det_loop {o lb tB : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') tB)
    (K : Nat) :
    DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopG o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) := by
  have h := loop_spec (spec := spec) (w := w) (M := M) (p := p) cnd Inv hbr hj hInv hcnd0 hcndS
    (fun k => (hB k).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl) K
  exact det_of (h.congr_f (fun c _ => loopModel_det o _ gB K c))

/-- **A `macro` call with a deterministic result** `B c`. -/
theorem det_macro {o : Nat} (id : Nat) (ptr len out outLen : Fin r)
    (hm : p[o]? = some (.macro id ptr len out outLen)) (t : Nat) (ht : 1 ≤ t)
    {Pre : RAMCfg r → Prop} (B : RAMCfg r → List Bool)
    (hfit : ∀ c, Pre c → Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hrun : ∀ c, Pre c → macroRun (spec := spec) w M c ptr len id = pure (some (B c)))
    (hok : ∀ c, Pre c → macroOK w c out (B c))
    (htime : ∀ c, Pre c →
      1 + M.cost id + wordsFor w (c.data.regs len) + (packBits w (B c)).length ≤ t) :
    DetB (spec := spec) w M p o 1 Pre (fun c => macroCfg w M c ptr len out outLen id (B c))
      (fun _ _ => True) t := by
  have h := (spec_macro (spec := spec) (w := w) (M := M) (p := p) id ptr len out outLen hm t ht).mono
    (Pre' := fun c => c.pc = o ∧ Pre c) (Post' := fun c c' => c'.pc = o + 1 ∧ True)
    (fun c hc => ⟨hc.1, by have := htime c hc.2; omega, fun bits hb => by
      rw [hrun c hc.2] at hb; simp at hb; subst hb; exact htime c hc.2⟩)
    (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl
  refine det_of (h.congr_f (fun c hc => ?_))
  simp only [macroModel, hfit c hc.2, ite_true, hrun c hc.2, pure_bind, hok c hc.2]

/-- `query` instructions. -/
@[expose] def isQuery : RAMInstr r → Bool
  | .query _ _ _ _ => true
  | _ => false

/-- A list of instructions without `query`. -/
@[expose] def QFree (is : List (RAMInstr r)) : Prop := ∀ i ∈ is, isQuery i = false

theorem QFree.append {is js : List (RAMInstr r)} (h1 : QFree is) (h2 : QFree js) :
    QFree (is ++ js) := by
  intro i hi
  rcases List.mem_append.1 hi with h | h
  · exact h1 i h
  · exact h2 i h

theorem QFree.cons {i : RAMInstr r} {is : List (RAMInstr r)} (h1 : isQuery i = false)
    (h2 : QFree is) : QFree (i :: is) := by
  intro j hj
  rcases List.mem_cons.1 hj with rfl | h
  · exact h1
  · exact h2 j h

theorem QFree.nil : QFree ([] : List (RAMInstr r)) := fun _ h => by simp at h

theorem QFree.left {is js : List (RAMInstr r)} (h : QFree (is ++ js)) : QFree is :=
  fun i hi => h i (List.mem_append_left _ hi)

theorem QFree.right {is js : List (RAMInstr r)} (h : QFree (is ++ js)) : QFree js :=
  fun i hi => h i (List.mem_append_right _ hi)

/-- No `query` in the program region `[lo, hi)`. -/
@[expose] def NoQ (p : RAMProgram r) (lo hi : Nat) : Prop :=
  ∀ pc, lo ≤ pc → pc < hi → ∀ i, p[pc]? = some i → isQuery i = false

theorem noQ_of_block {p : RAMProgram r} {o : Nat} {is : List (RAMInstr r)} (hb : BlockAt p o is)
    (hq : QFree is) : NoQ p o (o + is.length) := by
  intro pc h1 h2 i hi
  obtain ⟨k, rfl⟩ : ∃ k, pc = o + k := ⟨pc - o, by omega⟩
  have hk : k < is.length := by omega
  rw [hb k hk] at hi
  exact hq i (List.mem_of_getElem? hi)

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- One non-`query` step keeps the query counter. -/
theorem ramStep_queries (c c' : RAMCfg r)
    (hq : ∀ i, p[c.pc]? = some i → isQuery i = false)
    (hs : RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c)) : c'.queries = c.queries := by
  unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | i
  · simp [hp] at hs
  · have hqi := hq i hp
    cases i with
    | const d v => simp only [hp] at hs; split_ifs at hs <;> simp_all
    | copy d s => simp_all
    | bin f d a b => simp only [hp] at hs; split_ifs at hs <;> simp_all
    | load d a => simp_all
    | store a s => simp_all
    | jump t => simp_all
    | branch cnd t => simp_all
    | rand d s =>
        simp only [hp, mem_support_bind_iff] at hs
        obtain ⟨v, -, hv⟩ := hs
        split_ifs at hv <;> simp_all
    | query _ _ _ _ => simp [isQuery] at hqi
    | «macro» id ptr len out outLen =>
        simp only [hp] at hs
        split_ifs at hs
        · simp only [mem_support_bind_iff] at hs
          obtain ⟨ob, -, hob⟩ := hs
          rcases ob with _ | bits
          · simp at hob
          · simp only at hob
            split_ifs at hob <;> simp_all
        · simp at hs
    | halt _ _ => simp only [hp] at hs; split_ifs at hs <;> simp_all

/-- A run inside a query-free region keeps the query counter. -/
theorem runIn_queries (lo hi T : Nat) (hNQ : NoQ p lo hi) :
    ∀ (c c' : RAMCfg r), some c' ∈ support (runIn (spec := spec) w M p lo hi T c) →
      c'.queries = c.queries := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    rw [runIn_eq_ite] at hc'
    split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
        simp only [runInK] at hk
        split_ifs at hk with ht
        · have e1 := ramStep_queries c c₁ (fun i hi => hNQ c.pc hR.1 hR.2 i hi)
            (mem_support_ramStep_of_ramStepWithin w M T p c c₁ hs).1
          rw [ih (T - c₁.time) (by omega) c₁ rfl c' hk, e1]
        · simp at hk
      | halt _ _ => simp [runInK] at hk
      | fault => simp [runInK] at hk
    · simp at hc'
    · simp at hc'; subst hc'; rfl

/-- **The exit of a query-free deterministic block keeps the query counter.** -/
theorem DetB.queries {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (hNQ : NoQ p o (o + len)) {c : RAMCfg r} (hpc : c.pc = o) (hc : Pre c) :
    (g c).queries = c.queries := by
  have e := h.run c ⟨hpc, hc⟩ (c.time + t) le_rfl
  have hm : some (g c) ∈ support (runIn (spec := spec) w M p o (o + len) (c.time + t) c) := by
    rw [e]; simp
  exact runIn_queries (spec := spec) _ _ _ hNQ c (g c) hm

end Computational.Proofs.WordRAM.Compile.MacroExtDet
