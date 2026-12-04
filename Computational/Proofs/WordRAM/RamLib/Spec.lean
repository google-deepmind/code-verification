/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.RamLib.Run  -- proof-setup: allow-public-import

/-!
# RamLib.Spec: code specifications and their composition

**Not trusted.**

## Design

`CodeSpec w M p lo hi Pre Post t f` says: for every configuration `c` with `Pre c`,

* (`run`) for **every** absolute deadline `T ≥ c.time + t`, running `p` inside the region
  `[lo, hi)` (`Run.runIn`) is *equal as an `OracleComp`* to `f c`; and
* (`post`) every `some c'` in the support of `f c` satisfies `Post c c'` and
  `c'.time ≤ c.time + t`.

`f c : OracleComp (unifSpec + spec) (Option (RAMCfg r))` is the semantic *model* of the block:
`none` is fault (or divergence), `some c'` the exit configuration. Abstract results (the value a
DSL expression denotes) are read off `c'` through `Post` or by building `f` from the DSL
semantics, e.g. `f c = (fun v => some (enc v c)) <$> dslEval e`.

Why this shape:
* **Equality, not support.** `run` is an equation of computations, so composed blocks give
  `eval = DSL eval` in distribution, not only reachability.
* **Deadline, not step fuel.** Every `T ≥ c.time + t` works, so a sub-block and its continuation
  run against one shared `T` (`Run.runIn_sub`) and composition (`seq'`) is plain `obind` with
  times adding; no leftover-fuel arithmetic appears. `Run.ramRun_runIn` (and
  `CodeSpec.ramRun_eq` here) converts back to `ramRun` fuel once, at the top.
* **Region, not exit pc.** The region `[lo, hi)` and an arbitrary `Post` make one notion cover
  straight-line blocks, single branch instructions (two exits) and loop heads (re-entry).
  `BlockSpec w M p o len Pre Post t f` is the straight-line special case: entry `pc = o`, region
  `[o, o + len)`, exit `pc = o + len`.

Composition: `seq'` (prefix sub-region then whole region; covers loops), `BlockSpec.seq`,
`widen`, `mono`, `congr_f`, `cases`, single steps `ofStep` / `ofStepMap`, program congruence
`congr_prog` / `BlockSpec.transfer` with `BlockAt` and the append lemma `blockAt_append`.
-/

public section

namespace Computational.Proofs.WordRAM.RamLib.Spec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMInstr ramStep ramRun
  ramInstrPreCost ramStepWithin ramRunWithin)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_some obind_congr
  mem_support_obind runIn runInK InR runIn_some runIn_sub runIn_out runIn_step runIn_congr_prog
  ramInstrPreCost_le_of_next ramRunWithin_runIn)

set_option autoImplicit false

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- A semantic model `f` of running `p` in region `[lo, hi)`; see the module docstring. -/
structure CodeSpec (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat) (Pre : RAMCfg r → Prop)
    (Post : RAMCfg r → RAMCfg r → Prop) (t : Nat)
    (f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) : Prop where
  run : ∀ c, Pre c → ∀ T, c.time + t ≤ T → runIn w M p lo hi T c = f c
  post : ∀ c, Pre c → ∀ c', some c' ∈ support (f c) → Post c c' ∧ c'.time ≤ c.time + t

/-- Straight-line block: entered at `pc = o`, occupying `[o, o + len)`, leaving at `o + len`. -/
abbrev BlockSpec (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) (Pre : RAMCfg r → Prop)
    (Post : RAMCfg r → RAMCfg r → Prop) (t : Nat)
    (f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) : Prop :=
  CodeSpec w M p o (o + len) (fun c => c.pc = o ∧ Pre c) (fun c c' => c'.pc = o + len ∧ Post c c') t f

namespace CodeSpec

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi : Nat} {Pre : RAMCfg r → Prop}
  {Post : RAMCfg r → RAMCfg r → Prop} {t : Nat}
  {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}

/-- Exits leave the region and do not go back in time. -/
theorem out (h : CodeSpec w M p lo hi Pre Post t f) {c c' : RAMCfg r} (hc : Pre c)
    (hc' : some c' ∈ support (f c)) : ¬ InR lo hi c'.pc ∧ c.time ≤ c'.time := by
  rw [← h.run c hc (c.time + t) le_rfl] at hc'
  exact runIn_some w M p lo hi _ c c' hc'

/-- Consequence rule: strengthen `Pre`, weaken `Post`, raise `t`. -/
theorem mono {Pre' : RAMCfg r → Prop} {Post' : RAMCfg r → RAMCfg r → Prop} {t' : Nat}
    (h : CodeSpec w M p lo hi Pre Post t f) (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Post c c' → Post' c c') (ht : t ≤ t') :
    CodeSpec w M p lo hi Pre' Post' t' f where
  run c hc T hT := h.run c (hPre c hc) T (by omega)
  post c hc c' hc' := by
    obtain ⟨h1, h2⟩ := h.post c (hPre c hc) c' hc'
    exact ⟨hPost c c' hc h1, by omega⟩

/-- Replace the model by one agreeing on `Pre`. -/
theorem congr_f {f' : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : CodeSpec w M p lo hi Pre Post t f) (hf : ∀ c, Pre c → f c = f' c) :
    CodeSpec w M p lo hi Pre Post t f' where
  run c hc T hT := (h.run c hc T hT).trans (hf c hc)
  post c hc c' hc' := h.post c hc c' (by rw [hf c hc]; exact hc')

/-- Entering outside the region does nothing. -/
theorem skip (hout : ∀ c, Pre c → ¬ InR lo hi c.pc) :
    CodeSpec (spec := spec) w M p lo hi Pre (fun c c' => c' = c) 0 (fun c => pure (some c)) where
  run c hc T _ := runIn_out w M p lo hi T c (hout c hc)
  post c _ c' hc' := by simp at hc'; subst hc'; exact ⟨rfl, le_rfl⟩

/-- **Prefix composition.** Run the sub-region `[a, b) ⊆ [lo, hi)` (spec `A`), then continue in
the whole region (spec `B`). Covers sequencing (with `widen`) and loops (`B` an induction
hypothesis about the same region). -/
theorem seq' {a b : Nat} {PreA PreB : RAMCfg r → Prop} {PostA PostB : RAMCfg r → RAMCfg r → Prop}
    {tA tB : Nat} {fA fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hsub : lo ≤ a ∧ b ≤ hi)
    (hA : CodeSpec w M p a b PreA PostA tA fA) (hB : CodeSpec w M p lo hi PreB PostB tB fB)
    (hmid : ∀ c c', PreA c → PostA c c' → PreB c') :
    CodeSpec w M p lo hi PreA (fun c c'' => ∃ c', PostA c c' ∧ PostB c' c'') (tA + tB)
      (fun c => obind (fA c) fB) where
  run c hc T hT := by
    rw [runIn_sub w M p T hsub c, hA.run c hc T (by omega)]
    refine obind_congr _ (fun c' hc' => ?_)
    obtain ⟨hpost, htime⟩ := hA.post c hc c' hc'
    exact hB.run c' (hmid c c' hc hpost) T (by omega)
  post c hc c'' hc'' := by
    obtain ⟨c', hc', hc''⟩ := mem_support_obind hc''
    obtain ⟨hpA, htA⟩ := hA.post c hc c' hc'
    obtain ⟨hpB, htB⟩ := hB.post c' (hmid c c' hc hpA) c'' hc''
    exact ⟨⟨c', hpA, hpB⟩, by omega⟩

/-- **Widening.** A spec on `[a, b)` whose exits also leave `[lo, hi) ⊇ [a, b)` is a spec on
`[lo, hi)`. -/
theorem widen {a b : Nat} (hsub : lo ≤ a ∧ b ≤ hi) (h : CodeSpec w M p a b Pre Post t f)
    (hout : ∀ c c', Pre c → Post c c' → ¬ InR lo hi c'.pc) :
    CodeSpec w M p lo hi Pre Post t f := by
  have := (seq' hsub h (skip (Pre := fun c' => ¬ InR lo hi c'.pc) (fun _ h => h))
    (fun c c' hc hp => hout c c' hc hp)).congr_f (f' := f) (fun c _ => obind_some (f c))
  refine this.mono (fun _ h => h) ?_ (by omega)
  rintro c c'' _ ⟨c', hp, rfl⟩; exact hp

/-- **Case split** on a decidable predicate of the entry configuration. -/
theorem cases (q : RAMCfg r → Bool)
    {f₁ f₂ : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))} {t₁ t₂ : Nat}
    (h₁ : CodeSpec w M p lo hi (fun c => Pre c ∧ q c = true) Post t₁ f₁)
    (h₂ : CodeSpec w M p lo hi (fun c => Pre c ∧ q c = false) Post t₂ f₂) :
    CodeSpec w M p lo hi Pre Post (max t₁ t₂) (fun c => if q c then f₁ c else f₂ c) where
  run c hc T hT := by
    cases hq : q c
    · simp only [Bool.false_eq_true, ite_false]; exact h₂.run c ⟨hc, hq⟩ T (by omega)
    · simp only [ite_true]; exact h₁.run c ⟨hc, hq⟩ T (by omega)
  post c hc c' hc' := by
    cases hq : q c <;> simp only [hq, Bool.false_eq_true, ite_false, ite_true] at hc'
    · obtain ⟨h1, h2⟩ := h₂.post c ⟨hc, hq⟩ c' hc'; exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := h₁.post c ⟨hc, hq⟩ c' hc'; exact ⟨h1, by omega⟩

/-- Program congruence: a spec depends only on the instructions in its region. -/
theorem congr_prog {p' : RAMProgram r} (h : CodeSpec w M p lo hi Pre Post t f)
    (hp : ∀ i, lo ≤ i → i < hi → p[i]? = p'[i]?) : CodeSpec w M p' lo hi Pre Post t f where
  run c hc T hT := (runIn_congr_prog w M T hp c).symm.trans (h.run c hc T hT)
  post := h.post

/-! ### Single steps -/

/-- Continuation of a single in-region step: accept a time-advancing `next`. -/
@[expose] def stepK (c : RAMCfg r) (s : RAMStep r) : OracleComp (unifSpec + spec) (Option (RAMCfg r)) :=
  match s with
  | .next c' => if c.time < c'.time then pure (some c') else pure none
  | _ => pure none

/-- **Single step.** If from `Pre` every outcome of the current instruction is a fault or a
time-advancing `next` out of the region within `t` (with pre-cost `≤ t`), the region's model is
the step itself (a fault becomes `none`). -/
theorem ofStep (hR : ∀ c, Pre c → InR lo hi c.pc) (ht : 1 ≤ t)
    (hpre : ∀ c instr, Pre c → p[c.pc]? = some instr →
      ramInstrPreCost w M instr c.data.regs ≤ t)
    (hstep : ∀ c, Pre c → ∀ s ∈ support (ramStep (spec := spec) w M p c), s = .fault ∨
      ∃ c', s = .next c' ∧ c.time < c'.time ∧ c'.time ≤ c.time + t ∧ ¬ InR lo hi c'.pc ∧
        Post c c') :
    CodeSpec w M p lo hi Pre Post t (fun c => ramStep w M p c >>= stepK (spec := spec) c) where
  run c hc T hT := by
    rw [runIn_step w M p lo hi T c (hR c hc) (by omega)]
    unfold ramStepWithin
    rcases hp : p[c.pc]? with _ | instr
    · have h0 : ramStep (spec := spec) w M p c = pure .fault := by simp [ramStep, hp]
      simp [h0, runInK, stepK]
    · have hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T := by
        have := hpre c instr hc hp; omega
      dsimp only
      simp only [hpT, ite_true, bind_assoc]
      refine bind_congr_of_forall_mem_support _ (fun s hs => ?_)
      rcases hstep c hc s hs with rfl | ⟨c', rfl, h1, h2, h3, -⟩
      · rfl
      · have hc'T : c'.time ≤ T := by omega
        simp only [hc'T, ite_true, pure_bind, runInK, stepK, h1]
        exact runIn_out w M p lo hi T c' h3
  post c hc c'' hc'' := by
    obtain ⟨s, hs, hc''⟩ := (mem_support_bind_iff _ _ _).1 hc''
    rcases hstep c hc s hs with rfl | ⟨c', rfl, h1, h2, -, h4⟩
    · simp [stepK] at hc''
    · simp only [stepK, h1, ite_true, support_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hc''
      subst hc''; exact ⟨h4, h2⟩

/-- **Single step, closed form.** The current instruction's step is `next ∘ g c <$> m c`. -/
theorem ofStepMap {β : Type} (m : RAMCfg r → OracleComp (unifSpec + spec) β)
    (g : RAMCfg r → β → RAMCfg r) (hR : ∀ c, Pre c → InR lo hi c.pc) (ht : 1 ≤ t)
    (hpre : ∀ c instr, Pre c → p[c.pc]? = some instr →
      ramInstrPreCost w M instr c.data.regs ≤ t)
    (hstep : ∀ c, Pre c → ramStep w M p c = (fun v => RAMStep.next (g c v)) <$> m c)
    (hg : ∀ c, Pre c → ∀ v ∈ support (m c), c.time < (g c v).time ∧
      (g c v).time ≤ c.time + t ∧ ¬ InR lo hi (g c v).pc) :
    CodeSpec w M p lo hi Pre (fun c c' => ∃ v ∈ support (m c), c' = g c v) t
      (fun c => (fun v => some (g c v)) <$> m c) := by
  refine (ofStep (Post := fun c c' => ∃ v ∈ support (m c), c' = g c v) hR ht hpre ?_).congr_f ?_
  · intro c hc s hs
    rw [hstep c hc, support_map] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨h1, h2, h3⟩ := hg c hc v hv
    exact Or.inr ⟨_, rfl, h1, h2, h3, v, hv, rfl⟩
  · intro c hc
    rw [hstep c hc, map_eq_bind_pure_comp, bind_assoc, map_eq_bind_pure_comp]
    refine bind_congr_of_forall_mem_support _ (fun v hv => ?_)
    simp [stepK, (hg c hc v hv).1]

/-- **Single step, deterministic.** -/
theorem ofStepDet (next : RAMCfg r → RAMCfg r) (hR : ∀ c, Pre c → InR lo hi c.pc) (ht : 1 ≤ t)
    (hstep : ∀ c, Pre c → ramStep (spec := spec) w M p c = pure (RAMStep.next (next c)))
    (hg : ∀ c, Pre c → c.time < (next c).time ∧ (next c).time ≤ c.time + t ∧
      ¬ InR lo hi (next c).pc) :
    CodeSpec (spec := spec) w M p lo hi Pre (fun c c' => c' = next c) t
      (fun c => pure (some (next c))) := by
  have := ofStepMap (spec := spec) (w := w) (M := M)
    (fun _ => (pure () : OracleComp (unifSpec + spec) Unit))
    (fun c _ => next c) hR ht
    (fun c instr hc hp => by
      have hs : RAMStep.next (next c) ∈ support (ramStep (spec := spec) w M p c) := by
        rw [hstep c hc]; simp
      have h1 := ramInstrPreCost_le_of_next w M p hp hs
      have h2 := (hg c hc).2.1
      omega)
    (fun c hc => by rw [hstep c hc]; rfl) (fun c hc _ _ => hg c hc)
  refine (this.congr_f (fun c _ => by simp)).mono (fun _ h => h) ?_ le_rfl
  rintro c c' _ ⟨v, hv, rfl⟩; rfl

/-! ### Bridge to `ramRunWithin` -/

/-- **Top-level bridge.** From an entry `c` whose model never returns `none` with `c.time + t ≤ maxTime`,
`ramRunWithin` with `maxTime` and fuel `≥ t + K` is the model followed by any continuation `g` that
`ramRunWithin` realises with `maxTime` and fuel `≥ K` from every exit. -/
theorem ramRunWithin_eq (h : CodeSpec w M p lo hi Pre Post t f) {c : RAMCfg r} (hc : Pre c)
    (hnn : none ∉ support (f c)) {β : Type} (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) (maxTime K : Nat)
    (hmax : c.time + t ≤ maxTime)
    (hg : ∀ c', some c' ∈ support (f c) → ∀ F', K ≤ F' →
      φ <$> ramRunWithin w M p maxTime F' c' = g c')
    (F : Nat) (hF : t + K ≤ F) : φ <$> ramRunWithin w M p maxTime F c = obind (f c) g := by
  have hrun := h.run c hc (c.time + t) le_rfl
  rw [← hrun] at hnn hg ⊢
  exact ramRunWithin_runIn w M p lo hi (c.time + t) maxTime K hmax φ g c F (by omega) hnn hg

end CodeSpec

/-! ## Straight-line blocks -/

namespace BlockSpec

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}

/-- **Sequential composition** of adjacent blocks; times add. -/
theorem seq {la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB : RAMCfg r → RAMCfg r → Prop}
    {fA fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hA : BlockSpec w M p o la PreA PostA tA fA) (hB : BlockSpec w M p (o + la) lb PreB PostB tB fB)
    (hmid : ∀ c c', c.pc = o → PreA c → c'.pc = o + la → PostA c c' → PreB c') :
    BlockSpec w M p o (la + lb) PreA (fun c c'' => ∃ c', PostA c c' ∧ PostB c' c'') (tA + tB)
      (fun c => obind (fA c) fB) := by
  have hB' := hB.widen (lo := o) (hi := o + (la + lb)) ⟨by omega, by omega⟩
    (fun c c' _ hp => by simp only [InR]; omega)
  refine (CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hB' ?_).mono (fun _ h => h) ?_ le_rfl
  · rintro c c' ⟨hc, hA⟩ ⟨hc', hA'⟩; exact ⟨hc', hmid c c' hc hA hc' hA'⟩
  · rintro c c'' _ ⟨c', ⟨_, hA⟩, hc'', hB⟩; exact ⟨by omega, c', hA, hB⟩

/-- `blk` sits at offset `o` in `p`. -/
@[expose] def _root_.Computational.Proofs.WordRAM.RamLib.Spec.BlockAt (p : RAMProgram r) (o : Nat)
    (blk : RAMProgram r) : Prop :=
  ∀ i, i < blk.length → p[o + i]? = blk[i]?

end BlockSpec

theorem blockAt_append (p₁ blk p₂ : RAMProgram r) : BlockAt (p₁ ++ blk ++ p₂) p₁.length blk := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem BlockAt.left {p : RAMProgram r} {o : Nat} {b₁ b₂ : RAMProgram r}
    (h : BlockAt p o (b₁ ++ b₂)) : BlockAt p o b₁ := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem BlockAt.right {p : RAMProgram r} {o : Nat} {b₁ b₂ : RAMProgram r}
    (h : BlockAt p o (b₁ ++ b₂)) : BlockAt p (o + b₁.length) b₂ := by
  intro i hi
  rw [Nat.add_assoc, h _ (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem BlockAt.get {p : RAMProgram r} {o : Nat} {blk : RAMProgram r} (h : BlockAt p o blk)
    {i : Nat} (hi : i < blk.length) : p[o + i]? = some blk[i] := by
  rw [h i hi, List.getElem?_eq_getElem hi]

theorem BlockAt.singleton {p : RAMProgram r} {o : Nat} {ins : MainSecurity.RAMInstr r}
    (h : BlockAt p o [ins]) : p[o]? = some ins := by
  simpa using h 0 (by simp)

/-- **Embedding.** A block spec transfers between any two programs containing the same block at
the same offset (jump targets are absolute, so the offset is fixed). -/
theorem BlockSpec.transfer {w : Nat} {M : RAMMacros} {p p' : RAMProgram r} {o : Nat} {blk : RAMProgram r}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {t : Nat}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : BlockSpec w M p o blk.length Pre Post t f) (hp : BlockAt p o blk) (hp' : BlockAt p' o blk) :
    BlockSpec w M p' o blk.length Pre Post t f :=
  CodeSpec.congr_prog h (fun i h1 h2 => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [hp j (by omega), hp' j (by omega)])

/-- **Embedding into `p₁ ++ blk ++ p₂`.** -/
theorem BlockSpec.embed {w : Nat} {M : RAMMacros} {p : RAMProgram r} {blk p₁ p₂ : RAMProgram r}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {t : Nat}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : BlockSpec w M p p₁.length blk.length Pre Post t f) (hp : BlockAt p p₁.length blk) :
    BlockSpec w M (p₁ ++ blk ++ p₂) p₁.length blk.length Pre Post t f :=
  h.transfer hp (blockAt_append p₁ blk p₂)

end Computational.Proofs.WordRAM.RamLib.Spec
