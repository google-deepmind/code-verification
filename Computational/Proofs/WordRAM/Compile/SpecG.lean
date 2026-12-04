/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Compose  -- proof-setup: allow-public-import

/-!
# DSL → word-RAM compiler: the strengthened computation contract `CompOKG`

Untrusted. `CompOK` (v2.1) does not tie the values in the support of the block model `F c` to the
guarded wire semantics, and a `bind c k` template needs exactly that: the continuation `k` is only
specified (`compFitsW`) at values `x ∈ gsupp I A (wireEval c ρ)`. `CompOKG` strengthens the joint
conjunct to `FrameDiscipline … ∧ v ∈ gsupp I A (wireEval cm ρ)` (so the compiled code must fault on
answers outside `A`; the query template does it with an explicit guard block, `AGuardOK`), and
`CompOKG.toCompOK` recovers `CompOK`.

The block side is packaged as a *joint spec* `JSpec`: the RAM run of the block equals
`Option.map Prod.snd <$> F c`, and every `(v, c')` in the support of `F c` satisfies a joint
postcondition `D c v c'`. `JSpec.bind` composes a value-producing block with a block that depends on
the produced value (the model is `obind`), which is how every `Comp` template is assembled.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.SpecG

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_pure_none obind_congr
  mem_support_obind runIn runIn_sub runIn_out InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline EnvFitsW ValFitsW exprFitsW wireSpec wireEval AnsPred ansGuard guardRun wireEvalA
  gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW CompOK)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head)
open OracleComp OracleSpec

/-! ## 1. Option-bind algebra -/

section Obind

variable {ι : Type} {spec : OracleSpec ι} {α β γ : Type}

theorem map_obind (f : β → γ) (x : OracleComp spec (Option α)) (g : α → OracleComp spec (Option β)) :
    Option.map f <$> obind x g = obind x (fun a => Option.map f <$> g a) := by
  unfold obind
  rw [map_bind]
  congr 1; funext o; cases o <;> simp

theorem obind_map (f : α → β) (x : OracleComp spec (Option α)) (g : β → OracleComp spec (Option γ)) :
    obind (Option.map f <$> x) g = obind x (fun a => g (f a)) := by
  unfold obind
  rw [bind_map_left]
  congr 1; funext o; cases o <;> simp

theorem obind_pure_comp (f : α → β) (x : OracleComp spec (Option α)) :
    obind x (fun a => pure (some (f a))) = Option.map f <$> x := by
  unfold obind
  rw [map_eq_bind_pure_comp]
  congr 1; funext o; cases o <;> simp

end Obind

/-! ## 2. Joint block specs -/

/-- `c` with its program counter replaced. -/
@[expose] def atPc {r : Nat} (c : RAMCfg r) (o : Nat) : RAMCfg r := { c with pc := o }

@[simp] theorem atPc_data {r : Nat} (c : RAMCfg r) (o : Nat) : (atPc c o).data = c.data := rfl

theorem atPc_self {r : Nat} (c : RAMCfg r) {o : Nat} (h : c.pc = o) : atPc c o = c := by
  cases c; subst h; rfl

section JSpecSec

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- **Joint block spec.** Entered at `pc = o` under `Pre`, the block `[o, o + len)` of `p` runs
(within `t` steps, against any deadline) exactly as the model `Option.map Prod.snd <$> F c`, and every
`(v, c')` the model `F c` can return exits at `o + len` within `t` steps with the joint postcondition
`D c v c'`. -/
structure JSpec (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) {α : Type}
    (Pre : RAMCfg r → Prop) (D : RAMCfg r → α → RAMCfg r → Prop) (t : Nat)
    (F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))) : Prop where
  run : ∀ c, c.pc = o → Pre c → ∀ T, c.time + t ≤ T →
    runIn w M p o (o + len) T c = Option.map Prod.snd <$> F c
  post : ∀ c, c.pc = o → Pre c → ∀ v c', some (v, c') ∈ support (F c) →
    c'.pc = o + len ∧ c'.time ≤ c.time + t ∧ D c v c'

namespace JSpec

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len : Nat} {α β : Type}
  {Pre : RAMCfg r → Prop} {D : RAMCfg r → α → RAMCfg r → Prop} {t : Nat}
  {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}

/-- The block spec of a joint spec, with the existential postcondition. -/
theorem toBlockSpec (h : JSpec w M p o len Pre D t F) :
    BlockSpec (spec := spec) w M p o len Pre (fun c c' => ∃ v, some (v, c') ∈ support (F c) ∧ D c v c')
      t (fun c => Option.map Prod.snd <$> F c) where
  run c hc T hT := h.run c hc.1 hc.2 T hT
  post c hc c' hc' := by
    rw [support_map] at hc'
    obtain ⟨o', ho', he⟩ := hc'
    rcases o' with _ | ⟨v, c''⟩
    · cases he
    · cases he
      obtain ⟨h1, h2, h3⟩ := h.post c hc.1 hc.2 v c'' ho'
      exact ⟨⟨h1, v, ho', h3⟩, h2⟩

/-- Consequence rule. -/
theorem mono {Pre' : RAMCfg r → Prop} {D' : RAMCfg r → α → RAMCfg r → Prop} {t' : Nat}
    (h : JSpec w M p o len Pre D t F) (hPre : ∀ c, Pre' c → Pre c)
    (hD : ∀ c v c', Pre' c → D c v c' → D' c v c') (ht : t ≤ t') :
    JSpec w M p o len Pre' D' t' F where
  run c hpc hc T hT := h.run c hpc (hPre c hc) T (by omega)
  post c hpc hc v c' hv := by
    obtain ⟨h1, h2, h3⟩ := h.post c hpc (hPre c hc) v c' hv
    exact ⟨h1, by omega, hD c v c' hc h3⟩

/-- Consequence rule with a time bound that may use the precondition. -/
theorem mono' {Pre' : RAMCfg r → Prop} {D' : RAMCfg r → α → RAMCfg r → Prop} {t' : Nat}
    (h : JSpec w M p o len Pre D t F) (hPre : ∀ c, Pre' c → Pre c)
    (hD : ∀ c v c', Pre' c → D c v c' → D' c v c') (ht : ∀ c, Pre' c → t ≤ t') :
    JSpec w M p o len Pre' D' t' F where
  run c hpc hc T hT := h.run c hpc (hPre c hc) T (by have := ht c hc; omega)
  post c hpc hc v c' hv := by
    obtain ⟨h1, h2, h3⟩ := h.post c hpc (hPre c hc) v c' hv
    exact ⟨h1, by have := ht c hc; omega, hD c v c' hc h3⟩

/-- Replace the model by one agreeing on `Pre` (at the entry). -/
theorem congr_F {F' : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    (h : JSpec w M p o len Pre D t F) (hF : ∀ c, c.pc = o → Pre c → F c = F' c) :
    JSpec w M p o len Pre D t F' where
  run c hpc hc T hT := by rw [← hF c hpc hc]; exact h.run c hpc hc T hT
  post c hpc hc v c' hv := h.post c hpc hc v c' (by rw [hF c hpc hc]; exact hv)

/-- A vacuous joint spec. -/
theorem vacuous (hPre : ∀ c, ¬ Pre c) : JSpec w M p o len Pre D t F where
  run c _ hc := absurd hc (hPre c)
  post c _ hc := absurd hc (hPre c)

/-- **Deterministic joint spec** from a deterministic block spec: the value is `v`. -/
theorem ofDet (v : α) {P : RAMCfg r → RAMCfg r → Prop} (g : RAMCfg r → RAMCfg r)
    (h : BlockSpec (spec := spec) w M p o len Pre (fun c c' => c' = g c ∧ P c c') t
      (fun c => pure (some (g c)))) :
    JSpec (spec := spec) w M p o len Pre (fun c v' c' => v' = v ∧ c' = g c ∧ P c c') t
      (fun c => pure (some (v, g c))) where
  run c hpc hc T hT := by simpa using h.run c ⟨hpc, hc⟩ T hT
  post c hpc hc v' c' hv := by
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨⟨h1, -, h3⟩, h2⟩ := h.post c ⟨hpc, hc⟩ (g c) (by simp)
    exact ⟨h1, h2, rfl, rfl, h3⟩

/-- **Dependent sequencing.** Block `A` at `o` returns `(a, c₁)`; block `B a` at `o + la` (a
family indexed by the value) continues from `c₁`. The model is the `obind` of the two models. -/
theorem bind {la lb tA tB : Nat} {PreA : RAMCfg r → Prop} {DA : RAMCfg r → α → RAMCfg r → Prop}
    {FA : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {PreB : α → RAMCfg r → Prop} {DB : α → RAMCfg r → β → RAMCfg r → Prop}
    {FB : α → RAMCfg r → OracleComp (unifSpec + spec) (Option (β × RAMCfg r))}
    (hA : JSpec w M p o la PreA DA tA FA)
    (hB : ∀ a, JSpec w M p (o + la) lb (PreB a) (DB a) tB (FB a))
    (hmid : ∀ c a c₁, c.pc = o → PreA c → some (a, c₁) ∈ support (FA c) → DA c a c₁ → PreB a c₁) :
    JSpec w M p o (la + lb) PreA
      (fun c v c₂ => ∃ a c₁, some (a, c₁) ∈ support (FA c) ∧ DA c a c₁ ∧
        some (v, c₂) ∈ support (FB a c₁) ∧ DB a c₁ v c₂)
      (tA + tB) (fun c => obind (FA c) (fun ac => FB ac.1 ac.2)) where
  run c hpc hc T hT := by
    rw [runIn_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c,
      hA.run c hpc hc T (by omega), obind_map, map_obind]
    refine obind_congr _ (fun ac hac => ?_)
    obtain ⟨a, c₁⟩ := ac
    obtain ⟨h1, h2, h3⟩ := hA.post c hpc hc a c₁ hac
    have hB1 := (hB a).run c₁ h1 (hmid c a c₁ hpc hc hac h3) T (by omega)
    rw [runIn_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T ⟨by omega, by omega⟩ c₁,
      hB1, obind_map, ← obind_pure_comp]
    refine obind_congr _ (fun bc hbc => ?_)
    obtain ⟨b, c₂⟩ := bc
    obtain ⟨g1, -, -⟩ := (hB a).post c₁ h1 (hmid c a c₁ hpc hc hac h3) b c₂ hbc
    exact runIn_out w M p o (o + (la + lb)) T c₂ (by simp only [InR]; omega)
  post c hpc hc v c₂ hv := by
    obtain ⟨⟨a, c₁⟩, hac, hbc⟩ := mem_support_obind hv
    obtain ⟨h1, h2, h3⟩ := hA.post c hpc hc a c₁ hac
    obtain ⟨g1, g2, g3⟩ := (hB a).post c₁ h1 (hmid c a c₁ hpc hc hac h3) v c₂ hbc
    exact ⟨by omega, by omega, a, c₁, hac, h3, hbc, g3⟩

end JSpec

end JSpecSec

/-! ## 3. Guard algebra -/

section Guard

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I)

@[simp] theorem guardRun_pure {α : Type} (x : Option α) : guardRun I A (pure x) = pure x := by
  simp [guardRun]

theorem guardRun_obind {α β : Type} (x : OracleComp (unifSpec + wireSpec I) (Option α))
    (g : α → OracleComp (unifSpec + wireSpec I) (Option β)) :
    guardRun I A (obind x g) = obind (guardRun I A x) (fun a => guardRun I A (g a)) := by
  unfold guardRun obind
  simp only [simulateQ_bind, OptionT.run_bind, Option.elimM, bind_assoc, pure_bind]
  refine bind_congr (fun o => ?_)
  rcases o with _ | _ | a
  · simp
  · simp
  · simp

/-- Value projection through an `obind` whose continuation's value does not depend on the
configuration. -/
theorem map_fst_obind {α β γ : Type} {σ : Type} (x : OracleComp (unifSpec + wireSpec I) (Option (α × σ)))
    (G : α → σ → OracleComp (unifSpec + wireSpec I) (Option (β × γ)))
    (H : α → OracleComp (unifSpec + wireSpec I) (Option β))
    (hG : ∀ a s, Option.map Prod.fst <$> G a s = H a) :
    Option.map Prod.fst <$> obind x (fun as => G as.1 as.2) =
      obind (Option.map Prod.fst <$> x) H := by
  rw [map_obind, obind_map]
  simp only [hG]

theorem wireEvalA_ret {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) :
    wireEvalA I A (Comp.ret e : Comp O I Γ t) ρ = pure (some (e.eval ρ)) := by
  simp [wireEvalA, wireEval]

theorem wireEvalA_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (ρ : Env Γ) :
    wireEvalA I A (Comp.bind c k) ρ = obind (wireEvalA I A c ρ) (fun x => wireEvalA I A k (.cons x ρ)) := by
  simp only [wireEvalA, wireEval, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  refine bind_congr (fun o => ?_)
  rcases o with _ | x <;> simp

theorem gsupp_bind {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
    {ρ : Env Γ} {x : t.denote} {v : u.denote} (hx : x ∈ gsupp I A (wireEval c ρ))
    (hv : v ∈ gsupp I A (wireEval k (.cons x ρ))) : v ∈ gsupp I A (wireEval (Comp.bind c k) ρ) := by
  change some v ∈ support (wireEvalA I A (Comp.bind c k) ρ)
  rw [wireEvalA_bind]
  unfold obind
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hv⟩

theorem gsupp_ret {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
  change some (e.eval ρ) ∈ support (wireEvalA I A (Comp.ret e : Comp O I Γ t) ρ)
  simp [wireEvalA_ret]

end Guard

/-! ## 4. The strengthened contract -/

section CompG

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **Strengthened computation contract.** As `CompOK`, with the block side a joint spec at the
entry `pc = o`, and with every value the block model can return inside the guarded support of the
wire semantics. -/
@[expose] def CompOKG (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat) (cm : Comp O I Γ t)
    (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat),
  ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)),
    (∀ c, Option.map Prod.fst <$> guardRun I A (F c) = wireEvalA I A cm ρ) ∧
    JSpec (spec := wireSpec I) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c v c' => FrameDiscipline w enc t hb dst room (time ρ) c v c' ∧
        v ∈ gsupp I A (wireEval cm ρ))
      (time ρ) F

/-- The body of `CompOKG` at a fixed environment, frame base and named witness `F`:
`CompOKG … = ∀ ρ hb, ∃ F, CompOKGAt … ρ hb F` definitionally. Exposing lemmas `CompOKG_X_of`
conclude `CompOKGAt` for a named model, so downstream proofs can reason about the witness. -/
@[expose] def CompOKGAt (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat) (cm : Comp O I Γ t)
    (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) (ρ : Env Γ) (hb : Nat)
    (F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))) :
    Prop :=
  (∀ c, Option.map Prod.fst <$> guardRun I A (F c) = wireEvalA I A cm ρ) ∧
    JSpec (spec := wireSpec I) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c v c' => FrameDiscipline w enc t hb dst room (time ρ) c v c' ∧
        v ∈ gsupp I A (wireEval cm ρ))
      (time ρ) F

variable {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {p : RAMProgram numRegs}

/-- `CompOKG` implies `CompOK` (the model is re-based at `pc = o`; `FramePre`/`FrameDiscipline`
only read the data). -/
theorem CompOKG.toCompOK {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKG w M enc A p o len cm offs dst room time) :
    CompOK w M enc A p o len cm offs dst room time := by
  intro ρ hb
  obtain ⟨F, hF, hJ⟩ := h ρ hb
  refine ⟨fun c => F (atPc c o), fun c => hF _, fun c hc v c' hv =>
    (hJ.post (atPc c o) rfl hc v c' hv).2.2.1, ?_⟩
  refine (hJ.toBlockSpec.congr_f (fun c hc => by dsimp only; rw [atPc_self c hc.1])).mono (fun _ h => h) ?_ le_rfl
  rintro c c' ⟨hpc, -⟩ ⟨hpc', v, hv, hD, -⟩
  refine ⟨hpc', v, by dsimp only; rw [atPc_self c hpc]; exact hv, hD⟩

/-- Time monotonicity. -/
theorem CompOKG.mono_time {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time time' : Env Γ → Nat}
    (h : CompOKG w M enc A p o len cm offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompOKG w M enc A p o len cm offs dst room time' := by
  intro ρ hb
  obtain ⟨F, hF, hJ⟩ := h ρ hb
  refine ⟨F, hF, hJ.mono (fun c hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩) ?_ (ht ρ)⟩
  rintro c v c' - ⟨hd, hv⟩
  exact ⟨(Mid.ofDisc hd).discipline (ht ρ) hd.2.2.2.1, hv⟩

/-- **`ret e` template, named witness.** For an expression-block step function `g` (the witness of
`ExprOK` at `ρ, hb`), the deterministic model `fun c => pure (some (e.eval ρ, g c))` satisfies the
`CompOKG` body. -/
theorem CompOKG_ret_of {Γ : List (Ty S)} {t : Ty S} {o len : Nat} (e : Expr O Γ t) {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (ρ : Env Γ) (hb : Nat)
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hg : BlockSpec (spec := wireSpec I) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb dst room (time ρ) c (e.eval ρ) c')
      (time ρ) (fun c => pure (some (g c)))) :
    CompOKGAt w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time ρ hb
      (fun c => pure (some (e.eval ρ, g c))) := by
  refine ⟨fun c => by simp [wireEvalA_ret], ?_⟩
  refine (JSpec.ofDet (e.eval ρ) g hg).mono (fun c hc => ⟨hc.1, hc.2⟩) ?_ le_rfl
  rintro c v c' - ⟨rfl, rfl, -, hd⟩
  exact ⟨hd, gsupp_ret A e ρ⟩

/-- **`ret e` template.** The expression block is the computation block; time `tE`. -/
theorem CompOKG_ret {Γ : List (Ty S)} {t : Ty S} {o len : Nat} (e : Expr O Γ t) {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (h : ExprOK w M enc p o len e offs dst room time) :
    CompOKG w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time := by
  intro ρ hb
  obtain ⟨g, hg⟩ := h ρ hb (spec := wireSpec I)
  exact ⟨_, CompOKG_ret_of e ρ hb hg⟩

end CompG

/-! ## 5. Answer-guard blocks (for the `query` template) -/

section Guard2

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}

/-- Memory holds the words `ws` from address `a` on. -/
@[expose] def WordsAt (mem : Nat → Nat) (a : Nat) (ws : List Nat) : Prop :=
  ∀ k (hk : k < ws.length), mem (a + k) = ws[k]

/-- The query instruction's answer layout: register `outLen` holds the bit length, memory from
`regs out` holds the packed answer words, and the answer region fits the word size. -/
@[expose] def AnsBits (w : Nat) (out outLen : Fin numRegs) (c : RAMCfg numRegs) (bits : List Bool) : Prop :=
  c.data.regs outLen = bits.length ∧ WordsAt c.data.mem (c.data.regs out) (MainSecurity.packBits w bits) ∧
    Fits w (c.data.regs out + (MainSecurity.packBits w bits).length)

open Classical in
/-- **Answer-guard block.** A deterministic block at `[o, o + len)`, run right after the `query`
instruction on the raw wire answer, that faults iff the answer is outside `A`. Precondition: the
wire answer to `⟨g, x⟩` is laid out as `AnsBits`, and `qlen` holds the query's bit length. On
success it changes nothing observable to the surrounding template: same queries, same memory,
`fp`, `hp`, `out`, `outLen`, `qlen` kept. Time `tG` of the encoded answer length (in bits). -/
@[expose] def AGuardOK (w : Nat) (M : RAMMacros) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (p : RAMProgram numRegs) (o len : Nat) (qlen out outLen : Fin numRegs) (tG : Nat → Nat) : Prop :=
  ∀ (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
  ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len
      (fun c => AnsBits w out outLen c
          (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) ∧
        c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs out = c.data.regs out ∧ c'.data.regs outLen = c.data.regs outLen ∧
        c'.data.regs qlen = c.data.regs qlen)
      (tG (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length)
      (fun c => pure (if A g x y then some (gG c) else none))

end Guard2

end Computational.Proofs.WordRAM.Compile.SpecG
