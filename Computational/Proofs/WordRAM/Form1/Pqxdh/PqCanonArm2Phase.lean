/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compileRed2B`, `RedHoles2NYB`, `ReachOK2QY`, `RedCode2` in statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim2
-- proof-setup: allow-public-import (`withKindFuels2`, `phaseOKG_mono` in statements/proofs)
public import Computational.Proofs.WordRAM.Form1.KindFuel

/-!
# Generic 2-stage arm phase bridge (`PqCanonArm2Phase`, C3B)

Untrusted, proofs only. Turns the **simulation-side** obligations of a compiled 2-stage
canonical arm (the per-phase `PhaseOKG` facts and DSL reachability used by
`KernelSimCompile.kernelSim2_withKindFuels2_holes` / `AuthKernelSim.CompiledSim2Q`) into the
**run-side** per-phase bundle `Arm2PhaseFactsW`, field-for-field the shape of ADV's
`PqCanonArmHoles2.Arm2PhaseFacts` (with `b.q_total` abstracted to `q` and the wire spec taken at
`wireSpec I`; the codec projections of `wire.withBridges _ _` reduce to those of `wire`, so each
field converts by `exact`).

The only re-indexing is from the simulation's single remaining-fuel counter `k` to the run-side
`(k, rem)` pair: `rem` is ignored, and `k ≤ q` is carried in the invariants (so that a pre/post
step at `k + 1` gives the simulation guard `k < q`). The game-query guard `Q_in` and the Stage-2
input guard `YOK` are discharged from the run-side length guards via `hQ` / `hY`.

* `phaseOKG_map_id`, `preRel_mono`: `PhaseOKG` result-map elimination and `PreRel` monotonicity.
* `Arm2PhaseFactsW`: the run-side bundle.
* `arm2PhaseFactsW_of_phases`: the bridge from phase-form hypotheses.
* `arm2Phases_of_redHoles2NYB`: the init/cd/res/fin phase facts from `RedHoles2NYB`.
* `arm2PhaseFactsW_of_redHoles2NYB`: the bridge from `RedHoles2NYB` (+ `hpre` / `hpost`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot TwoStageRAMTransducer TwoStageWireSpec
  stepFuel)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_of_genOKC
  desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB ReachOK2QY)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2 phaseOKG_mono)

/-! ## 1. Generic `PhaseOKG` / `PreRel` helpers -/

section Helpers

variable {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- `PhaseOKG` with a result map `m` is `PhaseOKG` at `id` with the relation pulled back
along `m` (definitional). -/
theorem phaseOKG_map_id {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel) :
    PhaseOKG w M enc A p fuel snap bs cm ρ id (fun out v => Rel out (m v)) := h

/-- Monotonicity of `PhaseOKG` in the postcondition relation. -/
theorem phaseOKG_rel_mono {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (hRel : ∀ out b, Rel₁ out b → Rel₂ out b)
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₁) :
    PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  refine ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, fun v c' hpc hFD hv => ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := hsuf v c' hpc hFD hv
  exact ⟨s1, s2, s3, hRel _ _ s4⟩

end Helpers

section PreRelMono

variable {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Monotonicity of `TwoStage.PreRel` in its two invariants. -/
theorem preRel_mono {r : ℕ} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (t : κ) (game : _root_.MainSecurity.GameWireCodec G)
    (cCh : _root_.MainSecurity.WireCodec ch.denote)
    {Inv₁ Inv₁' : RAMSnapshot r → R.σ.denote → Prop}
    {InvP InvP' : RAMSnapshot r → R.π.denote → R.σ.denote → Prop}
    (h₁ : ∀ snap s, Inv₁ snap s → Inv₁' snap s)
    (hP : ∀ snap pv s, InvP snap pv s → InvP' snap pv s)
    (p : List Bool × RAMSnapshot r)
    (o : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote))
    (h : PreRel R t game cCh Inv₁ InvP p o) : PreRel R t game cCh Inv₁' InvP' p o := by
  rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, h1, h2, h3⟩ := h
    exact ⟨resp, h1, h2, h₁ _ _ h3⟩
  · obtain ⟨chBits, h1, h2, h3⟩ := h
    exact ⟨chBits, h1, h2, hP _ _ _ h3⟩

end PreRelMono

/-! ## 2. The run-side bundle and the bridge -/

section Bridge

variable {S₀ : Sig} {O : Ops S₀} {ιT : Type} {T : OracleSpec ιT} {J : Iface S₀ T}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn ch rIn2 out : Ty S₀}

/-- The compiled 2-stage canonical transducer with per-kind handler fuels (same as ADV's
`PqCanonArmHoles2.arm2T`). -/
abbrev arm2T (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out) (rc : RedCode2)
    (ksPre ksPost : List ℕ) : TwoStageRAMTransducer :=
  withKindFuels2 (compileRed2B B w E EC Rd rc) ksPre ksPost

/-- **Run-side per-phase bundle of a compiled 2-stage canonical arm.** Field-for-field ADV's
`PqCanonArmHoles2.Arm2PhaseFacts` with `b.q_total` abstracted to `q` and the wire spec taken
at `wireSpec J` (instantiate `ws := wire.withBridges _ _`; codec projections agree by `rfl`). -/
structure Arm2PhaseFactsW (q w n nIO : ℕ) (counts : Fin 2 → ℕ)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T rIn.denote ch.denote rIn2.denote Unit
      Bool out.denote) (chOK : ch.denote → Prop) (B : ℕ)
    (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out) (rc : RedCode2)
    (ksPre ksPost : List ℕ) where
  Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop
  Reach₁ : ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop
  InvD : Bool → RAMSnapshot numRegs → Rd.σ.denote → Prop
  ReachD : Bool → Rd.σ.denote → Prop
  InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → Rd.π.denote → Rd.σ.denote → Prop
  ReachP : (Fin 2 → ℕ) → G.Domain → Rd.π.denote → Rd.σ.denote → Prop
  Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop
  Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop
  init : ∀ x, (ws.cIn₁.encode x).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).initP
      (arm2T B w E EC Rd rc ksPre ksPost).tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
      Rd.init (.cons x .nil : Env [rIn]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × Rd.σ.denote) =>
        Inv₁ q counts p.2 r.2)
  reachInit : ∀ x, (ws.cIn₁.encode x).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)), Reach₁ q counts v.2
  cd : ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
    (ws.cAOut.encode c).length ≤ n →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).chDoneP
      (arm2T B w E EC Rd rc ksPre ksPost).tCD snap (ws.cAOut.encode c)
      Rd.chDone (.cons s (.cons c .nil) : Env [Rd.σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c' : ch.denote) =>
        ws.cCh.decodeOut p.1 = c' ∧ InvD c p.2 s)
  reachCD : ∀ k rem s (c : Bool), (ws.cAOut.encode c).length ≤ n → Reach₁ k rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.chDone (.cons s (.cons c .nil))), chOK v ∧ ReachD c s
  done : ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂ : rIn2.denote,
    (ws.cIn₂.encode x₂).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).finishP
      (arm2T B w E EC Rd rc ksPre ksPost).tFin snap (ws.cAOut.encode c ++ ws.cIn₂.encode x₂)
      Rd.finish (.cons s (.cons c (.cons x₂ .nil)) : Env [Rd.σ, .bool, rIn2]) id
      (fun (_ : List Bool × RAMSnapshot numRegs) (_ : out.denote) => True)
  pre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), ws.game.kind t = kk.val →
    0 < rem kk → (ws.game.encQ t).length ≤ n → Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).handlePreP
      (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPre
        (arm2T B w E EC Rd rc ksPre ksPost).tPreK ws.game t) snap (ws.game.encQ t)
      Rd.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
      (PreRel Rd t ws.game ws.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
        (InvP (Function.update rem kk (rem kk - 1)) t))
  reachPre : ∀ k rem s (t : G.Domain) (kk : Fin 2), ws.game.kind t = kk.val →
    0 < rem kk → (ws.game.encQ t).length ≤ n → Reach₁ (k + 1) rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
      match v with
      | .inl (_, s') => Reach₁ k (Function.update rem kk (rem kk - 1)) s'
      | .inr (c, pv, s') => chOK c ∧ ReachP (Function.update rem kk (rem kk - 1)) t pv s'
  res : ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ x₂ : rIn2.denote,
    (ws.cIn₂.encode x₂).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).resumeP
      (arm2T B w E EC Rd rc ksPre ksPost).tRes snap (ws.cIn₂.encode x₂)
      Rd.resume (.cons s (.cons pv (.cons x₂ .nil)) : Env [Rd.σ, Rd.π, rIn2]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (r : Cd.R.denote × Rd.σ.denote) =>
        Inv₂ x₂ q rem p.2 r.2)
  reachRes : ∀ rem t pv s, ReachP rem t pv s → ∀ x₂ : rIn2.denote,
    (ws.cIn₂.encode x₂).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval Rd.resume (.cons s (.cons pv (.cons x₂ .nil)))),
      Reach₂ x₂ q rem v.2
  postFin : ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
    (ws.cAOut.encode c).length ≤ n →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).finishP
      (arm2T B w E EC Rd rc ksPre ksPost).tFin snap (ws.cAOut.encode c ++ ws.cIn₂.encode x₂)
      Rd.finish (.cons s (.cons c (.cons x₂ .nil)) : Env [Rd.σ, .bool, rIn2]) id
      (fun (_ : List Bool × RAMSnapshot numRegs) (_ : out.denote) => True)
  post : ∀ x₂ k rem snap s (t : G.Domain) (kk : Fin 2), ws.game.kind t = kk.val →
    0 < rem kk → (ws.game.encQ t).length ≤ n → Inv₂ x₂ (k + 1) rem snap s →
    Reach₂ x₂ (k + 1) rem s →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).handlePostP
      (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPost
        (arm2T B w E EC Rd rc ksPre ksPost).tPostK ws.game t) snap (ws.game.encQ t)
      Rd.handlePost (.cons s (.cons (Cd.qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (r : Cd.R.denote × Rd.σ.denote) =>
        Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 r.2)
  reachPost : ∀ x₂ k rem s (t : G.Domain) (kk : Fin 2), ws.game.kind t = kk.val →
    0 < rem kk → (ws.game.encQ t).length ≤ n → Reach₂ x₂ (k + 1) rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
      Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) v.2

variable {q w n nIO B : ℕ}
  {ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T rIn.denote ch.denote rIn2.denote Unit
    Bool out.denote} {chOK : ch.denote → Prop}
  {enc : (b : S₀.Base) → S₀.den b → List Bool}
  {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
  {Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out} {rc : RedCode2}
  {ksPre ksPost : List ℕ} {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}

end Bridge

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
