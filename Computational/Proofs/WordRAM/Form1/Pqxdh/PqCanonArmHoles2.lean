/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

-- proof-setup: allow-public-import (`Arm1PhaseFacts`-style bundles, generic `Q_dom` lemmas)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ
-- proof-setup: allow-public-import (`compileRed2B`, `RedCode2` in statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim2

/-!
# Query-domain-guarded 2-stage canonical arm leaves (`PqCanonArmHoles2`, ADV)

Untrusted, proofs only. The 2-stage analogue of `PqCanonArmHolesQ`: builds the worst-case
per-phase leaves `Arm2PhaseLeaves` of `PqCanonKeyIndExec` for the compiled 2-stage transducer
`withKindFuels2 (compileRed2B B w E EC Rd rc) ksPre ksPost` (oracles `primSpec` via a
`WireIso (wireSpec J) primSpec`) from

* `Arm2PhaseFacts`: one `PhaseOKG` fact per compiled phase (`init`, `pre`, `chDone`, `res`,
  `post`, and `finish` after either `chDone` or the Stage-2 loop), relative to caller-chosen
  DSL-state invariants `Inv₁ / InvD / InvP / Inv₂` and DSL-reachability predicates
  `Reach₁ / ReachD / ReachP / Reach₂`, with the handle-pre relation being `TwoStage.PreRel`;
* `Arm2QFit`: `compQFit A Q_dom` for each phase, guarded exactly like the `PhaseOKG` facts;
* `Arm2RunFactsQ`: the `Q_dom`-guarded answer guard and, on `ShortAnsAt`-restricted compiled
  runs, runtime executed-query bounds against caller-chosen caps `qI` / `qCD` / `qRes` / `qF` /
  `qPreK kk` / `qPostK kk` (per executed kind; no whole-AST `Rd.*.queries` bound), touched-address
  and output-decodability facts.

The answer guard `A` is only required on `Q_dom` queries (as for `Auth`, where the unguarded
form fails on `.aeadEnc` with a huge plaintext); choosing `Q_dom := fun _ _ => True` recovers
the unguarded form.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec ramRunPhase stepFuel evalRAMPhase)
open _root_.SignalPqxdh (QueryBudget Setup primSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt pqPrimAnsBudget PrimAnsHonest
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2PhaseLeaves Arm2HonestLeaves canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (decodeOut_of_decode)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ (ramPhaseHaltsAt_of_phaseOKG_q_iso
  evalRAMPhase_honest_of_phaseOKG_q_iso)

variable {ιT κ : Type} {G : OracleSpec κ} {T : OracleSpec ιT}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  {S₀ : Sig} {O : Ops S₀} {J : Iface S₀ T}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {Cd : GameCodec S₀ G} {rIn ch rIn2 out : Ty S₀}

/-- The compiled 2-stage canonical transducer with per-kind handler fuels. -/
abbrev arm2T (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out) (rc : RedCode2)
    (ksPre ksPost : List ℕ) : TwoStageRAMTransducer :=
  withKindFuels2 (compileRed2B B w E EC Rd rc) ksPre ksPost

/-- **Bundled per-phase `PhaseOKG` facts of a compiled 2-stage canonical arm**, relative to
DSL-state invariants (`Inv₁` Stage 1, `InvD` after `chDone`, `InvP` paused, `Inv₂` Stage-2 post
loop) and DSL reachability predicates (`Reach₁ / ReachD / ReachP / Reach₂`). -/
structure Arm2PhaseFacts (b : QueryBudget) (w n nIO : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec T rIn.denote ch.denote rIn2.denote Unit Bool
      out.denote) (chOK : ch.denote → Prop) (B : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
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
  init : ∀ x, (wire.cIn₁.encode x).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).initP
      (arm2T B w E EC Rd rc ksPre ksPost).tInit (RAMSnapshot.empty numRegs) (wire.cIn₁.encode x)
      Rd.init (.cons x .nil : Env [rIn]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × Rd.σ.denote) =>
        Inv₁ b.q_total counts p.2 q.2)
  reachInit : ∀ x, (wire.cIn₁.encode x).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)), Reach₁ b.q_total counts v.2
  cd : ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
    (wire.cAOut.encode c).length ≤ n →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).chDoneP
      (arm2T B w E EC Rd rc ksPre ksPost).tCD snap (wire.cAOut.encode c)
      Rd.chDone (.cons s (.cons c .nil) : Env [Rd.σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c' : ch.denote) =>
        wire.cCh.decodeOut p.1 = c' ∧ InvD c p.2 s)
  reachCD : ∀ k rem s (c : Bool), (wire.cAOut.encode c).length ≤ n → Reach₁ k rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.chDone (.cons s (.cons c .nil))), chOK v ∧ ReachD c s
  done : ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂ : rIn2.denote,
    (wire.cIn₂.encode x₂).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).finishP
      (arm2T B w E EC Rd rc ksPre ksPost).tFin snap (wire.cAOut.encode c ++ wire.cIn₂.encode x₂)
      Rd.finish (.cons s (.cons c (.cons x₂ .nil)) : Env [Rd.σ, .bool, rIn2]) id
      (fun (_ : List Bool × RAMSnapshot numRegs) (_ : out.denote) => True)
  pre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).handlePreP
      (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPre
        (arm2T B w E EC Rd rc ksPre ksPost).tPreK wire.game t) snap (wire.game.encQ t)
      Rd.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
      (PreRel Rd t wire.game wire.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
        (InvP (Function.update rem kk (rem kk - 1)) t))
  reachPre : ∀ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → Reach₁ (k + 1) rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
      match v with
      | .inl (_, s') => Reach₁ k (Function.update rem kk (rem kk - 1)) s'
      | .inr (c, pv, s') => chOK c ∧ ReachP (Function.update rem kk (rem kk - 1)) t pv s'
  res : ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ x₂ : rIn2.denote,
    (wire.cIn₂.encode x₂).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).resumeP
      (arm2T B w E EC Rd rc ksPre ksPost).tRes snap (wire.cIn₂.encode x₂)
      Rd.resume (.cons s (.cons pv (.cons x₂ .nil)) : Env [Rd.σ, Rd.π, rIn2]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Cd.R.denote × Rd.σ.denote) =>
        Inv₂ x₂ b.q_total rem p.2 q.2)
  reachRes : ∀ rem t pv s, ReachP rem t pv s → ∀ x₂ : rIn2.denote,
    (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval Rd.resume (.cons s (.cons pv (.cons x₂ .nil)))),
      Reach₂ x₂ b.q_total rem v.2
  postFin : ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
    (wire.cAOut.encode c).length ≤ n →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).finishP
      (arm2T B w E EC Rd rc ksPre ksPost).tFin snap (wire.cAOut.encode c ++ wire.cIn₂.encode x₂)
      Rd.finish (.cons s (.cons c (.cons x₂ .nil)) : Env [Rd.σ, .bool, rIn2]) id
      (fun (_ : List Bool × RAMSnapshot numRegs) (_ : out.denote) => True)
  post : ∀ x₂ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → Inv₂ x₂ (k + 1) rem snap s →
    Reach₂ x₂ (k + 1) rem s →
    PhaseOKG w RAMMacros.none enc A (arm2T B w E EC Rd rc ksPre ksPost).handlePostP
      (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPost
        (arm2T B w E EC Rd rc ksPre ksPost).tPostK wire.game t) snap (wire.game.encQ t)
      Rd.handlePost (.cons s (.cons (Cd.qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Cd.R.denote × Rd.σ.denote) =>
        Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2)
  reachPost : ∀ x₂ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → Reach₂ x₂ (k + 1) rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
      Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) v.2

section Leaves

variable {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
  {wire : TwoStageWireSpec G primSpec primSpec T rIn.denote ch.denote rIn2.denote Unit Bool
    out.denote} {chOK : ch.denote → Prop} {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
  {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
  {Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out} {rc : RedCode2}
  {ksPre ksPost : List ℕ}

/-- **`Q_dom`-fit facts** of the compiled 2-stage phases, guarded exactly as the `PhaseOKG` facts
of `P`. -/
structure Arm2QFit (P : Arm2PhaseFacts b w n nIO counts wire chOK B enc A E EC Rd rc ksPre ksPost)
    (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop) : Prop where
  qInit : ∀ x, (wire.cIn₁.encode x).length ≤ nIO → compQFit A Q_dom Rd.init (.cons x .nil)
  qCD : ∀ k rem snap s, P.Inv₁ k rem snap s → P.Reach₁ k rem s → ∀ c : Bool,
    (wire.cAOut.encode c).length ≤ n → compQFit A Q_dom Rd.chDone (.cons s (.cons c .nil))
  qDone : ∀ c snap s, P.InvD c snap s → P.ReachD c s → ∀ x₂ : rIn2.denote,
    (wire.cIn₂.encode x₂).length ≤ nIO →
    compQFit A Q_dom Rd.finish (.cons s (.cons c (.cons x₂ .nil)))
  qPre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv₁ (k + 1) rem snap s →
    P.Reach₁ (k + 1) rem s → compQFit A Q_dom Rd.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  qRes : ∀ rem t snap pv s, P.InvP rem t snap pv s → P.ReachP rem t pv s →
    ∀ x₂ : rIn2.denote, (wire.cIn₂.encode x₂).length ≤ nIO →
    compQFit A Q_dom Rd.resume (.cons s (.cons pv (.cons x₂ .nil)))
  qPostFin : ∀ x₂ k rem snap s, P.Inv₂ x₂ k rem snap s → P.Reach₂ x₂ k rem s → ∀ c : Bool,
    (wire.cAOut.encode c).length ≤ n →
    compQFit A Q_dom Rd.finish (.cons s (.cons c (.cons x₂ .nil)))
  qPost : ∀ x₂ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv₂ x₂ (k + 1) rem snap s →
    P.Reach₂ x₂ (k + 1) rem s →
    compQFit A Q_dom Rd.handlePost (.cons s (.cons (Cd.qenc t) .nil))

/-- Run-side output predicate of the compiled handle-pre phase: a tagged challenge
(`true :: chBits`, decodable) or a re-encodable `G`-answer (`false :: resp`). -/
@[expose] def PreOut (wire : TwoStageWireSpec G primSpec primSpec T rIn.denote ch.denote
    rIn2.denote Unit Bool out.denote) (t : G.Domain) : List Bool → Prop
  | true :: chBits => ∃ c tail, wire.cCh.decode chBits = some (c, tail)
  | false :: respBits => respBits = BitCodec.encode (wire.game.decR t respBits)
  | [] => False

/-- **`Q_dom`-guarded worst-case run-side facts** relative to `P`: answer guard on `Q_dom`
queries, runtime per-phase, per-kind executed-query bounds, and touched addresses `< canonSpace` plus output
decodability / re-encodability on `ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ)`-restricted
compiled runs. -/
structure Arm2RunFactsQ (S : Setup) {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec T rIn.denote ch.denote rIn2.denote Unit Bool
      out.denote} {chOK : ch.denote → Prop} {B : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J} {E : ExtCode O}
    {EC : ExtCodeC O J} {Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out}
    {rc : RedCode2} {ksPre ksPost : List ℕ}
    (P : Arm2PhaseFacts b w n nIO counts wire chOK B enc A E EC Rd rc ksPre ksPost)
    (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop) (q_off qI qCD qRes qF : ℕ)
    (qPreK qPostK : Fin 2 → ℕ) (e : WireIso (wireSpec J) primSpec) : Prop where
  sa : ∀ g x y, Q_dom g x →
    ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ) ⟨g, x⟩ y →
    A g x y
  runI : ∀ x, (wire.cIn₁.encode x).length ≤ nIO →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).initP (arm2T B w E EC Rd rc ksPre ksPost).tInit
        (RAMSnapshot.empty numRegs) (wire.cIn₁.encode x)),
    ∀ out c, o = some (out, c) → c.queries ≤ qI ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ a tail, wire.cAIn.decode out = some (a, tail)
  runCD : ∀ k rem snap s, P.Inv₁ k rem snap s → P.Reach₁ k rem s →
    (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) → ∀ c₀ : Bool,
    (wire.cAOut.encode c₀).length ≤ n →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).chDoneP (arm2T B w E EC Rd rc ksPre ksPost).tCD snap
        (wire.cAOut.encode c₀)),
    ∀ out c, o = some (out, c) → c.queries ≤ qCD ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ c' tail, wire.cCh.decode out = some (c', tail)
  runDone : ∀ c₀ snap s, P.InvD c₀ snap s → P.ReachD c₀ s →
    (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    (wire.cAOut.encode c₀).length ≤ n → ∀ x₂ : rIn2.denote,
    (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).finishP (arm2T B w E EC Rd rc ksPre ksPost).tFin snap
        (wire.cAOut.encode c₀ ++ wire.cIn₂.encode x₂)),
    ∀ out c, o = some (out, c) → c.queries ≤ qF ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ o' tail, wire.cOut.decode out = some (o', tail)
  runPre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv₁ (k + 1) rem snap s →
    P.Reach₁ (k + 1) rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).handlePreP
        (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPre
          (arm2T B w E EC Rd rc ksPre ksPost).tPreK wire.game t) snap (wire.game.encQ t)),
    ∀ out c, o = some (out, c) → c.queries ≤ qPreK kk ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      PreOut wire t out
  runRes : ∀ rem t snap pv s, P.InvP rem t snap pv s → P.ReachP rem t pv s →
    (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    (wire.game.encQ t).length ≤ n →
    ∀ x₂ : rIn2.denote, (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).resumeP (arm2T B w E EC Rd rc ksPre ksPost).tRes snap
        (wire.cIn₂.encode x₂)),
    ∀ out c, o = some (out, c) → c.queries ≤ qRes ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      out = BitCodec.encode (wire.game.decR t out)
  runPostFin : ∀ x₂ k rem snap s, P.Inv₂ x₂ k rem snap s → P.Reach₂ x₂ k rem s →
    (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    (wire.cIn₂.encode x₂).length ≤ nIO → ∀ c₀ : Bool,
    (wire.cAOut.encode c₀).length ≤ n →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).finishP (arm2T B w E EC Rd rc ksPre ksPost).tFin snap
        (wire.cAOut.encode c₀ ++ wire.cIn₂.encode x₂)),
    ∀ out c, o = some (out, c) → c.queries ≤ qF ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ o' tail, wire.cOut.decode out = some (o', tail)
  runPost : ∀ x₂ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv₂ x₂ (k + 1) rem snap s →
    P.Reach₂ x₂ (k + 1) rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ o ∈ supportWhere
        (ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (arm2T B w E EC Rd rc ksPre ksPost).handlePostP
        (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPost
          (arm2T B w E EC Rd rc ksPre ksPost).tPostK wire.game t) snap (wire.game.encQ t)),
    ∀ out c, o = some (out, c) → c.queries ≤ qPostK kk ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      out = BitCodec.encode (wire.game.decR t out)

variable {S : Setup} {q_off : ℕ} {Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop}
  {e : WireIso (wireSpec J) primSpec} {qI qCD qRes qF : ℕ} {qPreK qPostK : Fin 2 → ℕ}

/-- **`Arm2PhaseLeaves` from bundled 2-stage phase facts + `Q_dom`-fit + `Q_dom`-guarded run
facts.** -/
@[expose] def Arm2PhaseFacts.toPhaseLeavesQ
    (P : Arm2PhaseFacts b w n nIO counts wire chOK B enc A E EC Rd rc ksPre ksPost)
    (QF : Arm2QFit P Q_dom) (R : Arm2RunFactsQ S P Q_dom q_off qI qCD qRes qF qPreK qPostK e) :
    Arm2PhaseLeaves S b w n nIO q_off counts qI qCD qRes qF qPreK qPostK wire
      (arm2T B w E EC Rd rc ksPre ksPost) chOK where
  Good₁ k rem snap := (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧ armGood P.Inv₁ P.Reach₁ k rem snap
  Done c snap := (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧
    (wire.cAOut.encode c).length ≤ n ∧ ∃ s, P.InvD c snap s ∧ P.ReachD c s
  Paused rem t snap := (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧
    (wire.game.encQ t).length ≤ n ∧ ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem t pv s
  Good₂ x₂ k rem snap := (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧
    (wire.cIn₂.encode x₂).length ≤ nIO ∧
    armGood (P.Inv₂ x₂) (P.Reach₂ x₂) k rem snap
  init x hx :=
    ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget _ _ _
      Rd.init _ id _ (P.init x hx) (QF.qInit x hx) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ a tail, wire.cAIn.decode out = some (a, tail))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runI x hx o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR => ⟨hX.1, hX.2, hX.1, v.2, hR, P.reachInit x hx v hv⟩)
  chDone k rem snap hG c₀ hc := by
    obtain ⟨hT, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget
      _ _ _ Rd.chDone _ id _ (P.cd k rem snap s hs hr c₀ hc) (QF.qCD k rem snap s hs hr c₀ hc) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ c' tail, wire.cCh.decode out = some (c', tail))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runCD k rem snap s hs hr hT c₀ hc o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR => by
        obtain ⟨c', tail, hd⟩ := hX.2
        have hreach := P.reachCD k rem s c₀ hc hr v hv
        have hv' : wire.cCh.decodeOut out = v := hR.1
        refine ⟨hX.1, ⟨c', tail, hd, ?_⟩, hX.1, hc, s, hR.2, hreach.2⟩
        rw [← decodeOut_of_decode wire.cCh hd, hv']
        exact hreach.1)
  done c₀ snap hD x₂ hx₂ := by
    obtain ⟨hT, hc, s, hs, hr⟩ := hD
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget
      _ _ _ Rd.finish _ id _ (P.done c₀ snap s hs hr x₂ hx₂) (QF.qDone c₀ snap s hs hr x₂ hx₂) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ o' tail, wire.cOut.decode out = some (o', tail))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runDone c₀ snap s hs hr hT hc x₂ hx₂ o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun _ _ _ hX _ _ => hX)
  pre k rem snap hG t kk hkind hrem hq := by
    obtain ⟨hT, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget
      _ _ _ Rd.handlePre _ id _ (P.pre k rem snap s t kk hkind hrem hq hs hr)
      (QF.qPre k rem snap s t kk hkind hrem hq hs hr) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧ PreOut wire t out)
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runPre k rem snap s t kk hkind hrem hq hs hr hT o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR => by
        have hreach := P.reachPre k rem s t kk hkind hrem hq hr v hv
        refine ⟨hX.1, ?_⟩
        obtain ⟨hT', hpo⟩ := hX
        rcases v with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hout, -, hinv⟩ := hR
          have hout' : out = false :: resp := hout
          subst hout'
          exact ⟨hpo, hT', s', hinv, hreach⟩
        · obtain ⟨chBits, hout, hdec, hinv⟩ := hR
          have hout' : out = true :: chBits := hout
          subst hout'
          obtain ⟨c', tail, hd⟩ := hpo
          refine ⟨⟨c', tail, hd, ?_⟩, hT', hq, pv, s', hinv, hreach.2⟩
          rw [← decodeOut_of_decode wire.cCh hd, hdec]
          exact hreach.1)
  res rem t snap hP x₂ hx₂ := by
    obtain ⟨hT, hq, pv, s, hs, hr⟩ := hP
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget
      _ _ _ Rd.resume _ id _ (P.res rem t snap pv s hs hr x₂ hx₂)
      (QF.qRes rem t snap pv s hs hr x₂ hx₂) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          out = BitCodec.encode (wire.game.decR t out))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runRes rem t snap pv s hs hr hT hq x₂ hx₂
          o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR =>
        ⟨hX.1, hX.2, hX.1, hx₂, v.2, hR, P.reachRes rem t pv s hr x₂ hx₂ v hv⟩)
  postFin x₂ k rem snap hG c₀ hc := by
    obtain ⟨hT, hx₂, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget
      _ _ _ Rd.finish _ id _ (P.postFin x₂ k rem snap s hs hr c₀ hc)
      (QF.qPostFin x₂ k rem snap s hs hr c₀ hc) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ o' tail, wire.cOut.decode out = some (o', tail))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runPostFin x₂ k rem snap s hs hr hT hx₂ c₀ hc o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun _ _ _ hX _ _ => hX)
  postStep x₂ k rem snap hG t kk hkind hrem hq := by
    obtain ⟨hT, hx₂, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ pqPrimAnsBudget
      _ _ _ Rd.handlePost _ id _ (P.post x₂ k rem snap s t kk hkind hrem hq hs hr)
      (QF.qPost x₂ k rem snap s t kk hkind hrem hq hs hr) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          out = BitCodec.encode (wire.game.decR t out))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runPost x₂ k rem snap s t kk hkind hrem hq hs hr hT hx₂
          o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR =>
        ⟨hX.1, hX.2, hX.1, hx₂, v.2, hR, P.reachPost x₂ k rem s t kk hkind hrem hq hr v hv⟩)

/-- **`Q_dom`-guarded honest-run side facts** relative to `P`: honest inputs fit `nIO`, pulled-back
honest `primSpec` answers satisfy `A` on `Q_dom` queries, and honest handler / resume outputs are
re-encodable and fit `n`. -/
structure Arm2HonestFactsQ {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec T rIn.denote ch.denote rIn2.denote Unit Bool
      out.denote} {chOK : ch.denote → Prop} {B : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J} {E : ExtCode O}
    {EC : ExtCodeC O J} {Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out}
    {rc : RedCode2} {ksPre ksPost : List ℕ}
    (P : Arm2PhaseFacts b w n nIO counts wire chOK B enc A E EC Rd rc ksPre ksPost)
    (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop) (honestIn₁ : rIn.denote → Prop)
    (honestIn₂ : ch.denote → rIn2.denote → Prop) (e : WireIso (wireSpec J) primSpec) : Prop where
  honIn₁ : ∀ x, honestIn₁ x → (wire.cIn₁.encode x).length ≤ nIO
  honIn₂ : ∀ c x₂, honestIn₂ c x₂ → (wire.cIn₂.encode x₂).length ≤ nIO
  ha : ∀ g x (a' : primSpec.Range (e.toQ ⟨g, x⟩)), Q_dom g x →
    PrimAnsHonest (e.toQ ⟨g, x⟩) a' → A g x (e.ansBack ⟨g, x⟩ a')
  honPre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv₁ (k + 1) rem snap s →
    P.Reach₁ (k + 1) rem s →
    ∀ p ∈ supportHonest PrimAnsHonest (evalRAMPhase (spec := primSpec) w RAMMacros.none
      (arm2T B w E EC Rd rc ksPre ksPost).handlePreP
      (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPre
        (arm2T B w E EC Rd rc ksPre ksPost).tPreK wire.game t) snap (wire.game.encQ t)),
    match p.1 with
    | false :: respBits =>
        respBits = BitCodec.encode (wire.game.decR t respBits) ∧ respBits.length ≤ n
    | _ => True
  honRes : ∀ rem t snap pv s, P.InvP rem t snap pv s → P.ReachP rem t pv s →
    ∀ c x₂, chOK c → honestIn₂ c x₂ →
    ∀ p ∈ supportHonest PrimAnsHonest (evalRAMPhase (spec := primSpec) w RAMMacros.none
      (arm2T B w E EC Rd rc ksPre ksPost).resumeP (arm2T B w E EC Rd rc ksPre ksPost).tRes snap
      (wire.cIn₂.encode x₂)),
    p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n
  honPost : ∀ x₂ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv₂ x₂ (k + 1) rem snap s →
    P.Reach₂ x₂ (k + 1) rem s →
    ∀ p ∈ supportHonest PrimAnsHonest (evalRAMPhase (spec := primSpec) w RAMMacros.none
      (arm2T B w E EC Rd rc ksPre ksPost).handlePostP
      (stepFuel w (arm2T B w E EC Rd rc ksPre ksPost).tPost
        (arm2T B w E EC Rd rc ksPre ksPost).tPostK wire.game t) snap (wire.game.encQ t)),
    p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n

/-- **`Arm2HonestLeaves` from bundled 2-stage phase facts + `Q_dom`-fit + `Q_dom`-guarded honest
facts** (`H₁ := armGood Inv₁ Reach₁`, `HP rem c t := chOK c ∧ paused`, and
`H₂ k rem snap := ∃ x₂` fitting `nIO` with `armGood (Inv₂ x₂) (Reach₂ x₂) k rem snap`). -/
@[expose] def Arm2PhaseFacts.toHonestLeavesQ {honestIn₁ : rIn.denote → Prop}
    {honestIn₂ : ch.denote → rIn2.denote → Prop}
    (P : Arm2PhaseFacts b w n nIO counts wire chOK B enc A E EC Rd rc ksPre ksPost)
    (QF : Arm2QFit P Q_dom) (H : Arm2HonestFactsQ P Q_dom honestIn₁ honestIn₂ e) :
    Arm2HonestLeaves b w n counts honestIn₁ honestIn₂ wire (arm2T B w E EC Rd rc ksPre ksPost)
      chOK where
  H₁ := armGood P.Inv₁ P.Reach₁
  HP rem c t snap := chOK c ∧ ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem t pv s
  H₂ k rem snap := ∃ x₂ : rIn2.denote, (wire.cIn₂.encode x₂).length ≤ nIO ∧
    armGood (P.Inv₂ x₂) (P.Reach₂ x₂) k rem snap
  init x hx p₀ hp₀ :=
    evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ Rd.init _ id _
      (P.init x (H.honIn₁ x hx)) (QF.qInit x (H.honIn₁ x hx)) PrimAnsHonest H.ha
      (fun _ snap' => armGood P.Inv₁ P.Reach₁ b.q_total counts snap')
      (fun _ _ v hv hR => ⟨v.2, hR, P.reachInit x (H.honIn₁ x hx) v hv⟩) p₀ hp₀
  chDone k rem snap hG c₀ hc p hp := by
    obtain ⟨s, hs, hr⟩ := hG
    exact evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ Rd.chDone _
      id _ (P.cd k rem snap s hs hr c₀ hc) (QF.qCD k rem snap s hs hr c₀ hc) PrimAnsHonest H.ha
      (fun out _ => chOK (wire.cCh.decodeOut out))
      (fun out _ v hv hR => by
        have hv' : wire.cCh.decodeOut out = v := hR.1
        rw [hv']
        exact (P.reachCD k rem s c₀ hc hr v hv).1) p hp
  pre k rem snap hG t kk hkind hrem hq p hp := by
    obtain ⟨s, hs, hr⟩ := hG
    have h1 := evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _
      Rd.handlePre _ id _ (P.pre k rem snap s t kk hkind hrem hq hs hr)
      (QF.qPre k rem snap s t kk hkind hrem hq hs hr) PrimAnsHonest H.ha
      (fun out snap' => match out with
        | true :: chBits => chOK (wire.cCh.decodeOut chBits) ∧
            ∃ pv s', P.InvP (Function.update rem kk (rem kk - 1)) t snap' pv s' ∧
              P.ReachP (Function.update rem kk (rem kk - 1)) t pv s'
        | false :: _ => armGood P.Inv₁ P.Reach₁ k (Function.update rem kk (rem kk - 1)) snap'
        | [] => False)
      (fun out snap' v hv hR => by
        have hreach := P.reachPre k rem s t kk hkind hrem hq hr v hv
        rcases v with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hout, -, hinv⟩ := hR
          have hout' : out = false :: resp := hout
          subst hout'
          exact ⟨s', hinv, hreach⟩
        · obtain ⟨chBits, hout, hdec, hinv⟩ := hR
          have hout' : out = true :: chBits := hout
          subst hout'
          refine ⟨?_, pv, s', hinv, hreach.2⟩
          rw [hdec]
          exact hreach.1) p hp
    have h2 := H.honPre k rem snap s t kk hkind hrem hq hs hr p hp
    obtain ⟨out, snap'⟩ := p
    rcases out with _ | ⟨_ | _, bs⟩
    · exact h1.elim
    · exact ⟨h2.1, h2.2, h1⟩
    · exact ⟨h1.1, h1.1, h1.2⟩
  res rem c t snap hP x₂ hx₂ p hp := by
    obtain ⟨hc, pv, s, hs, hr⟩ := hP
    have hfit := H.honIn₂ c x₂ hx₂
    have h1 := evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _
      Rd.resume _ id _ (P.res rem t snap pv s hs hr x₂ hfit) (QF.qRes rem t snap pv s hs hr x₂ hfit)
      PrimAnsHonest H.ha
      (fun _ snap' => armGood (P.Inv₂ x₂) (P.Reach₂ x₂) b.q_total rem snap')
      (fun _ _ v hv hR => ⟨v.2, hR, P.reachRes rem t pv s hr x₂ hfit v hv⟩) p hp
    obtain ⟨h2, h3⟩ := H.honRes rem t snap pv s hs hr c x₂ hc hx₂ p hp
    exact ⟨h2, h3, x₂, hfit, h1⟩
  postStep k rem snap hG t kk hkind hrem hq p hp := by
    obtain ⟨x₂, hfit, s, hs, hr⟩ := hG
    have h1 := evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _
      Rd.handlePost _ id _ (P.post x₂ k rem snap s t kk hkind hrem hq hs hr)
      (QF.qPost x₂ k rem snap s t kk hkind hrem hq hs hr) PrimAnsHonest H.ha
      (fun _ snap' => armGood (P.Inv₂ x₂) (P.Reach₂ x₂) k (Function.update rem kk (rem kk - 1)) snap')
      (fun _ _ v hv hR => ⟨v.2, hR, P.reachPost x₂ k rem s t kk hkind hrem hq hr v hv⟩) p hp
    obtain ⟨h2, h3⟩ := H.honPost x₂ k rem snap s t kk hkind hrem hq hs hr p hp
    exact ⟨h2, h3, x₂, hfit, h1⟩

end Leaves

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
