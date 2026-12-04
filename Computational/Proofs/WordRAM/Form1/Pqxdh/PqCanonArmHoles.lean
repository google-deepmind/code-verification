/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Arm1PhaseLeaves`, `Arm1HonestLeaves`, `canonSpace` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
-- proof-setup: allow-public-import (`PhaseOKG`, `WireIso`, `gsupp` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf
-- proof-setup: allow-public-import (`withKindFuels` in statements)
public import Computational.Proofs.WordRAM.Form1.KindFuel

/-!
# 1-stage canonical arm leaves from compiler holes (`PqCanonArmHoles`, ADV)

Untrusted, proofs only. Builds the worst-case per-phase leaves `PqCanonKeyIndExec.Arm1PhaseLeaves`
of a 1-stage canonical arm compiled as `withKindFuels (compileRedB B w E EC Rd rc) ks` from:

* the per-phase compiler facts only: `PhaseOKG` of the init phase (`hInit`), of the handle phase
  (`hstep`) and of the finish phase (`hFin`), plus the reachability closure `hReachInit` /
  `hReachStep`. No `RedHolesRB` is assumed (in particular not its `q_total`-indexed `dsStep` /
  `xStep` / `fitsStep`, which overflow at `w = 64`), so the builder is agnostic to the hole form
  used for the kernel simulation;
* a `WireTransport.WireIso (wireSpec J) W` (e.g. `(B.reSamp f).wireIso`) relating the compiled
  `ReductionDsl` wire to the trusted challenger wire `W`;
* `hSA`: every `ShortAnsAt W ansW` answer, pulled back, lies in the compiler answer guard `A`;
* per-phase run-side facts on `ansW`-bounded runs (`hRunI` / `hRunS` / `hRunF`): executed queries
  `≤ qI` / `≤ qK kk` / `≤ qF` (caller-chosen per-phase, per-kind caps), touched cells `≤`/`<` `canonSpace`, and output decodability /
  re-encodability (none of which `PhaseOKG` tracks).

Every hypothesis carries exactly the guards of the leaf it feeds (`≤ nIO` inputs; kind-`kk` query
with `0 < rem kk` and `≤ n` bits; `≤ n`-bit `c₀`), over invariants `Inv` / `Reach` indexed by the
remaining total **and per-kind** counts `rem`, so e.g. an arm with `counts = ![0, q]` never needs
`Inv` at kind-0 states. The snapshot invariant is
`armGood Inv Reach k rem snap := ∃ s, Inv k rem snap s ∧ Reach k rem s`.

`arm1HonestLeaves_of_phases` builds the matching `Arm1HonestLeaves` from the same phase facts.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMSnapshot ShortAnsAt
  TargetWireBridge TransducerWireSpec ramRunPhase stepFuel supportAnsAt evalRAMPhase)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1PhaseLeaves Arm1HonestLeaves
  canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (ramPhaseHaltsAt_of_phaseOKG_iso
  evalRAMPhase_honest_of_phaseOKG_iso)

/-- The canonical arm snapshot invariant: some reduction state `s` with `Inv k rem snap s` and
`Reach k rem s` (both indexed by the remaining total and per-kind query counts). -/
@[expose] def armGood {σ : Type} (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → σ → Prop)
    (Reach : ℕ → (Fin 2 → ℕ) → σ → Prop) (k : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot numRegs) : Prop :=
  ∃ s, Inv k rem snap s ∧ Reach k rem s

section Arm1

variable {ι ιW ιT : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
  [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {S₀ : Sig} {O : Ops S₀} {J : Iface S₀ T}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {Cd : GameCodec S₀ G} {rIn out : Ty S₀}

/-- **`Arm1PhaseLeaves` from per-phase compiler facts** for
`R = withKindFuels (compileRedB B w E EC Rd rc) ks` over `W`. Every hypothesis is guarded exactly
as the corresponding leaf: `hInit` / `hReachInit` / `hRunI` on `≤ nIO` inputs; `hstep` /
`hReachStep` / `hRunS` on a kind-`kk` query with `0 < rem kk` and `≤ n` bits from an
`Inv (k+1) rem` / `Reach (k+1) rem` state; `hFin` / `hRunF` on `≤ n`-bit `c₀` from an
`Inv k rem` / `Reach k rem` state. -/
@[expose] def arm1PhaseLeaves_of_phases (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ)
    (counts : Fin 2 → ℕ) (qI : ℕ) (qK : Fin 2 → ℕ) (qF : ℕ) (ansW : W.Domain → ℕ)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (br : TargetWireBridge (wireSpec J) T) (e : WireIso (wireSpec J) W)
    {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {E : ExtCode O} {EC : ExtCodeC O J}
    (Rd : CostedReduction O J G Cd rIn .unit .bool out) (rc : RedCode) (ks : List ℕ)
    (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (Reach : ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop)
    (hInit : ∀ x, (wire.cIn.encode x).length ≤ nIO →
      PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).initP
        (compileRedB B w E EC Rd rc).tInit (RAMSnapshot.empty numRegs) (wire.cIn.encode x) Rd.init
        (.cons x .nil : Env [rIn]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × Rd.σ.denote) =>
          (wire.withBridge br).cAIn.decodeOut p.1 = q.1 ∧ Inv b.q_total counts p.2 q.2))
    (hReachInit : ∀ x, (wire.cIn.encode x).length ≤ nIO →
      ∀ v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)), Reach b.q_total counts v.2)
    (hstep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
      0 < rem kk → (wire.game.encQ t).length ≤ n → Inv (k + 1) rem snap s → Reach (k + 1) rem s →
      PhaseOKG w RAMMacros.none enc A (compilePhase w E EC rc.step Rd.handle)
        (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)
        Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × Rd.σ.denote) =>
          wire.game.decR t p.1 = Cd.rdec t v.1 ∧
            Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2))
    (hReachStep : ∀ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
      0 < rem kk → (wire.game.encQ t).length ≤ n → Reach (k + 1) rem s →
      ∀ v ∈ gsupp J A (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach k (Function.update rem kk (rem kk - 1)) v.2)
    (hFin : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
      Inv k rem snap s → Reach k rem s →
      PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).finishP
        (compileRedB B w E EC Rd rc).tFin snap (wire.cAOut.encode c₀) Rd.finish
        (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
          (wire.withBridge br).cOut.decodeOut p.1 = o))
    (hSA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
      A g x (e.ansBack ⟨g, x⟩ a'))
    (hRunI : ∀ x, (wire.cIn.encode x).length ≤ nIO →
      ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w RAMMacros.none
        (compileRedB B w E EC Rd rc).initP (compileRedB B w E EC Rd rc).tInit
        (RAMSnapshot.empty numRegs) (wire.cIn.encode x)),
      ∀ out c, o = some (out, c) → c.queries ≤ qI ∧
        c.touched.card ≤ canonSpace S b q_off nIO ∧
        (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
        ∃ a tail, wire.cAIn.decode out = some (a, tail))
    (hRunS : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
      0 < rem kk → (wire.game.encQ t).length ≤ n → Inv (k + 1) rem snap s → Reach (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
      ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w RAMMacros.none
        (compileRedB B w E EC Rd rc).handleP
        (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
      ∀ out c, o = some (out, c) → c.queries ≤ qK kk ∧
        c.touched.card ≤ canonSpace S b q_off nIO ∧
        (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
        out = BitCodec.encode (wire.game.decR t out))
    (hRunF : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
      Inv k rem snap s → Reach k rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
      ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w RAMMacros.none
        (compileRedB B w E EC Rd rc).finishP (compileRedB B w E EC Rd rc).tFin snap
        (wire.cAOut.encode c₀)),
      ∀ out c, o = some (out, c) → c.queries ≤ qF ∧
        c.touched.card ≤ canonSpace S b q_off nIO ∧
        (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
        ∃ o' tail, wire.cOut.decode out = some (o', tail)) :
    Arm1PhaseLeaves S b w n nIO q_off counts qI qK qF ansW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) where
  Good := fun k rem snap => (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧ armGood Inv Reach k rem snap
  init x hx :=
    ramPhaseHaltsAt_of_phaseOKG_iso e w RAMMacros.none enc A _ _ _ _ ansW _ _ _ Rd.init _ id _
      (hInit x hx) hSA
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ a tail, wire.cAIn.decode out = some (a, tail))
      (fun o ho out c hoc => by
        obtain ⟨h1, h2, h3, h4⟩ := hRunI x hx o ho out c hoc
        exact ⟨h1, h2, h3, h4⟩)
      (fun out snap' v hX hv hR => ⟨hX.1, hX.2, hX.1, v.2, hR.2, hReachInit x hx v hv⟩)
  fin k rem snap hG c₀ hc := by
    obtain ⟨hT, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_iso e w RAMMacros.none enc A _ _ _ _ ansW _ _ _ Rd.finish _
      id _ (hFin k rem snap s c₀ hc hs hr) hSA
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ o' tail, wire.cOut.decode out = some (o', tail))
      (fun o ho out c hoc => by
        obtain ⟨h1, h2, h3, h4⟩ := hRunF k rem snap s c₀ hc hs hr hT o ho out c hoc
        exact ⟨h1, h2, h3, h4⟩)
      (fun _ _ _ hX _ _ => hX)
  step k rem snap hG t kk hkind hrem hq := by
    obtain ⟨hT, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_iso e w RAMMacros.none enc A _ _ _ _ ansW _ _ _ Rd.handle _
      id _ (hstep k rem snap s t kk hkind hrem hq hs hr) hSA
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          out = BitCodec.encode (wire.game.decR t out))
      (fun o ho out c hoc => by
        obtain ⟨h1, h2, h3, h4⟩ := hRunS k rem snap s t kk hkind hrem hq hs hr hT o ho out c hoc
        exact ⟨h1, h2, h3, h4⟩)
      (fun out snap' v hX hv hR =>
        ⟨hX.1, hX.2, hX.1, v.2, hR.2, hReachStep k rem s t kk hkind hrem hq hr v hv⟩)

/-- **`Arm1HonestLeaves` from per-phase compiler facts** for
`R = withKindFuels (compileRedB B w E EC Rd rc) ks` over `W`, with honest invariant
`armGood Inv Reach`, from the same `hInit` / `hReachInit` / `hstep` / `hReachStep` as
`arm1PhaseLeaves_of_phases` plus: honest inputs fit `nIO` (`hHonIn`), pulled-back honest
answers satisfy the compiler guard `A` (`hHA`), and honest `handleP` outputs are re-encodable and
`≤ n` bits (`hHonOut`, guarded as `hstep`). -/
@[expose] def arm1HonestLeaves_of_phases (b : QueryBudget) (w n nIO : ℕ)
    (counts : Fin 2 → ℕ) (honestIn : rIn.denote → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (br : TargetWireBridge (wireSpec J) T) (e : WireIso (wireSpec J) W)
    {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {E : ExtCode O} {EC : ExtCodeC O J}
    (Rd : CostedReduction O J G Cd rIn .unit .bool out) (rc : RedCode) (ks : List ℕ)
    (Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (Reach : ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop)
    (hInit : ∀ x, (wire.cIn.encode x).length ≤ nIO →
      PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).initP
        (compileRedB B w E EC Rd rc).tInit (RAMSnapshot.empty numRegs) (wire.cIn.encode x) Rd.init
        (.cons x .nil : Env [rIn]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × Rd.σ.denote) =>
          (wire.withBridge br).cAIn.decodeOut p.1 = q.1 ∧ Inv b.q_total counts p.2 q.2))
    (hReachInit : ∀ x, (wire.cIn.encode x).length ≤ nIO →
      ∀ v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)), Reach b.q_total counts v.2)
    (hstep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
      0 < rem kk → (wire.game.encQ t).length ≤ n → Inv (k + 1) rem snap s → Reach (k + 1) rem s →
      PhaseOKG w RAMMacros.none enc A (compilePhase w E EC rc.step Rd.handle)
        (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)
        Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × Rd.σ.denote) =>
          wire.game.decR t p.1 = Cd.rdec t v.1 ∧
            Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2))
    (hReachStep : ∀ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
      0 < rem kk → (wire.game.encQ t).length ≤ n → Reach (k + 1) rem s →
      ∀ v ∈ gsupp J A (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach k (Function.update rem kk (rem kk - 1)) v.2)
    (hHonIn : ∀ x, honestIn x → (wire.cIn.encode x).length ≤ nIO)
    (hHA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), honestW (e.toQ ⟨g, x⟩) a' →
      A g x (e.ansBack ⟨g, x⟩ a'))
    (hHonOut : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
      0 < rem kk → (wire.game.encQ t).length ≤ n → Inv (k + 1) rem snap s → Reach (k + 1) rem s →
      ∀ p ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none
        (compileRedB B w E EC Rd rc).handleP
        (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
      p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n) :
    Arm1HonestLeaves b w n counts honestIn honestW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) where
  H := armGood Inv Reach
  init x hx p₀ hp₀ :=
    evalRAMPhase_honest_of_phaseOKG_iso e w RAMMacros.none enc A _ _ _ _ Rd.init _ id _
      (hInit x (hHonIn x hx)) honestW hHA (fun _ snap' => armGood Inv Reach b.q_total counts snap')
      (fun _ _ v hv hR => ⟨v.2, hR.2, hReachInit x (hHonIn x hx) v hv⟩) p₀ hp₀
  step k rem snap hG t kk hkind hrem hq p hp := by
    obtain ⟨s, hs, hr⟩ := hG
    obtain ⟨h1, h2⟩ := hHonOut k rem snap s t kk hkind hrem hq hs hr p hp
    refine ⟨h1, h2, ?_⟩
    exact evalRAMPhase_honest_of_phaseOKG_iso e w RAMMacros.none enc A _ _ _ _ Rd.handle _ id _
      (hstep k rem snap s t kk hkind hrem hq hs hr) honestW hHA
      (fun _ snap' => armGood Inv Reach k (Function.update rem kk (rem kk - 1)) snap')
      (fun _ _ v hv hR => ⟨v.2, hR.2, hReachStep k rem s t kk hkind hrem hq hr v hv⟩) p hp

/-! ### Bundled forms (for concise instantiation) -/

/-- **Per-phase compiler facts** of a 1-stage canonical arm (the `Inv` / `Reach` / `hInit` /
`hReachInit` / `hstep` / `hReachStep` / `hFin` inputs of `arm1PhaseLeaves_of_phases`). -/
structure Arm1PhaseFacts (b : QueryBudget) (w n nIO : ℕ) (counts : Fin 2 → ℕ)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (br : TargetWireBridge (wireSpec J) T) (B : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : CostedReduction O J G Cd rIn .unit .bool out) (rc : RedCode) (ks : List ℕ) where
  Inv : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd.σ.denote → Prop
  Reach : ℕ → (Fin 2 → ℕ) → Rd.σ.denote → Prop
  init : ∀ x, (wire.cIn.encode x).length ≤ nIO →
    PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).initP
      (compileRedB B w E EC Rd rc).tInit (RAMSnapshot.empty numRegs) (wire.cIn.encode x) Rd.init
      (.cons x .nil : Env [rIn]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × Rd.σ.denote) =>
        (wire.withBridge br).cAIn.decodeOut p.1 = q.1 ∧ Inv b.q_total counts p.2 q.2)
  reachInit : ∀ x, (wire.cIn.encode x).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval Rd.init (.cons x .nil)), Reach b.q_total counts v.2
  step : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → Inv (k + 1) rem snap s → Reach (k + 1) rem s →
    PhaseOKG w RAMMacros.none enc A (compilePhase w E EC rc.step Rd.handle)
      (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)
      Rd.handle (.cons s (.cons (Cd.qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × Rd.σ.denote) =>
        wire.game.decR t p.1 = Cd.rdec t v.1 ∧
          Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
  reachStep : ∀ k rem s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → Reach (k + 1) rem s →
    ∀ v ∈ gsupp J A (wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))),
      Reach k (Function.update rem kk (rem kk - 1)) v.2
  fin : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
    Inv k rem snap s → Reach k rem s →
    PhaseOKG w RAMMacros.none enc A (compileRedB B w E EC Rd rc).finishP
      (compileRedB B w E EC Rd rc).tFin snap (wire.cAOut.encode c₀) Rd.finish
      (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
        (wire.withBridge br).cOut.decodeOut p.1 = o)

/-- **Worst-case run-side facts** (`hSA` / `hRunI` / `hRunS` / `hRunF` of
`arm1PhaseLeaves_of_phases`) relative to `P : Arm1PhaseFacts …`. -/
structure Arm1RunFacts (S : Setup) {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (q_off qI : ℕ) (qK : Fin 2 → ℕ) (qF : ℕ) (ansW : W.Domain → ℕ) (e : WireIso (wireSpec J) W) : Prop where
  sa : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
    A g x (e.ansBack ⟨g, x⟩ a')
  runI : ∀ x, (wire.cIn.encode x).length ≤ nIO →
    ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w RAMMacros.none
      (compileRedB B w E EC Rd rc).initP (compileRedB B w E EC Rd rc).tInit
      (RAMSnapshot.empty numRegs) (wire.cIn.encode x)),
    ∀ out c, o = some (out, c) → c.queries ≤ qI ∧
      c.touched.card ≤ canonSpace S b q_off nIO ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ a tail, wire.cAIn.decode out = some (a, tail)
  runS : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s →
    P.Reach (k + 1) rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w RAMMacros.none
      (compileRedB B w E EC Rd rc).handleP
      (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
    ∀ out c, o = some (out, c) → c.queries ≤ qK kk ∧
      c.touched.card ≤ canonSpace S b q_off nIO ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      out = BitCodec.encode (wire.game.decR t out)
  runF : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
    P.Inv k rem snap s → P.Reach k rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w RAMMacros.none
      (compileRedB B w E EC Rd rc).finishP (compileRedB B w E EC Rd rc).tFin snap
      (wire.cAOut.encode c₀)),
    ∀ out c, o = some (out, c) → c.queries ≤ qF ∧
      c.touched.card ≤ canonSpace S b q_off nIO ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ o' tail, wire.cOut.decode out = some (o', tail)

/-- **Honest-run side facts** (`hHonIn` / `hHA` / `hHonOut` of `arm1HonestLeaves_of_phases`)
relative to `P : Arm1PhaseFacts …`. -/
structure Arm1HonestFacts {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (honestIn : rIn.denote → Prop) (honestW : (q : W.Domain) → W.Range q → Prop)
    (e : WireIso (wireSpec J) W) : Prop where
  honIn : ∀ x, honestIn x → (wire.cIn.encode x).length ≤ nIO
  ha : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), honestW (e.toQ ⟨g, x⟩) a' →
    A g x (e.ansBack ⟨g, x⟩ a')
  honOut : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s →
    P.Reach (k + 1) rem s →
    ∀ p ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none
      (compileRedB B w E EC Rd rc).handleP
      (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
    p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n

/-- `Arm1PhaseLeaves` from bundled phase + run facts. -/
@[expose] def Arm1PhaseFacts.toPhaseLeaves {S : Setup} {b : QueryBudget} {w n nIO q_off qI qF : ℕ}
    {qK : Fin 2 → ℕ}
    {counts : Fin 2 → ℕ} {ansW : W.Domain → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {e : WireIso (wireSpec J) W}
    {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (R : Arm1RunFacts S P q_off qI qK qF ansW e) :
    Arm1PhaseLeaves S b w n nIO q_off counts qI qK qF ansW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) :=
  arm1PhaseLeaves_of_phases S b w n nIO q_off counts qI qK qF ansW wire br e Rd rc ks P.Inv P.Reach
    P.init P.reachInit P.step P.reachStep P.fin R.sa R.runI R.runS R.runF

/-- `Arm1HonestLeaves` from bundled phase + honest facts. -/
@[expose] def Arm1PhaseFacts.toHonestLeaves {b : QueryBudget} {w n nIO : ℕ}
    {counts : Fin 2 → ℕ} {honestIn : rIn.denote → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {e : WireIso (wireSpec J) W}
    {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (H : Arm1HonestFacts P honestIn honestW e) :
    Arm1HonestLeaves b w n counts honestIn honestW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) :=
  arm1HonestLeaves_of_phases b w n nIO counts honestIn honestW wire br e Rd rc ks P.Inv P.Reach
    P.init P.reachInit P.step P.reachStep H.honIn H.ha H.honOut

end Arm1

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles
