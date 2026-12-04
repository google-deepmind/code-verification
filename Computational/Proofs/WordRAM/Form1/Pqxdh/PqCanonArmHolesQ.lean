/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

-- proof-setup: allow-public-import (`Arm1PhaseFacts`, `armGood`, leaves in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles
-- proof-setup: allow-public-import (`compQFit`-guarded `PhaseOKG` halting lemmas)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Query-domain-guarded 1-stage canonical arm leaves (`PqCanonArmHolesQ`, ADV)

Untrusted, proofs only. Variant of `PqCanonArmHoles` in which the compiler answer guard `A` is
only required on queries satisfying a caller-chosen domain predicate `Q_dom` (e.g.
`KeyIndDomShort` / `AuthDomShort`), discharged per phase by `compQFit A Q_dom` (via L1b's
`PhaseQueriesLe.phaseOKG_q_where_halts_queries`). This is needed because the unguarded
`∀ g x a', ShortAnsAt … → A g x …` is false for the canonical arms (e.g. on `.aeadEnc` with a huge
plaintext, `ShortAnsAt … pqPrimAnsBudget` holds while the native answer cap fails).

The per-phase query caps `qI` / `qK kk` / `qF` are caller-chosen and are **runtime** bounds
`c.queries ≤ …` inside the run facts (`runI` / `runS` / `runF`), so the online (`kk = 0`) and
offline (`kk = 1`) handler branches get separate caps; there is deliberately no whole-AST
`Rd.handle.queries` bound (that is the max over both branches and cannot fit a per-kind cap). The
touched-card conjunct is discharged from the touched-address bound. The remaining run-side facts
are executed queries, touched addresses `< canonSpace` and output decodability / re-encodability
on `ShortAnsAt`-restricted runs of the compiled program over `wireSpec J`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMSnapshot ShortAnsAt
  TargetWireBridge TransducerWireSpec ramRunPhase stepFuel evalRAMPhase RAMProgram)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB compQFit)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1PhaseLeaves Arm1HonestLeaves
  canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (ramPhaseHaltsAt_of_where
  evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  ramPhaseHaltsAt_wireIso evalRAMPhase_honest_wireIso touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood Arm1PhaseFacts)

/-! ## Generic `Q_dom`-guarded per-phase leaves along a `WireIso` -/

section Iso

variable {S : Sig} {O : Ops S} {ι ιW : Type} {T : OracleSpec ι} {I : Iface S T}
  {W : OracleSpec ιW}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- **`RAMPhaseHaltsAt` over `W` from `PhaseOKG` + `compQFit A Q_dom`**, with `A` needed only on
`Q_dom` queries, the executed-query bound from the static `cm.queries`, and a run-side
predicate `X` (with touched-card bound) on `ShortAnsAt`-restricted runs over `wireSpec I`. -/
theorem ramPhaseHaltsAt_of_phaseOKG_q_iso (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : RAMProgram numRegs)
    (T Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (post : List Bool → RAMSnapshot numRegs → Prop) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p T snap bs cm ρ m Rel)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (hSA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (X : List Bool → RAMSnapshot numRegs → Prop)
    (hX : ∀ o ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w M p T snap bs),
      ∀ out c, o = some (out, c) →
        c.queries ≤ Q ∧ c.touched.card ≤ Sp ∧ X out ⟨c.data, c.touched⟩)
    (hRel : ∀ out snap' v, X out snap' → v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, snap') (m v) → post out snap') :
    RAMPhaseHaltsAt W w M p T Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e ?_
  refine ramPhaseHaltsAt_of_where w M p T Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) ?_
  intro o ho
  obtain ⟨out, c, hsome, htime, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w M enc Ans Q_dom p T snap bs cm ρ m Rel h hQfit
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hSA o ho
  obtain ⟨hcq, hs, hXo⟩ := hX o ho out c hsome
  exact ⟨out, c, hsome, htime, hcq, hs, hRel _ _ _ hXo hvg hrel⟩

/-- **Honest-run per-phase leaf over `W` from `PhaseOKG` + `compQFit A Q_dom`**, with pulled-back
honest answers needed in `A` only on `Q_dom` queries. -/
theorem evalRAMPhase_honest_of_phaseOKG_q_iso (e : WireIso (wireSpec I) W) (w : ℕ)
    (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : RAMProgram numRegs)
    (T : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p T snap bs cm ρ m Rel)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (hHA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), Q_dom g x → honestW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a'))
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hRel : ∀ out snap' v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, snap') (m v) →
      post out snap') :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w M p T snap bs),
      post pr.1 pr.2 := by
  refine evalRAMPhase_honest_wireIso e
    (fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y) honestW
    (fun _ a h => ⟨a, h, rfl⟩) ?_
  refine evalRAMPhase_honest_of_where w M p T snap bs _ _ (fun _ _ h => h) post ?_
  intro o ho
  obtain ⟨out, c, hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w M enc Ans Q_dom p T snap bs cm ρ m Rel h hQfit _
      (fun g x y hq ⟨a, ha, he⟩ => he ▸ hHA g x a hq ha) o ho
  exact ⟨out, c, hsome, hRel _ _ _ hvg hrel⟩

end Iso

/-! ## Bundled `Q_dom`-guarded 1-stage facts and leaves -/

section Arm1

variable {ι ιW ιT : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
  [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {S₀ : Sig} {O : Ops S₀} {J : Iface S₀ T}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {Cd : GameCodec S₀ G} {rIn out : Ty S₀}

/-- **`Q_dom`-fit facts** of the three phases, guarded exactly as the `PhaseOKG` facts of `P`. -/
structure Arm1QFit {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop) : Prop where
  qInit : ∀ x, (wire.cIn.encode x).length ≤ nIO → compQFit A Q_dom Rd.init (.cons x .nil)
  qStep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s →
    P.Reach (k + 1) rem s → compQFit A Q_dom Rd.handle (.cons s (.cons (Cd.qenc t) .nil))
  qFin : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
    P.Inv k rem snap s → P.Reach k rem s → compQFit A Q_dom Rd.finish (.cons s (.cons c₀ .nil))

/-- **`Q_dom`-guarded worst-case run-side facts** relative to `P`: answer guard on `Q_dom` queries,
runtime per-phase, per-kind executed-query bounds, touched addresses `< canonSpace` and output decodability /
re-encodability on `ShortAnsAt (wireSpec J) (ansW ∘ e.toQ)`-restricted compiled runs. -/
structure Arm1RunFactsQ (S : Setup) {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop) (q_off qI : ℕ) (qK : Fin 2 → ℕ) (qF : ℕ)
    (ansW : W.Domain → ℕ) (e : WireIso (wireSpec J) W) : Prop where
  sa : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec J) (ansW ∘ e.toQ) ⟨g, x⟩ y → A g x y
  runI : ∀ x, (wire.cIn.encode x).length ≤ nIO →
    ∀ o ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (compileRedB B w E EC Rd rc).initP (compileRedB B w E EC Rd rc).tInit
        (RAMSnapshot.empty numRegs) (wire.cIn.encode x)),
    ∀ out c, o = some (out, c) → c.queries ≤ qI ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ a tail, wire.cAIn.decode out = some (a, tail)
  runS : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s →
    P.Reach (k + 1) rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    ∀ o ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none (compileRedB B w E EC Rd rc).handleP
        (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
    ∀ out c, o = some (out, c) → c.queries ≤ qK kk ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      out = BitCodec.encode (wire.game.decR t out)
  runF : ∀ k rem snap s (c₀ : Bool), (wire.cAOut.encode c₀).length ≤ n →
    P.Inv k rem snap s → P.Reach k rem s → (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) →
    ∀ o ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ e.toQ))
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (compileRedB B w E EC Rd rc).finishP (compileRedB B w E EC Rd rc).tFin snap
        (wire.cAOut.encode c₀)),
    ∀ out c, o = some (out, c) → c.queries ≤ qF ∧
      (∀ a ∈ c.touched, a < canonSpace S b q_off nIO) ∧
      ∃ o' tail, wire.cOut.decode out = some (o', tail)

/-- **`Q_dom`-guarded honest-run side facts** relative to `P`. -/
structure Arm1HonestFactsQ {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {br : TargetWireBridge (wireSpec J) T} {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (honestIn : rIn.denote → Prop) (honestW : (q : W.Domain) → W.Range q → Prop)
    (e : WireIso (wireSpec J) W) : Prop where
  honIn : ∀ x, honestIn x → (wire.cIn.encode x).length ≤ nIO
  ha : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), Q_dom g x → honestW (e.toQ ⟨g, x⟩) a' →
    A g x (e.ansBack ⟨g, x⟩ a')
  honOut : ∀ k rem snap s (t : G.Domain) (kk : Fin 2), wire.game.kind t = kk.val →
    0 < rem kk → (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s →
    P.Reach (k + 1) rem s →
    ∀ p ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none
      (compileRedB B w E EC Rd rc).handleP
      (stepFuel w (phaseFuel B rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
    p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n

variable {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
  {ansW : W.Domain → ℕ} {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
  {br : TargetWireBridge (wireSpec J) T} {e : WireIso (wireSpec J) W}
  {B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
  {E : ExtCode O} {EC : ExtCodeC O J}
  {Rd : CostedReduction O J G Cd rIn .unit .bool out} {rc : RedCode} {ks : List ℕ}
  {Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop} {qI qF : ℕ} {qK : Fin 2 → ℕ}

/-- **`Arm1PhaseLeaves` from bundled phase facts + `Q_dom`-fit + `Q_dom`-guarded run facts.** -/
@[expose] def Arm1PhaseFacts.toPhaseLeavesQ
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (QF : Arm1QFit P Q_dom) (R : Arm1RunFactsQ S P Q_dom q_off qI qK qF ansW e) :
    Arm1PhaseLeaves S b w n nIO q_off counts qI qK qF ansW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) where
  Good := fun k rem snap => (∀ a ∈ snap.touched, a < canonSpace S b q_off nIO) ∧ armGood P.Inv P.Reach k rem snap
  init x hx :=
    ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ ansW _ _ _ Rd.init _
      id _ (P.init x hx) (QF.qInit x hx) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ a tail, wire.cAIn.decode out = some (a, tail))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runI x hx o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR => ⟨hX.1, hX.2, hX.1, v.2, hR.2, P.reachInit x hx v hv⟩)
  fin k rem snap hG c₀ hc := by
    obtain ⟨hT, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ ansW _ _ _
      Rd.finish _ id _ (P.fin k rem snap s c₀ hc hs hr) (QF.qFin k rem snap s c₀ hc hs hr) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          ∃ o' tail, wire.cOut.decode out = some (o', tail))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runF k rem snap s c₀ hc hs hr hT o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun _ _ _ hX _ _ => hX)
  step k rem snap hG t kk hkind hrem hq := by
    obtain ⟨hT, s, hs, hr⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ ansW _ _ _
      Rd.handle _ id _ (P.step k rem snap s t kk hkind hrem hq hs hr)
      (QF.qStep k rem snap s t kk hkind hrem hq hs hr) R.sa
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
          out = BitCodec.encode (wire.game.decR t out))
      (fun o ho out c hoc => by
        obtain ⟨h0, h1, h2⟩ := R.runS k rem snap s t kk hkind hrem hq hs hr hT o ho out c hoc
        exact ⟨h0, touched_card_le_of_lt h1 le_rfl, h1, h2⟩)
      (fun out snap' v hX hv hR =>
        ⟨hX.1, hX.2, hX.1, v.2, hR.2, P.reachStep k rem s t kk hkind hrem hq hr v hv⟩)

/-- **`Arm1HonestLeaves` from bundled phase facts + `Q_dom`-fit + `Q_dom`-guarded honest facts.** -/
@[expose] def Arm1PhaseFacts.toHonestLeavesQ {honestIn : rIn.denote → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (P : Arm1PhaseFacts b w n nIO counts wire br B enc A E EC Rd rc ks)
    (QF : Arm1QFit P Q_dom) (H : Arm1HonestFactsQ P Q_dom honestIn honestW e) :
    Arm1HonestLeaves b w n counts honestIn honestW wire
      (withKindFuels (compileRedB B w E EC Rd rc) ks) where
  H := armGood P.Inv P.Reach
  init x hx p₀ hp₀ :=
    evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ Rd.init _ id _
      (P.init x (H.honIn x hx)) (QF.qInit x (H.honIn x hx)) honestW H.ha
      (fun _ snap' => armGood P.Inv P.Reach b.q_total counts snap')
      (fun _ _ v hv hR => ⟨v.2, hR.2, P.reachInit x (H.honIn x hx) v hv⟩) p₀ hp₀
  step k rem snap hG t kk hkind hrem hq p hp := by
    obtain ⟨s, hs, hr⟩ := hG
    obtain ⟨h1, h2⟩ := H.honOut k rem snap s t kk hkind hrem hq hs hr p hp
    refine ⟨h1, h2, ?_⟩
    exact evalRAMPhase_honest_of_phaseOKG_q_iso e w RAMMacros.none enc A Q_dom _ _ _ _ Rd.handle _
      id _ (P.step k rem snap s t kk hkind hrem hq hs hr)
      (QF.qStep k rem snap s t kk hkind hrem hq hs hr) honestW H.ha
      (fun _ snap' => armGood P.Inv P.Reach k (Function.update rem kk (rem kk - 1)) snap')
      (fun _ _ v hv hR => ⟨v.2, hR.2, P.reachStep k rem s t kk hkind hrem hq hr v hv⟩) p hp

end Arm1

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ
