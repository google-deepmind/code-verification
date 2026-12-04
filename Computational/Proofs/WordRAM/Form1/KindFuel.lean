/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainFromPhases  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative  -- proof-setup: allow-public-import

/-!
# Form-1: per-kind handler fuels (`tStepK ≠ []`) — transducer, chain halting, budget packaging

Untrusted. Every compiled transducer sets `tStepK := []`; the trusted per-kind budget
`RAMKindBudget R w n K counts steps` requires `R.tStepK.length = K`. This file provides:

* `withKindFuels P ks := { P with tStepK := ks }` (same programs, uniform fuels and description
  bits; only the per-query handler fuel `stepFuel w P.tStep ks game t` changes);
* `le_stepFuel`: a per-query fuel `f ≤ tStep` and `f ≤ ks[kind t] + runnerIOK * (|encQ t| / w + 1)`
  is below `stepFuel`;
* `phaseOKG_mono`: `PhaseOKG` is monotone in the fuel;
* `chainHaltsWhere_of_phasesR_kind`: `ChainFromPhases.chainHaltsWhere_of_phasesR` for
  `withKindFuels (mkTransducer …) ks`, with the handle obligation at an arbitrary per-query fuel
  `fS t` bounded by `stepFuel`;
* `ramKindBudget_withKindFuels` / `ramKindBudget_two` (and the two-stage analogues): packaging of
  the trusted `RAMKindBudget` / `RAMKindBudget2` from the numeric per-kind sum.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindFuel

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot ramRunPhase GameWireCodec
  OracleRAMTransducer TwoStageRAMTransducer TransducerWireSpec stepFuel runnerIOK)
open _root_.MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 ramKindIO)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK mkTransducer)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (phaseOK_where_halts)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts
  supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere
  chainHaltsWhere_of_totalWhere_budget)
open OracleComp OracleSpec

/-! ## 1. The per-kind transducer and `stepFuel` -/

/-- `P` with per-kind handler fuels `ks` (programs and uniform fuels unchanged). -/
@[expose] def withKindFuels (P : OracleRAMTransducer) (ks : List Nat) : OracleRAMTransducer :=
  { P with tStepK := ks }

@[simp] theorem withKindFuels_tStepK (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tStepK = ks := rfl

@[simp] theorem withKindFuels_tStep (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tStep = P.tStep := rfl

@[simp] theorem withKindFuels_tInit (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tInit = P.tInit := rfl

@[simp] theorem withKindFuels_tFin (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).tFin = P.tFin := rfl

/-- Description bits are unchanged (`tStepK` is not part of the program text). -/
@[simp] theorem withKindFuels_descBits (P : OracleRAMTransducer) (ks : List Nat) :
    (withKindFuels P ks).descBits = P.descBits := rfl

/-- `stepFuel` at a nonempty per-kind list. -/
theorem stepFuel_cons {ιG : Type} {G : OracleSpec ιG} (w tStep a : Nat) (l : List Nat)
    (game : GameWireCodec G) (t : G.Domain) :
    stepFuel w tStep (a :: l) game t =
      min tStep ((a :: l).getD (game.kind t) tStep +
        runnerIOK * ((game.encQ t).length / w + 1)) := rfl

/-- **Lower bound on `stepFuel`.** A per-query fuel below the uniform `tStep` and below the
per-kind fuel of `t`'s kind plus the I/O allowance is below `stepFuel`. -/
theorem le_stepFuel {ιG : Type} {G : OracleSpec ιG} {w tStep : Nat} {ks : List Nat}
    {game : GameWireCodec G} {t : G.Domain} {f : Nat} (h1 : f ≤ tStep)
    (h2 : f ≤ ks.getD (game.kind t) tStep + runnerIOK * ((game.encQ t).length / w + 1)) :
    f ≤ stepFuel w tStep ks game t := by
  cases ks with
  | nil => exact h1
  | cons a l => exact le_min h1 h2

/-- Simplified lower bound when `t`'s kind is in range and its per-kind fuel is `≤ tStep`. -/
theorem le_stepFuel_of_getElem {ιG : Type} {G : OracleSpec ιG} {w tStep : Nat} {ks : List Nat}
    {game : GameWireCodec G} {t : G.Domain} {f : Nat} (hk : game.kind t < ks.length)
    (h1 : f ≤ tStep) (h2 : f ≤ ks[game.kind t] + runnerIOK * ((game.encQ t).length / w + 1)) :
    f ≤ stepFuel w tStep ks game t := by
  refine le_stepFuel h1 ?_
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- `stepFuel` never exceeds the uniform `tStep`. -/
theorem stepFuel_le' {ιG : Type} {G : OracleSpec ιG} (w tStep : Nat) (ks : List Nat)
    (game : GameWireCodec G) (t : G.Domain) : stepFuel w tStep ks game t ≤ tStep := by
  cases ks with
  | nil => exact le_rfl
  | cons a l => exact min_le_left _ _

/-! ## 2. Fuel monotonicity of `PhaseOKG` -/

section Mono

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`PhaseOKG` is monotone in the fuel** (its only fuel conjunct is
`tP + time ρ + tS + hw + 1 ≤ fuel`). -/
theorem phaseOKG_mono (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (p : RAMProgram numRegs) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel) :
    PhaseOKG w M enc A p fuel' snap bs cm ρ m Rel := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, by omega, h9⟩

end Mono

/-! ## 3. Restricted chain halting at per-kind fuels -/

section Chain

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Restricted chain halting at per-kind fuels.** As `ChainFromPhases.chainHaltsWhere_of_phasesR`,
for `withKindFuels (mkTransducer …) ks`; the handle obligation is stated at an arbitrary per-query
fuel `fS t`, which must be below the runner's `stepFuel w tStep ks ws.game t` for every query in
`Q_in` (see `le_stepFuel`). The space bound still uses the uniform `tStep`. -/
theorem chainHaltsWhere_of_phasesR_kind (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat) (ks : List Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : rIn.denote → Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : rIn.denote → Nat → R.σ.denote → Prop)
    (qFuel n steps : Nat)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y)
    (hQ : ∀ t : G.Domain, (ws.game.encQ t).length ≤ n → Q_in t)
    (hT : tInit + qFuel * tStep + tFin ≤ steps)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t → fS t ≤ stepFuel w tStep ks ws.game t)
    {βI : Type} (mI : aIn.denote × R.σ.denote → βI)
    (RelI : rIn.denote → List Bool × RAMSnapshot numRegs → βI → Prop)
    (hRelI : ∀ x p v, RelI x p (mI v) → (∃ a rem, ws.cAIn.decode p.1 = some (a, rem)) ∧
      InvN x qFuel p.2 v.2)
    {βS : G.Domain → Type} (mS : ∀ t, Cd.R.denote × R.σ.denote → βS t)
    (RelS : rIn.denote → Nat → ∀ t, List Bool × RAMSnapshot numRegs → βS t → Prop)
    (hRelS : ∀ x k t p v, RelS x k t p (mS t v) → InvN x k p.2 v.2)
    {βF : Type} (mF : out.denote → βF)
    (RelF : rIn.denote → List Bool × RAMSnapshot numRegs → βF → Prop)
    (hRelF : ∀ x p o, RelF x p (mF o) → ∃ y rem, ws.cOut.decode p.1 = some (y, rem))
    (hRinit : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach x qFuel v.2)
    (hRstep : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k s, k < qFuel → Reach x (k + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach x k v.2)
    (hinit : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
        R.init (.cons x .nil) mI (RelI x))
    (hstep : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k t snap s, k < qFuel → Q_in t → InvN x (k + 1) snap s → Reach x (k + 1) s →
      PhaseOKG w M enc A handleP (fS t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) (mS t) (RelS x k t))
    (hfin : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k snap s b, k ≤ qFuel → InvN x k snap s → Reach x k s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) mF (RelF x)) :
    ChainHaltsWithinWhere P ws
      (withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks) w M qFuel n
      (steps + n + 2) := by
  refine chainHaltsWhere_of_totalWhere_budget P ws
    (withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks) w M qFuel n steps
    (fun k snap => ∃ x : rIn.denote, (ws.cIn.encode x).length ≤ n ∧
      k ≤ qFuel ∧ ∃ s, InvN x k snap s ∧ Reach x k s) hT ?_ ?_ ?_
  · intro x hx o ho
    obtain ⟨out', c, rfl, -, v, hv, hrel⟩ :=
      phaseOK_where_halts w M enc A initP tInit _ _ R.init _ mI (RelI x) (hinit x hx) P hPA o ho
    obtain ⟨hdec, hinv⟩ := hRelI x _ _ hrel
    exact ⟨out', c, rfl, hdec, x, hx, le_rfl, v.2, hinv,
      hRinit x hx v (supportWhere_subset_gsupp A P hPA _ hv)⟩
  · rintro k snap ⟨x, hx, hk, s, hinv, hR⟩ t ht o ho
    have hq := hQ t ht
    have hP := phaseOKG_mono w M enc A handleP (hfS t hq) snap (ws.game.encQ t) R.handle
      (.cons s (.cons (Cd.qenc t) .nil)) (mS t) (RelS x k t)
      (hstep x hx k t snap s (by omega) hq hinv hR)
    obtain ⟨out', c, rfl, -, v, -, hvg, hrel⟩ :=
      phaseOKG_where_halts w M enc A handleP _ snap _ R.handle _ (mS t) (RelS x k t)
        hP P hPA o ho
    exact ⟨out', c, rfl, x, hx, by omega, v.2, hRelS x k t _ _ hrel,
      hRstep x hx k s (by omega) hR t hq v hvg⟩
  · rintro k snap ⟨x, hx, hk, s, hinv, hR⟩ b - o ho
    obtain ⟨out', c, rfl, -, v, -, -, hrel⟩ :=
      phaseOKG_where_halts w M enc A finishP tFin snap _ R.finish _ mF (RelF x)
        (hfin x hx k snap s b hk hinv hR) P hPA o ho
    exact ⟨out', c, rfl, hRelF x _ _ hrel⟩

end Chain

/-! ## 4. Packaging the trusted per-kind budgets -/

/-- **`RAMKindBudget` for `withKindFuels`**: exactly the length condition plus the numeric sum. -/
theorem ramKindBudget_withKindFuels (P : OracleRAMTransducer) (ks : List Nat) (w n K : Nat)
    (counts : Fin K → Nat) (steps : Nat) (hlen : ks.length = K)
    (h : P.tInit + (∑ k : Fin K, counts k * (ks.getD k.val 0 + ramKindIO w n)) + P.tFin ≤ steps) :
    RAMKindBudget (withKindFuels P ks) w n K counts steps :=
  ⟨hlen, h⟩

/-- **`RAMKindBudget` at `K = 2`** with per-kind fuels `[a, b]`. -/
theorem ramKindBudget_two (P : OracleRAMTransducer) (a b w n : Nat) (counts : Fin 2 → Nat)
    (steps : Nat)
    (h : P.tInit + counts 0 * (a + ramKindIO w n) + counts 1 * (b + ramKindIO w n) + P.tFin ≤
      steps) :
    RAMKindBudget (withKindFuels P [a, b]) w n 2 counts steps := by
  refine ⟨rfl, ?_⟩
  rw [Fin.sum_univ_two]
  change P.tInit + (counts 0 * (a + ramKindIO w n) + counts 1 * (b + ramKindIO w n)) + P.tFin ≤
    steps
  omega

/-- Two-stage transducer with per-kind Stage-1 / Stage-2 handler fuels. -/
@[expose] def withKindFuels2 (P : TwoStageRAMTransducer) (ksPre ksPost : List Nat) :
    TwoStageRAMTransducer :=
  { P with tPreK := ksPre, tPostK := ksPost }

/-- **`RAMKindBudget2` for `withKindFuels2`.** -/
theorem ramKindBudget2_withKindFuels2 (P : TwoStageRAMTransducer) (ksPre ksPost : List Nat)
    (w n K : Nat) (counts : Fin K → Nat) (steps : Nat) (hlen1 : ksPre.length = K)
    (hlen2 : ksPost.length = K)
    (h : P.tInit + P.tCD + P.tRes + P.tFin +
      (∑ k : Fin K, counts k * (max (ksPre.getD k.val 0) (ksPost.getD k.val 0) + ramKindIO w n))
      ≤ steps) :
    RAMKindBudget2 (withKindFuels2 P ksPre ksPost) w n K counts steps :=
  ⟨hlen1, hlen2, h⟩

/-- **`RAMKindBudget2` at `K = 2`** with fuels `[a₁, b₁]` (Stage 1) and `[a₂, b₂]` (Stage 2). -/
theorem ramKindBudget2_two (P : TwoStageRAMTransducer) (a₁ b₁ a₂ b₂ w n : Nat)
    (counts : Fin 2 → Nat) (steps : Nat)
    (h : P.tInit + P.tCD + P.tRes + P.tFin + counts 0 * (max a₁ a₂ + ramKindIO w n) +
      counts 1 * (max b₁ b₂ + ramKindIO w n) ≤ steps) :
    RAMKindBudget2 (withKindFuels2 P [a₁, b₁] [a₂, b₂]) w n 2 counts steps := by
  refine ⟨rfl, rfl, ?_⟩
  rw [Fin.sum_univ_two]
  change P.tInit + P.tCD + P.tRes + P.tFin +
    (counts 0 * (max a₁ a₂ + ramKindIO w n) + counts 1 * (max b₁ b₂ + ramKindIO w n)) ≤ steps
  omega

end Computational.Proofs.WordRAM.Form1.KindFuel
