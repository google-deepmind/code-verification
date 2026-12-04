/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.ChainHaltsWhere  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: restricted chain halting from T1's reachability-form phase obligations

Untrusted. `CompileSim.kernel_eq_phasesR_qIn` consumes an init `PhaseOK` and handle/finish
`PhaseOKG` obligations (guarded by `Q_in`, `InvN`, `Reach`). This file derives, from the same
obligations, the restricted G4 resource predicate `ChainHaltsWithinWhere P` (which with
`P = True` is the trusted `RAMHandleChainHaltsWithin`) for `mkTransducer`:

* invariant `Good k snap := k ≤ qFuel ∧ ∃ s, InvN k snap s ∧ Reach k s`;
* `Q_in` is discharged from the trusted encoding-length bound (`hQ`);
* the phase relations are arbitrary, subject to implying the trusted continuation facts (output
  decodes for init/finish, `InvN` for init/handle). The T1 codec layer proves `OutWord`, from which
  decode success follows (`wordDec_of_outWord`); choosing `dec := (decodeOut, isSome ∘ decode)` in
  the `DesSerOK` lemmas yields relations of this form without new compiler work.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ChainFromPhases

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot ramRunPhase
  OracleRAMTransducer TransducerWireSpec stepFuel)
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

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Restricted chain halting from reachability-form phase obligations.** Hypotheses mirror
`CompileSim.kernel_eq_phasesR_qIn` for every input `x` of encoded length `≤ n`; the invariants
`InvN x`, `Reach x` and phase relations may depend on `x` (as T1's holes are stated per input), and
the relations need only imply the trusted continuation facts. -/
theorem chainHaltsWhere_of_phasesR (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : rIn.denote → Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : rIn.denote → Nat → R.σ.denote → Prop)
    (qFuel n steps : Nat)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y)
    (hQ : ∀ t : G.Domain, (ws.game.encQ t).length ≤ n → Q_in t)
    (hT : tInit + qFuel * tStep + tFin ≤ steps)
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
      PhaseOKG w M enc A handleP tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) (mS t) (RelS x k t))
    (hfin : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k snap s b, k ≤ qFuel → InvN x k snap s → Reach x k s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) mF (RelF x)) :
    ChainHaltsWithinWhere P ws (mkTransducer initP handleP finishP tInit tStep tFin) w M qFuel n
      (steps + n + 2) := by
  refine chainHaltsWhere_of_totalWhere_budget P ws (mkTransducer initP handleP finishP tInit tStep
    tFin) w M qFuel n steps (fun k snap => ∃ x : rIn.denote, (ws.cIn.encode x).length ≤ n ∧
      k ≤ qFuel ∧ ∃ s, InvN x k snap s ∧ Reach x k s) hT ?_ ?_ ?_
  · intro x hx o ho
    obtain ⟨out', c, rfl, -, v, hv, hrel⟩ :=
      phaseOK_where_halts w M enc A initP tInit _ _ R.init _ mI (RelI x) (hinit x hx) P hPA o ho
    obtain ⟨hdec, hinv⟩ := hRelI x _ _ hrel
    exact ⟨out', c, rfl, hdec, x, hx, le_rfl, v.2, hinv,
      hRinit x hx v (supportWhere_subset_gsupp A P hPA _ hv)⟩
  · rintro k snap ⟨x, hx, hk, s, hinv, hR⟩ t ht o ho
    have hq := hQ t ht
    obtain ⟨out', c, rfl, -, v, -, hvg, hrel⟩ :=
      phaseOKG_where_halts w M enc A handleP tStep snap _ R.handle _ (mS t) (RelS x k t)
        (hstep x hx k t snap s (by omega) hq hinv hR) P hPA o ho
    exact ⟨out', c, rfl, x, hx, by omega, v.2, hRelS x k t _ _ hrel,
      hRstep x hx k s (by omega) hR t hq v hvg⟩
  · rintro k snap ⟨x, hx, hk, s, hinv, hR⟩ b - o ho
    obtain ⟨out', c, rfl, -, v, -, -, hrel⟩ :=
      phaseOKG_where_halts w M enc A finishP tFin snap _ R.finish _ mF (RelF x)
        (hfin x hx k snap s b hk hinv hR) P hPA o ho
    exact ⟨out', c, rfl, hRelF x _ _ hrel⟩

end Computational.Proofs.WordRAM.Form1.ChainFromPhases
