/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainHalts2Where  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Compile.TwoStage  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: per-kind two-stage chain halting

Untrusted. The two-stage analogue of `KindFuel.chainHaltsWhere_of_phasesR_kind`: the handle-pre /
handle-post `PhaseOKG` obligations are discharged at per-query fuels `fP t` / `fO t` that are bounded
by the trusted per-kind `stepFuel`s of `withKindFuels2 (mkTwoStage …) ksPre ksPost`, and lifted
via `phaseOKG_mono`. All other phases keep their uniform fuels, so the result composes with
`KindFuel.ramKindBudget2_withKindFuels2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindFuel2

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot TwoStageWireSpec stepFuel)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts)
open Computational.Proofs.WordRAM.Form1.ChainHalts2Where (Chain2HaltsWithinWhere
  chain2W_of_total_budget)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2 phaseOKG_mono)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Per-kind restricted two-stage chain halting.** As `chain2Where_of_phasesR`, but for
`withKindFuels2 (mkTwoStage …) ksPre ksPost`: the handle-pre / handle-post obligations are stated at
per-query fuels `fP t` / `fO t` bounded by the trusted per-kind `stepFuel`s. -/
theorem chain2Where_of_phasesR_kind (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : rIn.denote → Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : rIn.denote → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : rIn.denote → Nat → R.σ.denote → Prop)
    (ReachP : rIn.denote → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ n steps₁ steps₂ : Nat) (hw : 2 ≤ w)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y)
    (hT₁ : tInit + q₁ * tPre + tCD ≤ steps₁) (hT₂ : tRes + q₂ * tPost + tFin ≤ steps₂)
    (ksPre ksPost : List Nat) (fP fO : κ → Nat)
    (hfP : ∀ t : κ, (ws.game.encQ t).length ≤ n → fP t ≤ stepFuel w tPre ksPre ws.game t)
    (hfO : ∀ t : κ, (ws.game.encQ t).length ≤ n → fO t ≤ stepFuel w tPost ksPost ws.game t)
    -- phase relations and the continuation facts they imply
    {βI : Type} (mI : aIn.denote × R.σ.denote → βI)
    (RelI : rIn.denote → List Bool × RAMSnapshot numRegs → βI → Prop)
    (hRelI : ∀ x p v, RelI x p (mI v) → (∃ a rem, ws.cAIn.decode p.1 = some (a, rem)) ∧
      Inv1 x q₁ p.2 v.2)
    {βS : κ → Type}
    (mS : ∀ t, (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote) → βS t)
    (RelS : rIn.denote → Nat → ∀ t, List Bool × RAMSnapshot numRegs → βS t → Prop)
    (hRelS : ∀ x k t p v, RelS x k t p (mS t v) →
      Sum.elim (fun u => (∃ resp, p.1 = false :: resp) ∧ Inv1 x k p.2 u.2)
        (fun u => (∃ chBits, p.1 = true :: chBits ∧ ∃ c rem, ws.cCh.decode chBits = some (c, rem)) ∧
          InvP x p.2 u.2.1 u.2.2) v)
    {βD : Type} (mD : ch.denote → βD)
    (RelD : rIn.denote → R.σ.denote → List Bool × RAMSnapshot numRegs → βD → Prop)
    (hRelD : ∀ x s p c, RelD x s p (mD c) → (∃ c' rem, ws.cCh.decode p.1 = some (c', rem)) ∧
      Inv2 x q₂ p.2 s)
    {βR : Type} (mR : Cd.R.denote × R.σ.denote → βR)
    (RelR : rIn.denote → List Bool × RAMSnapshot numRegs → βR → Prop)
    (hRelR : ∀ x p v, RelR x p (mR v) → Inv2 x q₂ p.2 v.2)
    {βO : κ → Type} (mO : ∀ t, Cd.R.denote × R.σ.denote → βO t)
    (RelO : rIn.denote → Nat → ∀ t, List Bool × RAMSnapshot numRegs → βO t → Prop)
    (hRelO : ∀ x k t p v, RelO x k t p (mO t v) → Inv2 x k p.2 v.2)
    {βF : Type} (mF : out.denote → βF)
    (RelF : rIn.denote → List Bool × RAMSnapshot numRegs → βF → Prop)
    (hRelF : ∀ x p o, RelF x p (mF o) → ∃ y rem, ws.cOut.decode p.1 = some (y, rem))
    -- reachability, per input of encoded length `≤ n`
    (hRinit : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach1 x q₁ v.2)
    (hRpre : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k s, k < q₁ → Reach1 x (k + 1) s → ∀ t : κ, (ws.game.encQ t).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach1 x k u.2) (fun u => ReachP x u.2.1 u.2.2) v)
    (hRcd : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k s, k ≤ q₁ → Reach1 x k s → Reach2 x q₂ s)
    (hRres : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ pv s, ReachP x pv s → ∀ y : rIn2.denote, (ws.cIn₂.encode y).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 x q₂ v.2)
    (hRpost : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k s, k < q₂ → Reach2 x (k + 1) s → ∀ t : κ, (ws.game.encQ t).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 x k v.2)
    -- per-phase obligations
    (hinit : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      PhaseOKG w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
        R.init (.cons x .nil) mI (RelI x))
    (hpre : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k t snap s, k < q₁ → (ws.game.encQ t).length ≤ n → Inv1 x (k + 1) snap s →
        Reach1 x (k + 1) s →
      PhaseOKG w M enc A handlePreP (fP t) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) (mS t) (RelS x k t))
    (hcd : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k snap s b, k ≤ q₁ → (ws.cAOut.encode b).length ≤ n → Inv1 x k snap s → Reach1 x k s →
      PhaseOKG w M enc A chDoneP tCD snap (ws.cAOut.encode b)
        R.chDone (.cons s (.cons b .nil)) mD (RelD x s))
    (hres : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ snap pv s y, (ws.cIn₂.encode y).length ≤ n → InvP x snap pv s → ReachP x pv s →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil))) mR (RelR x))
    (hpost : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k t snap s, k < q₂ → (ws.game.encQ t).length ≤ n → Inv2 x (k + 1) snap s →
        Reach2 x (k + 1) s →
      PhaseOKG w M enc A handlePostP (fO t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (mO t) (RelO x k t))
    (hfin : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k snap s b y, k ≤ q₂ → (ws.cAOut.encode b).length ≤ n → (ws.cIn₂.encode y).length ≤ n →
        Inv2 x k snap s → Reach2 x k s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) mF (RelF x)) :
    Chain2HaltsWithinWhere P P ws
      (withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
        tInit tPre tCD tRes tPost tFin) ksPre ksPost) w M q₁ q₂ n (steps₁ + steps₂ + n + 2) := by
  refine chain2W_of_total_budget P P ws
    (withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
      tInit tPre tCD tRes tPost tFin) ksPre ksPost)
    w M q₁ q₂ n steps₁ steps₂ hw
    (fun k snap => ∃ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n ∧ k ≤ q₁ ∧
      ∃ s, Inv1 x k snap s ∧ Reach1 x k s)
    (fun snap => ∃ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n ∧
      ∃ pv s, InvP x snap pv s ∧ ReachP x pv s)
    (fun b snap => (ws.cAOut.encode b).length ≤ n ∧ ∃ x : rIn.denote,
      (ws.cIn₁.encode x).length ≤ n ∧ ∃ s, Inv2 x q₂ snap s ∧ Reach2 x q₂ s)
    (fun x₂ k snap => (ws.cIn₂.encode x₂).length ≤ n ∧ ∃ x : rIn.denote,
      (ws.cIn₁.encode x).length ≤ n ∧ k ≤ q₂ ∧ ∃ s, Inv2 x k snap s ∧ Reach2 x k s)
    hT₁ hT₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx o ho
    obtain ⟨out', c, rfl, -, v, -, hvg, hrel⟩ :=
      phaseOKG_where_halts w M enc A initP tInit _ _ R.init _ mI (RelI x) (hinit x hx) P hPA o ho
    obtain ⟨hdec, hinv⟩ := hRelI x _ _ hrel
    exact ⟨out', c, rfl, hdec, x, hx, le_rfl, v.2, hinv, hRinit x hx v hvg⟩
  · rintro k snap ⟨x, hx, hk, s, hinv, hR⟩ t ht o ho
    obtain ⟨out', c, rfl, -, v, -, hvg, hrel⟩ :=
      phaseOKG_where_halts w M enc A handlePreP _ snap _ R.handlePre _ (mS t) (RelS x k t)
        (phaseOKG_mono w M enc A handlePreP (hfP t ht) snap _ R.handlePre _ (mS t) (RelS x k t)
          (hpre x hx k t snap s (by omega) ht hinv hR)) P hPA o ho
    have hr := hRelS x k t _ v hrel
    have hreach := hRpre x hx k s (by omega) hR t ht v hvg
    refine ⟨out', c, rfl, ?_⟩
    rcases v with u | u
    · obtain ⟨⟨resp, hresp⟩, hinv'⟩ := hr
      have hresp' : out' = false :: resp := hresp
      subst hresp'
      exact ⟨x, hx, by omega, u.2, hinv', hreach⟩
    · obtain ⟨⟨chBits, hch, hdec⟩, hinv'⟩ := hr
      have hch' : out' = true :: chBits := hch
      subst hch'
      exact ⟨hdec, x, hx, u.2.1, u.2.2, hinv', hreach⟩
  · rintro k snap ⟨x, hx, hk, s, hinv, hR⟩ b hb o ho
    obtain ⟨out', c, rfl, -, v, -, -, hrel⟩ :=
      phaseOKG_where_halts w M enc A chDoneP tCD snap _ R.chDone _ mD (RelD x s)
        (hcd x hx k snap s b hk hb hinv hR) P hPA o ho
    obtain ⟨hdec, hinv'⟩ := hRelD x s _ v hrel
    exact ⟨out', c, rfl, hdec, hb, x, hx, s, hinv', hRcd x hx k s hk hR⟩
  · rintro b snap ⟨hb, x, hx, s, hinv, hR⟩ x₂ hx₂ o ho
    obtain ⟨out', c, rfl, -, v, -, -, hrel⟩ :=
      phaseOKG_where_halts w M enc A finishP tFin snap _ R.finish _ mF (RelF x)
        (hfin x hx q₂ snap s b x₂ le_rfl hb hx₂ hinv hR) P hPA o ho
    exact ⟨out', c, rfl, hRelF x _ v hrel⟩
  · rintro snap ⟨x, hx, pv, s, hinv, hR⟩ x₂ hx₂ o ho
    obtain ⟨out', c, rfl, -, v, -, hvg, hrel⟩ :=
      phaseOKG_where_halts w M enc A resumeP tRes snap _ R.resume _ mR (RelR x)
        (hres x hx snap pv s x₂ hx₂ hinv hR) P hPA o ho
    exact ⟨out', c, rfl, hx₂, x, hx, le_rfl, v.2, hRelR x _ v hrel,
      hRres x hx pv s hR x₂ hx₂ v hvg⟩
  · rintro x₂ k snap ⟨hx₂, x, hx, hk, s, hinv, hR⟩ t ht o ho
    obtain ⟨out', c, rfl, -, v, -, hvg, hrel⟩ :=
      phaseOKG_where_halts w M enc A handlePostP _ snap _ R.handlePost _ (mO t) (RelO x k t)
        (phaseOKG_mono w M enc A handlePostP (hfO t ht) snap _ R.handlePost _ (mO t) (RelO x k t)
          (hpost x hx k t snap s (by omega) ht hinv hR)) P hPA o ho
    exact ⟨out', c, rfl, hx₂, x, hx, by omega, v.2, hRelO x k t _ v hrel,
      hRpost x hx k s (by omega) hR t ht v hvg⟩
  · rintro x₂ k snap ⟨hx₂, x, hx, hk, s, hinv, hR⟩ b hb o ho
    obtain ⟨out', c, rfl, -, v, -, -, hrel⟩ :=
      phaseOKG_where_halts w M enc A finishP tFin snap _ R.finish _ mF (RelF x)
        (hfin x hx k snap s b x₂ hk hb hx₂ hinv hR) P hPA o ho
    exact ⟨out', c, rfl, hRelF x _ v hrel⟩

end Computational.Proofs.WordRAM.Form1.KindFuel2
