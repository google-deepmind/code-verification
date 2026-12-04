/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1: wire-kernel simulation at per-kind handler fuels

Untrusted. `CompileSim.kernel_eq_phasesR_qIn` (and its private helpers) assume `tStepK = []`, so
that the runner's handler fuel `stepFuel w tStep tStepK game t` is the uniform `tStep`. This file
removes that assumption:

* `runRAMHandleLoop_coupN_qInF`: `Q_in`-guarded handle-loop coupling at a per-query fuel function;
* `evalKernel_guard_eqN_qInK`: guarded kernel equality for an arbitrary `OracleRAMTransducer`
  (no `hTK`), with the handle coupling stated at `stepFuel`;
* `kernel_eq_phasesR_qIn_kind`: `kernel_eq_phasesR_qIn` for `withKindFuels (mkTransducer …) ks`,
  with the handle `PhaseOKG` obligation at an arbitrary per-query fuel `fS t ≤ stepFuel …`.

The evaluation-level wrappers (`StatefulChal.transducer_eval_eq_stateful_of_kernel`, …) are
already generic in the RAM transducer and consume the kernel equality directly.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindFuelSim

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot evalRAMPhase GameWireCodec
  WireCodec OracleRAMTransducer TransducerWireSpec runRAMHandleLoop stepFuel)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl runRAMHandleLoop_pure
  runRAMHandleLoop_inl runRAMHandleLoop_inr wireRed wireHandlerImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_coup AllGameQueries)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels phaseOKG_mono)
open OracleComp OracleSpec

/-- **`Q_in`-guarded handle-loop coupling at a per-query fuel function `tStep`.** -/
theorem runRAMHandleLoop_coupN_qInF {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G'.Domain → Nat)
    (game : GameWireCodec G')
    (cAOut : WireCodec aOut') (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop) (InvN : Nat → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n t snap s, Q_in t → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) n → AllGameQueries Q_in oa → InvN n snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) => p.1 = q.1 ∧ ∃ m ≤ n, InvN m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s _ _ hInv
    simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
    intro n snap s hb hG hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]
      rw [isQueryBoundP_query_bind_iff] at hb
      simp only [AllGameQueries, construct_query_bind] at hG
      simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab; exact ih a n snap s (by simpa using hb.2 a) (hG a) hInv
    · rw [isQueryBoundP_query_bind_iff] at hb
      simp only [AllGameQueries, construct_query_bind] at hG
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop_inr]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep n t snap s hG.1 hInv).bind fun p q hpq => ?_
      rw [hpq.1]
      exact (ih q.1 n p.2 q.2 (by simpa using hb.2 q.1) (hG.2 q.1) hpq.2).mono
        fun a b ⟨h1, m, hm, h2⟩ => ⟨h1, m, by omega, h2⟩

/-- **Guarded wire-kernel equality for an arbitrary RAM transducer** (any `tStepK`): the handle
coupling is stated at the runner's per-query fuel `stepFuel wd Rram.tStep Rram.tStepK ws.game t`. -/
theorem evalKernel_guard_eqN_qInK {ιG ιW ιT : Type} {G' : OracleSpec ιG}
    {W : OracleSpec ιW} {T' : OracleSpec ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {In aIn' aOut' Out σ ιD : Type}
    {D : OracleSpec ιD}
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (ws : TransducerWireSpec G' W T' In aIn' aOut' Out)
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (initW : OracleComp (unifSpec + W) (aIn' × σ))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (finW : σ → aOut' → OracleComp (unifSpec + W) Out)
    (Q_in : G'.Domain → Prop) (InvN : Nat → RAMSnapshot Rram.r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (x : In) (qFuel : Nat)
    (hinit : Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : aIn' × σ) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
      (simulateQ gd (evalRAMPhase (spec := W) wd M Rram.initP Rram.tInit (RAMSnapshot.empty Rram.r)
        (ws.cIn.encode x)))
      (simulateQ gd initW))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : G'.Range t × σ) =>
          ws.game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) wd M Rram.handleP
          (stepFuel wd Rram.tStep Rram.tStepK ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (o : Out) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := W) wd M Rram.finishP Rram.tFin snap
          (ws.cAOut.encode b)))
        (simulateQ gd (finW s b)))
    (Adv : aIn' → OracleComp (unifSpec + G') aOut')
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    simulateQ gd (Rram.evalKernel wd M ws Adv x qFuel) =
      simulateQ gd (wireRed initW wImpl finW Adv) := by
  apply Coup.eq
  simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
  refine hinit.bind fun p q hpq => ?_
  rw [hpq.1]
  refine (runRAMHandleLoop_coupN_qInF wd M Rram.handleP
    (stepFuel wd Rram.tStep Rram.tStepK ws.game) ws.game ws.cAOut gd wImpl Q_in
    (fun n snap s => n ≤ qFuel ∧ InvN n snap s) hwu
    (fun n t snap s ht h => (hstep n t snap s (by omega) ht h.2).mono fun a b hab =>
      ⟨hab.1, by omega, hab.2⟩)
    (Adv q.1) qFuel p.2 q.2 (hQ q.1) (hG q.1) ⟨le_rfl, hpq.2⟩).bind fun p' q' hpq' => ?_
  rw [hpq'.1]
  rw [← bind_pure (simulateQ gd (finW q'.2 q'.1))]
  obtain ⟨m, -, hm, hI⟩ := hpq'.2
  exact (hfin m p'.2 q'.2 q'.1 hm hI).bind fun p'' o h'' => Coup.pure h''

section Reduction

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`kernel_eq_phasesR_qIn` at per-kind fuels.** As `CompileSim.kernel_eq_phasesR_qIn`, for
`withKindFuels (mkTransducer …) ks`, with the handle obligation at an arbitrary per-query fuel
`fS t` below the runner's `stepFuel w tStep ks ws.game t` on `Q_in`. -/
theorem kernel_eq_phasesR_qIn_kind (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : Nat) (ks : List Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t → fS t ≤ stepFuel w tStep ks ws.game t)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A handleP (fS t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    simulateQ impl
        ((withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks).evalKernel
          w M ws Adv x qFuel) = simulateQ impl (wireRedR R Adv x) := by
  have hK := evalKernel_guard_eqN_qInK
    (withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks) w M ws
    (liftImpl impl) (wireEval R.init (.cons x .nil)) (wireHandlerImpl R.handle)
    (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Q_in
    (fun n snap s => InvN n snap s ∧ Reach n s) (fun _ => rfl) x qFuel ?_ ?_ ?_ Adv hQ hG
  · rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
      Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl] at hK
    exact Computational.Proofs.WordRAM.Compile.Simulation.optionT_lift_inj ws.cOut.defaultVal hK
  · have hC := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit _ hA
    have hC' := coup_restrict_map impl A hA _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => hRinit v hv) hC
    have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
    rw [hm, id_map] at hC'
    exact hC'.mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
  · intro n t snap s hn ht hs
    obtain ⟨hinv, hR⟩ := hs
    have hP := phaseOKG_mono w M enc A handleP (hfS t ht) snap (ws.game.encQ t) R.handle
      (.cons s (.cons (Cd.qenc t) .nil)) id _ (hstep n t snap s hn ht hinv hR)
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP impl hA
    have hC1 := coup_restrict_map impl A hA _ (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)))
      id (fun v : Cd.R.denote × R.σ.denote => Reach n v.2)
      (fun v hv => hRstep n s hn hR t ht v hv) hC0
    rw [id_map] at hC1
    have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
      (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ (InvN n p.2 q.2 ∧ Reach n q.2))
      fun p v h => ⟨h.1.1, h.1.2, h.2⟩
    rw [id_map, ← simulateQ_map] at hC2
    simp only [wireHandlerImpl, StateT.run_mk]
    exact hC2
  · intro n snap s b hn hs
    have := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hfin n snap s b hn hs.1 hs.2) _ hA
    rwa [id_map] at this

end Reduction

end Computational.Proofs.WordRAM.Form1.KindFuelSim
