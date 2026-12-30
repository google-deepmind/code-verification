/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import RedOps appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import RedCode, compilePhase, phaseFuel appear in shared two-kind helper
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import AllGameQueries, PhaseOKG, compileRedB appear in shared two-kind helper
public import Computational.Proofs.WordRAM.Compile.CompileSimOn -- proof-setup: allow-public-import RedQueriesIn appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn -- proof-setup: allow-public-import ExtOKOn appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Compile.Guard -- proof-setup: allow-public-import AnswersIn appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Compile.Simulation -- proof-setup: allow-public-import Coup, wireRedR appear in shared two-kind helper
public import Computational.Proofs.WordRAM.Compile.StatefulChal -- proof-setup: allow-public-import implA appears in shared two-kind helper
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import PhaseOK appears in shared two-kind helper
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import CliHop1QueryCodecSpec, CliHop1PhaseWitness, CliHop1PhaseResidualOKOf, Hop1StepRelCanon appear in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import hop1HonestW appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import bhAnsBudgetTight appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos appears in shared Hop-1 helper
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import withKindFuels appears in shared two-kind helper
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appears in shared two-kind helper
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import restrictHonest appears in shared Hop-1 helper
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport

/-! # Shared Two-Kind `compileRedB` Kernel Equivalence & Hop-1 Phase Bundle (`AutoFlatlinkTwoKind`)

Shard-internal reusable lemmas unifying duplicated two-kind handle-loop coupling,
`withKindFuels (compileRedB ...)` kernel equivalence, and Hop-1 `PhaseOK`/`evalKernel`
equivalence across `FlatCliModelInstBank3` and `FlatCliModelInstAdapt`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind

open scoped BigOperators
open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp CostedReduction GameCodec Iface Ops Sig Ty atomicPureOps
  atomicSig)
open _root_.MainSecurity (AllQueriesFit BitCodec GameWireCodec OracleRAMTransducer RAMMacros
  RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt TransducerWireSpec WireCodec ansBudgetSum
  evalRAMPhase runRAMHandleLoop stepFuel unifBridge)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded bhKindCounts
  bhQueryKind cliGameAdversaryReassoc)
open CryptoVerification.E2E.RAM (BhCliG adapterWire)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA mprimAnsBudget sessionGameAnsBound
  sessionIOBound)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInOpt PhaseOKG
  answersInOpt_liftImpl compileRedB phaseOKG_coup phaseOKG_of_genOKC
  transducer_eval_eq_opt_of_kernel)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidualOKOf
  CliHop1PhaseWitness CliHop1QueryCodecSpec Hop1StepRelCanon adapterBridgeCompatJR
  adapterCompileIfaceR adapterSampCodeR adapterWireIsoR e2eBhAdapterCodecSat hop1ActiveTag hop1EMF
  hop1KFuel0 hop1KFuel1)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (hop1HonestW
  isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (concreteCompileComp_okAtOn_on
  gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport)

theorem simulateQ_unifBridge_id {ι : Type} (W : OracleSpec ι) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    simulateQ (unifBridge W).toQueryImpl oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      cases t <;> exact bind_congr fun u => ih u

theorem allGameQueries_of_allQueriesFit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllQueriesFit n oa) :
    AllGameQueries (fun gq : G.Domain => (BitCodec.encode gq).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [AllQueriesFit, AllGameQueries, construct_query_bind] at h ⊢
      rcases q with u | t
      · exact fun r => ih r (h r)
      · exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem runRAMHandleLoop_coup_twoKind {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {aOut' σ ιD : Type} {D : OracleSpec ιD} {r : ℕ}
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G'.Domain → ℕ)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (kindOf : G'.Domain → Fin 2)
    (Q_in : G'.Domain → Prop) (InvN : ℕ → (Fin 2 → ℕ) → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n rem t snap s, Q_in t → 0 < rem (kindOf t) → InvN (n + 1) rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧
          InvN n (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      (∀ k : Fin 2,
        IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      AllGameQueries Q_in oa → InvN n rem snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ m rem', m ≤ n ∧ (∀ k, rem' k ≤ rem k) ∧ InvN m rem' p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro n rem snap s _ _ _ hInv
      simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
      exact Coup.pure ⟨rfl, n, rem, le_rfl, fun _ => le_rfl, hInv⟩
  | query_bind q mx ih =>
      intro n rem snap s hb hK hG hInv
      rcases q with u | t
      · rw [runRAMHandleLoop_inl, isQueryBoundP_query_bind_iff] at *
        have hK' : ∀ r (k : Fin 2),
            IsQueryBoundP (mx r) (fun q => liftPred (fun t' => decide (kindOf t' = k)) q = true) (rem k) := by
          intro r k; have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk
          have h0 : liftPred (fun t' => decide (kindOf t' = k)) (.inl u) = false := rfl
          have hk2 := hk.2 r; rw [h0] at hk2; simpa only [Bool.false_eq_true, ↓reduceIte] using hk2
        simp only [AllGameQueries, construct_query_bind] at hG
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind, hwu, StateT.run_lift, simulateQ_bind, bind_assoc, pure_bind]
        exact (Coup.refl _).bind fun a b hab => by
          subst hab; exact ih a n rem snap s (by simpa using hb.2 a) (hK' a) (hG a) hInv
      · rw [isQueryBoundP_query_bind_iff] at hb
        simp only [AllGameQueries, construct_query_bind] at hG
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
        have hkSelf := hK (kindOf t); rw [isQueryBoundP_query_bind_iff] at hkSelf
        have hRemPos : 0 < rem (kindOf t) := hkSelf.1.resolve_left (by simp [liftPred])
        let rem₁ := Function.update rem (kindOf t) (rem (kindOf t) - 1)
        have hRemLe : ∀ k, rem₁ k ≤ rem k := fun k => by
          by_cases heq : kindOf t = k
          · subst heq; dsimp only [rem₁]; rw [Function.update_self]; exact Nat.sub_le _ _
          · dsimp only [rem₁]; rw [Function.update_of_ne (Ne.symm heq)]
        have hK' : ∀ r (k : Fin 2),
            IsQueryBoundP (mx r) (fun q => liftPred (fun t' => decide (kindOf t' = k)) q = true) (rem₁ k) := by
          intro r k; have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk
          have hk2 := hk.2 r
          have h1 : liftPred (fun t' => decide (kindOf t' = k)) (.inr t) = decide (kindOf t = k) := rfl
          rw [h1] at hk2
          by_cases heq : kindOf t = k
          · subst heq; dsimp only [rem₁]; rw [Function.update_self]; simpa only [decide_true, ↓reduceIte] using hk2
          · dsimp only [rem₁]; rw [Function.update_of_ne (Ne.symm heq)]
            simpa only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] using hk2
        rw [runRAMHandleLoop_inr]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        refine (hstep n rem t snap s hG.1 hRemPos hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        exact (ih q.1 n rem₁ p.2 q.2 (by simpa using hb.2 q.1) (hK' q.1) (hG.2 q.1) hpq.2).mono
          fun _ _ ⟨h1, m, rem', hm, hrem', h2⟩ =>
            ⟨h1, m, rem', by omega, fun k => le_trans (hrem' k) (hRemLe k), h2⟩

theorem withKindFuels_compileRedB_kernel_eq_twoKind {S₀ : Sig} {O : Ops S₀}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) (ks : List ℕ)
    (ws : TransducerWireSpec G (wireSpec J) T rIn.denote aIn.denote aOut.denote out.denote)
    (kindOf : G.Domain → Fin 2) (counts : Fin 2 → ℕ)
    (InvN : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop) (x : rIn.denote) (qFuel : ℕ) (fS : G.Domain → ℕ)
    (hfS : ∀ t : G.Domain, Q_in t → fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel B rc.init R.init)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel counts p.2 q.2))
    (hstep : ∀ n rem t snap s, n < qFuel → 0 < rem (kindOf t) → (∀ k, rem k ≤ counts k) →
      Q_in t → InvN (n + 1) rem snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧
          InvN n (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2 v.2))
    (hfin : ∀ n rem snap s b, n ≤ qFuel → (∀ k, rem k ≤ counts k) → InvN n rem snap s → Reach n s →
      PhaseOKG w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel B rc.fin R.finish)
        snap (ws.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hK : ∀ a (k : Fin 2),
      IsQueryBoundP (Adv a) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    simulateQ (implA J A)
        ((withKindFuels (compileRedB B w E EC R rc) ks).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA J A) (wireRedR R Adv x) := by
  let impl := implA J A
  have hA : AnswersIn impl A := fun g => answersIn_implA A g
  let Rram := withKindFuels (compileRedB B w E EC R rc) ks
  let gd := liftImpl impl
  have hEq : simulateQ gd (Rram.evalKernel w M ws Adv x qFuel) =
      simulateQ gd (wireRed (wireEval R.init (.cons x .nil)) (wireHandlerImpl R.handle)
        (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Adv) := by
    apply Coup.eq
    simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
    have hCInit : Coup
        (fun (p : List Bool × RAMSnapshot Rram.r) (q : aIn.denote × R.σ.denote) =>
          ws.cAIn.decodeOut p.1 = q.1 ∧ qFuel ≤ qFuel ∧ (∀ k, counts k ≤ counts k) ∧
            InvN qFuel counts p.2 q.2 ∧ Reach qFuel q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M Rram.initP Rram.tInit
          (RAMSnapshot.empty Rram.r) (ws.cIn.encode x)))
        (simulateQ gd (wireEval R.init (.cons x .nil))) := by
      have hC := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit impl hA
      have hC' := coup_restrict_map impl A hA _ _ _
        (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => hRinit v hv) hC
      rw [show (fun v : aIn.denote × R.σ.denote => v) = id from rfl, id_map] at hC'
      exact hC'.mono fun _ _ h => ⟨h.1.1, le_rfl, fun _ => le_rfl, h.1.2, h.2⟩
    refine hCInit.bind fun p q hpq => ?_
    rw [hpq.1]
    refine (runRAMHandleLoop_coup_twoKind w M Rram.handleP
      (stepFuel w Rram.tStep Rram.tStepK ws.game) ws.game ws.cAOut gd
      (wireHandlerImpl R.handle) kindOf Q_in
      (fun n rem snap s => n ≤ qFuel ∧ (∀ k, rem k ≤ counts k) ∧ InvN n rem snap s ∧ Reach n s)
      (fun _ => rfl) (fun n rem t snap s ht hpos hI => ?_)
      (Adv q.1) qFuel counts p.2 q.2 (hQ q.1) (hK q.1) (hG q.1) hpq.2).bind fun p' q' hpq' => ?_
    · obtain ⟨hnLe, hremLe, hinv, hR⟩ := hI
      have hn : n < qFuel := Nat.lt_of_succ_le hnLe
      have hP := phaseOKG_mono w M enc A Rram.handleP (hfS t ht) snap (ws.game.encQ t) R.handle
        (.cons s (.cons (Cd.qenc t) .nil)) id _ (hstep n rem t snap s hn hpos hremLe ht hinv hR)
      have hC1 := coup_restrict_map impl A hA _
        (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
        (fun v : Cd.R.denote × R.σ.denote => Reach n v.2)
        (fun v hv => hRstep n s hn hR t ht v hv) (phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP impl hA)
      rw [id_map] at hC1
      have hRemLe' : ∀ k, Function.update rem (kindOf t) (rem (kindOf t) - 1) k ≤ counts k := fun k => by
        by_cases heq : kindOf t = k
        · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hremLe _)
        · rw [Function.update_of_ne (Ne.symm heq)]; exact hremLe k
      have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
        (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (n ≤ qFuel ∧
            (∀ k, Function.update rem (kindOf t) (rem (kindOf t) - 1) k ≤ counts k) ∧
            InvN n (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2 q.2 ∧ Reach n q.2))
        fun _ _ h => ⟨h.1.1, Nat.le_of_lt hn, hRemLe', h.1.2, h.2⟩
      rw [id_map, ← simulateQ_map] at hC2
      simp only [wireHandlerImpl, StateT.run_mk]
      exact hC2
    · rw [hpq'.1, ← bind_pure (simulateQ gd (wireEval R.finish (.cons q'.2 (.cons q'.1 .nil))))]
      obtain ⟨m, rem', _, _, hm, hrem, hI, hR⟩ := hpq'.2
      have hCF := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hfin m rem' p'.2 q'.2 q'.1 hm hrem hI hR) impl hA
      rw [id_map] at hCF
      exact hCF.bind fun _ _ h'' => Coup.pure h''
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hEq
  exact optionT_lift_inj ws.cOut.defaultVal hEq

/-- Shared Hop-1 compiled-phase correctness and `restrictHonest honestW'` kernel equivalence
for `FlatCliModelInstBank3` and `FlatCliModelInstAdapt`. -/
theorem hop1_phaseOK_and_kernelEq (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (qcSpec : CliHop1QueryCodecSpec S ℓ w hwWin)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (opOK : AtomicPureOp → Prop) (hOps : RedOps opOK P_sat)
    (hExtOn : ExtOKOn opOK w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) 35 (hop1EMF ℓ w))
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (W0 : CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q)
    (hOK : CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin qcSpec P_sat W0) :
    let hw0 := hwPos hwWin
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let R := withKindFuels (compileRedB 35 w E EC P_sat W0.rc)
      [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let ws := adapterWire S ℓ
    let counts := bhKindCounts b qStart qDR
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
      hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
    PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.initP R.tInit
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) ∧
    (∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (BitCodec.encode gq).length ≤ n → W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.handleP (W0.fS gq)
        snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1))))) ∧
    (∀ (rem : Fin 2 → ℕ) (gq : (BhCliG S ℓ).Domain), (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k) ∧
    AnswersIn (restrictHonest honestW' ∘ₛ (adapterWireIsoR S ℓ w hw0).impl) qcSpec.A ∧
    (∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n (cliGameAdversaryReassoc A) →
      simulateQ (restrictHonest honestW') (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()) =
      simulateQ (restrictHonest honestW')
        (R.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro hw0 qDR qTot nAns nIO E EC R ws counts ansW honestW'
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  obtain ⟨_, _, _, hReqI, hReqS, hReqF, _, hReachI, hReachS,
    hXbI, hXbILe, hXbS, hXbF, hXbFLe, hFitsI, hFitsS, hFitsF, hFsLe,
    hDsI, hDsS, hDsF, _, _, _⟩ := hOK
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
  have hwB : 23 * w + 30 ≤ 128 * 35 :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 23 hw192) 30) (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hw64 rfl
  have hGen := gen_of_concreteOn_ops E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0) P_sat
    hExtOn hSampOK qcSpec.qc_ok hOps hU (le_refl 35) hwB
  have genStep := concreteCompileComp_okAtOn_on E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0)
    hExtOn hSampOK qcSpec.qc_ok (le_refl 35) hwB hXbS hOps.2.1 hU.handle
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.initP R.tInit
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXbI) W0.rc.init (le_trans (Nat.le_add_left _ _) hReqI.1)
      _ _ _ hXbILe _ _ hDsI hFitsI
  have hStepOK_canon : ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.handleP (W0.fS gq)
        snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)))) := by
    intro m rem gq snap s hm hpos hrem hgq hI hR
    obtain ⟨hfle, hds⟩ := hDsS m rem gq snap s hm hpos hrem hgq hI hR
    exact phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genStep W0.rc.step (le_trans (Nat.le_add_left _ _) hReqS.1)
        snap (ws.game.encQ gq) _ _ le_rfl id _ hds (hFitsS m rem gq snap s hm hpos hrem hgq hI hR))
  have hStepOK : ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.handleP (W0.fS gq)
        snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (fun p v => ws.game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 ∧
          W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) p.2 v.2) :=
    fun m rem gq snap s hm hpos hrem hgq hI hR =>
      phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2.2⟩)
        (hStepOK_canon m rem gq snap s hm hpos hrem hgq hI hR)
  have hFinOK : ∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      W0.InvN m rem snap s → W0.Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.finishP R.tFin snap
        (ws.cAOut.encode bOut) P_sat.finish (.cons s (.cons bOut .nil)) id
        (fun p o => ws.cOut.decodeOut p.1 = o) := fun m rem snap s bOut hm hrem hI hR =>
    phaseOKG_of_genOKC (hGen.finish hXbF) W0.rc.fin (le_trans (Nat.le_add_left _ _) hReqF.1)
      _ _ _ (hXbFLe m rem snap s bOut hm hrem hI hR) _ _ (hDsF m rem snap s bOut hm hrem hI hR)
      (hFitsF m rem snap s bOut hm hrem hI hR)
  have hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliG S ℓ).Domain), (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k := fun rem gq hrem k => by
    by_cases heq : bhQueryKind gq = k
    · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
    · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k
  have hAnsHonest' := answersIn_restrictHonest_comp eW honestW' qcSpec.A fun g x a ha =>
    qcSpec.honest_to_A g x a ha.1
  refine ⟨hInitOK, hStepOK_canon, hRemUpd, hAnsHonest', fun A hA hFitA => ?_⟩
  obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
  have hIsRight : IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => q.isRight = true) qTot := by
    convert hQTotA using 2; rename_i q; rcases q with _ | _ <;> rfl
  have hK : simulateQ (implA J qcSpec.A)
      (R.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J))
        (fun _ => cliGameAdversaryReassoc A) () qTot) =
    simulateQ (implA J qcSpec.A) (wireRedR P_sat (fun _ => cliGameAdversaryReassoc A) ()) :=
    withKindFuels_compileRedB_kernel_eq_twoKind P_sat W0.rc ks (ws.withBridge (wireBridgeT J))
      bhQueryKind counts W0.InvN W0.Reach () qTot W0.fS hFsLe hReachI hReachS hInitOK hStepOK hFinOK
      (fun _ => cliGameAdversaryReassoc A) (fun _ => hIsRight) (fun _ => hKindA)
      (fun _ => allGameQueries_of_allQueriesFit hFitA)
  have hImplBridge : eW.impl = wireBridge J := QueryImpl.ext fun q => by
    have hbc := adapterBridgeCompatJR S ℓ w hw0 q; dsimp only [ws, adapterWire] at hbc
    rwa [simulateQ_unifBridge_id] at hbc
  have hAnsOpt : AnswersInOpt (liftImpl (restrictHonest honestW') ∘ₛ wireBridge J) qcSpec.A := by
    have hComp : liftImpl (restrictHonest honestW') ∘ₛ wireBridge J =
        liftImpl (restrictHonest honestW' ∘ₛ eW.impl) := by
      rw [← hImplBridge]; exact QueryImpl.ext fun q => simulateQ_liftImpl (restrictHonest honestW') (eW.impl q)
    rw [hComp]; exact answersInOpt_liftImpl _ qcSpec.A hAnsHonest'
  have hOptEq := transducer_eval_eq_opt_of_kernel P_sat R w RAMMacros.none
    (ws.withBridge (wireBridgeT J)) (wireBridgeT_toQueryImpl J) qcSpec.A
    (fun _ => cliGameAdversaryReassoc A) () qTot hK (liftImpl (restrictHonest honestW')) hAnsOpt
  have hEvalEq : R.eval w RAMMacros.none (ws.withBridge (wireBridgeT J))
        (fun _ => cliGameAdversaryReassoc A) () qTot =
      R.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot := by
    rw [← eval_transport eW R w RAMMacros.none ws (wireBridgeT J)
      (fun _ => cliGameAdversaryReassoc A) () qTot fun q => by
        rw [adapterBridgeCompatJR S ℓ w hw0 q, wireBridgeT_toQueryImpl]]
    unfold OracleRAMTransducer.eval
    exact simulateQ_unifBridge_id (MPrimGA ℓ X25519Pt + BhGA S ℓ) _
  rw [hEvalEq, simulateQ_liftImpl, simulateQ_liftImpl] at hOptEq
  exact (optionT_lift_inj false hOptEq).symm

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind
